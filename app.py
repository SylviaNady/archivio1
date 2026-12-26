# -*- coding: utf-8 -*-
import os
import re
import time
from collections import Counter

import cv2
import numpy as np
import pandas as pd
from PIL import Image, ImageOps
import streamlit as st

try:
    import gspread
    from google.oauth2.service_account import Credentials
except Exception:
    gspread = None
    Credentials = None

try:
    from rapidocr_onnxruntime import RapidOCR
except Exception:
    RapidOCR = None

st.set_page_config(page_title="نظام مكتبة الكتب الجامعية (Web)", layout="wide")

# ======================================================================
# إعدادات القراءة وتوحيد البيانات
# ======================================================================
IMG_EXT = (".jpg", ".jpeg", ".png", ".bmp", ".webp", ".tif", ".tiff")
ARABIC_DIGITS = str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶٧٨٩", "01234567890123456789")
DIGIT_FIX = str.maketrans({
    "!": "1", "|": "1", "l": "1", "I": "1", "i": "1",
    "O": "0", "o": "0", "S": "5", "s": "5", "B": "8",
    "Z": "2", "z": "2", "g": "9", "q": "9",
})
GN_CHARS = "0-9OoIil!|SsBZzgq"
GN_RE = re.compile(r"G\s*N\s*[:;.,\-_=]?\s*([%s]{1,7})" % GN_CHARS, re.I)
ROT_CODES = [None, cv2.ROTATE_90_CLOCKWISE, cv2.ROTATE_90_COUNTERCLOCKWISE, cv2.ROTATE_180]

LOC_NAMES = ("location", "loc", "الدولاب", "رقم الدولاب", "مكان الكتاب", "المكان", "الموقع")
SHELF_NAMES = ("shelf", "الرف", "رقم الرف", "shelf no", "shelf_no")
TITLE_NAMES = ("title", "العنوان", "عنوان الكتاب", "اسم الكتاب", "book title")
AUTHOR_NAMES = ("author", "authors", "المؤلف", "اسم المؤلف", "المؤلفون")
DEPT_NAMES = ("departments", "department", "dept", "القسم", "اسم القسم")
GN_NAMES = ("gn", "g.n", "g n", "الرقم العام", "رقم عام", "رقم الكتاب العام", "الرقم")

GN_MIN_DIGITS = 1
GN_MAX_DIGITS = 5
FUZZY_MIN_DIGITS = 5

DEFAULT_DEPARTMENTS = [
    "Civil eng",
    "Naval eng.",
    "Electrical eng",
    "Mechanical Power",
    "Arch Eng.",
]


def _clean_text(val):
    if val is None:
        return ""
    s = str(val).translate(ARABIC_DIGITS).strip()
    s = re.sub(r"\.0+$", "", s)
    return s.strip()


def _normalize_private_key(raw_key):
    if not raw_key:
        return ""
    k = str(raw_key).replace("\r\n", "\n").replace("\\n", "\n").strip()
    start_marker = "-----BEGIN PRIVATE KEY-----"
    end_marker = "-----END PRIVATE KEY-----"
    if start_marker in k and end_marker in k:
        start_idx = k.index(start_marker)
        end_idx = k.index(end_marker) + len(end_marker)
        k = k[start_idx:end_idx]
    return k + "\n"


def norm_gn(value):
    s = str(value or "").strip().upper().replace("GN", "").translate(ARABIC_DIGITS)
    s = re.sub(r"\.0+$", "", s)
    s = re.sub(r"\D", "", s)
    return s.lstrip("0") or ("0" if s else "")


def gn_len_ok(n):
    if not n:
        return False
    return GN_MIN_DIGITS <= len(n.lstrip("0") or "0") <= GN_MAX_DIGITS


def _digits(s):
    return re.sub(r"\D", "", s.translate(DIGIT_FIX))


def gn_numbers(text):
    out = []
    for m in GN_RE.finditer(text or ""):
        g = m.group(1)
        if not re.search(r"\d", g):
            continue
        n = _digits(g)
        if gn_len_ok(n):
            out.append(n)
            continue
        look = "OoIil!|SsBZzgq"
        for t in (g.lstrip(look), g.rstrip(look), g.strip(look)):
            n2 = _digits(t)
            if t != g and re.search(r"\d", t) and gn_len_ok(n2):
                out.append(n2)
                break
    return out


def lev1(a, b):
    if a == b:
        return True
    if abs(len(a) - len(b)) > 1:
        return False
    if len(a) == len(b):
        return sum(x != y for x, y in zip(a, b)) == 1
    if len(a) > len(b):
        a, b = b, a
    return any(b[:i] + b[i + 1:] == a for i in range(len(b)))


def fuzzy_match(key, known):
    hits = [k for k in known if lev1(key, k)]
    return hits[0] if len(hits) == 1 else None


def find_col(cols, names, contains=()):
    for n in names:
        if n in cols:
            return cols[n]
    for key, orig in cols.items():
        if any(w in key for w in contains):
            return orig
    return None


def _find_file_case_insensitive(filename):
    if os.path.exists(filename):
        return filename
    target = filename.lower()
    for fname in os.listdir("."):
        if fname.lower() == target:
            return fname
    return None


@st.cache_resource
def get_rapid_ocr():
    if RapidOCR is None:
        return None
    try:
        return RapidOCR(intra_op_num_threads=max(1, os.cpu_count() or 1), inter_op_num_threads=1)
    except Exception:
        return RapidOCR()


def uploaded_to_bgr(uploaded_file):
    img = Image.open(uploaded_file)
    img = ImageOps.exif_transpose(img).convert("RGB")
    return cv2.cvtColor(np.array(img), cv2.COLOR_RGB2BGR)


def _poly_to_bbox(poly):
    pts = np.array(poly, dtype=np.float32).reshape(-1, 2)
    x1 = int(np.min(pts[:, 0]))
    y1 = int(np.min(pts[:, 1]))
    x2 = int(np.max(pts[:, 0]))
    y2 = int(np.max(pts[:, 1]))
    return (x1, y1, x2, y2)


def _map_bbox_to_base(bbox, rot_code, rot_shape, is_bottom_strip, bottom_y_start, bottom_scale, base_shape):
    x1, y1, x2, y2 = bbox
    rh, rw = rot_shape[:2]

    if rot_code == cv2.ROTATE_90_CLOCKWISE:
        ox1, oy1 = y1, (rw - 1 - x2)
        ox2, oy2 = y2, (rw - 1 - x1)
    elif rot_code == cv2.ROTATE_90_COUNTERCLOCKWISE:
        ox1, oy1 = (rh - 1 - y2), x1
        ox2, oy2 = (rh - 1 - y1), x2
    elif rot_code == cv2.ROTATE_180:
        ox1, oy1 = (rw - 1 - x2), (rh - 1 - y2)
        ox2, oy2 = (rw - 1 - x1), (rh - 1 - y1)
    else:
        ox1, oy1, ox2, oy2 = x1, y1, x2, y2

    if is_bottom_strip:
        bx1 = int(ox1 / bottom_scale)
        by1 = int(bottom_y_start + (oy1 / bottom_scale))
        bx2 = int(ox2 / bottom_scale)
        by2 = int(bottom_y_start + (oy2 / bottom_scale))
    else:
        bx1, by1, bx2, by2 = int(ox1), int(oy1), int(ox2), int(oy2)

    bh, bw = base_shape[:2]
    bx1 = max(0, min(bw - 1, bx1))
    bx2 = max(0, min(bw - 1, bx2))
    by1 = max(0, min(bh - 1, by1))
    by2 = max(0, min(bh - 1, by2))
    return (bx1, by1, bx2, by2)


def _union_bboxes(boxes):
    if not boxes:
        return None
    x1 = min(b[0] for b in boxes)
    y1 = min(b[1] for b in boxes)
    x2 = max(b[2] for b in boxes)
    y2 = max(b[3] for b in boxes)
    return (x1, y1, x2, y2)


def _extract_from_ocr_items_with_boxes(out, known, rot_code, rot_shape, is_bottom_strip, bottom_y_start, bottom_scale, base_shape):
    detections = []
    entries = []
    for item in (out or []):
        if not item or len(item) < 2:
            continue
        poly = item[0]
        txt = str(item[1] or "").strip()
        if not txt:
            continue
        bbox = _map_bbox_to_base(
            _poly_to_bbox(poly),
            rot_code,
            rot_shape,
            is_bottom_strip,
            bottom_y_start,
            bottom_scale,
            base_shape,
        )
        entries.append((txt, bbox))

    for i, (txt, bbox) in enumerate(entries):
        pair_texts = [(txt, [bbox])]
        if i + 1 < len(entries):
            pair_texts.append((f"{txt} {entries[i + 1][0]}", [bbox, entries[i + 1][1]]))

        for cand_txt, src_boxes in pair_texts:
            for raw_n in gn_numbers(cand_txt):
                k = norm_gn(raw_n)
                if not gn_len_ok(k):
                    continue
                if k not in known and len(k) >= FUZZY_MIN_DIGITS:
                    fk = fuzzy_match(k, known)
                    if fk:
                        k = fk
                ub = _union_bboxes(src_boxes)
                if ub:
                    detections.append((k, ub))

    if known:
        for txt, bbox in entries:
            cleaned = _digits(txt.translate(ARABIC_DIGITS))
            if len(cleaned) >= 4 and cleaned in known:
                detections.append((cleaned, bbox))

    return detections


def ocr_image_gn(bgr_img, known):
    eng = get_rapid_ocr()
    if eng is None:
        raise RuntimeError("محرك RapidOCR غير متوفر. تأكد من تثبيت rapidocr-onnxruntime و onnxruntime.")

    h, w = bgr_img.shape[:2]
    scale = min(1.0, 1900.0 / max(h, w))
    base = cv2.resize(bgr_img, None, fx=scale, fy=scale, interpolation=cv2.INTER_AREA) if scale < 1 else bgr_img

    found_keys = []
    key_boxes = {}

    # المرحلة 1: مسح الصورة الأساسية عبر زوايا التدوير
    for code in ROT_CODES:
        rot = base if code is None else cv2.rotate(base, code)
        try:
            out = eng(rot, use_cls=False)
        except TypeError:
            out = eng(rot)
        if isinstance(out, tuple):
            out = out[0]

        dets = _extract_from_ocr_items_with_boxes(
            out,
            known,
            code,
            rot.shape,
            False,
            0,
            1.0,
            base.shape,
        )
        for k, bbox in dets:
            found_keys.append(k)
            key_boxes.setdefault(k, []).append(bbox)

    # المرحلة 2: فحص الشريط السفلي مكبّرًا فقط إذا لم يُعثر على نتائج في المرحلة الأولى
    if not found_keys:
        bh, _ = base.shape[:2]
        bottom_y_start = int(bh * 0.45)
        bottom_scale = 1.4
        bottom_strip = base[bottom_y_start:, :]
        bottom_up = cv2.resize(bottom_strip, None, fx=bottom_scale, fy=bottom_scale, interpolation=cv2.INTER_LINEAR)

        for code in (None, cv2.ROTATE_90_CLOCKWISE, cv2.ROTATE_90_COUNTERCLOCKWISE):
            rot = bottom_up if code is None else cv2.rotate(bottom_up, code)
            try:
                out = eng(rot, use_cls=False)
            except TypeError:
                out = eng(rot)
            if isinstance(out, tuple):
                out = out[0]

            dets = _extract_from_ocr_items_with_boxes(
                out,
                known,
                code,
                rot.shape,
                True,
                bottom_y_start,
                bottom_scale,
                base.shape,
            )
            for k, bbox in dets:
                found_keys.append(k)
                key_boxes.setdefault(k, []).append(bbox)

    counts = Counter(found_keys)
    ordered = []
    for k in found_keys:
        if k not in ordered:
            ordered.append(k)
    return ordered, counts, base, key_boxes


def draw_gn_pointer(base_bgr, key_boxes, selected_key=None):
    canvas = base_bgr.copy()
    h, w = canvas.shape[:2]
    if not selected_key or selected_key not in key_boxes or not key_boxes[selected_key]:
        return cv2.cvtColor(canvas, cv2.COLOR_BGR2RGB)

    for k, boxes in key_boxes.items():
        if k == selected_key:
            continue
        for (x1, y1, x2, y2) in boxes:
            cv2.rectangle(canvas, (x1, y1), (x2, y2), (255, 190, 0), 2)

    x1, y1, x2, y2 = key_boxes[selected_key][0]
    cx = int((x1 + x2) / 2)
    cy = int((y1 + y2) / 2)
    radius = max(18, int(max(x2 - x1, y2 - y1) * 0.65))

    cv2.circle(canvas, (cx, cy), radius, (0, 0, 255), 4)

    start_x = min(w - 15, cx + radius + int(w * 0.08))
    start_y = max(25, cy - radius - int(h * 0.06))
    if start_x - cx < radius + 12:
        start_x = max(15, cx - radius - int(w * 0.08))

    dx = cx - start_x
    dy = cy - start_y
    dist = max(1.0, (dx ** 2 + dy ** 2) ** 0.5)
    tip_x = int(cx - (dx / dist) * radius)
    tip_y = int(cy - (dy / dist) * radius)

    cv2.arrowedLine(canvas, (start_x, start_y), (tip_x, tip_y), (0, 0, 255), 4, tipLength=0.22)

    label = f"GN:{selected_key}"
    font_scale = max(0.65, min(1.3, w / 1400.0))
    thickness = 2
    (tw, th), _ = cv2.getTextSize(label, cv2.FONT_HERSHEY_SIMPLEX, font_scale, thickness)
    box_x1 = max(5, min(w - tw - 14, start_x - 6))
    box_y1 = max(5, start_y - th - 12)
    box_x2 = min(w - 5, box_x1 + tw + 12)
    box_y2 = min(h - 5, box_y1 + th + 10)

    cv2.rectangle(canvas, (box_x1, box_y1), (box_x2, box_y2), (0, 0, 255), -1)
    cv2.putText(canvas, label, (box_x1 + 6, box_y2 - 5), cv2.FONT_HERSHEY_SIMPLEX, font_scale, (255, 255, 255), thickness)

    return cv2.cvtColor(canvas, cv2.COLOR_BGR2RGB)


# ======================================================================
# تحميل المستخدمين والأقسام والكتالوج
# ======================================================================
def _df_to_users(df):
    if df is None or df.empty:
        return {}
    cols = {str(c).strip().lower(): c for c in df.columns}
    u_col = find_col(cols, ("username", "user", "اسم المستخدم", "المستخدم"))
    p_col = find_col(cols, ("password", "pass", "كلمة المرور", "الباسورد"))
    if u_col is None or p_col is None:
        return {}

    users = {}
    for _, r in df.dropna(subset=[u_col, p_col]).iterrows():
        u = _clean_text(r[u_col])
        p = _clean_text(r[p_col])
        if u and p:
            users[u.lower()] = {"username": u, "password": p}
    return users


def _df_to_departments(df):
    if df is None or df.empty:
        return list(DEFAULT_DEPARTMENTS)
    cols = {str(c).strip().lower(): c for c in df.columns}
    d_col = find_col(cols, DEPT_NAMES)
    if d_col is None:
        d_col = df.columns[0]

    depts = []
    for val in df[d_col].dropna().tolist():
        name = re.sub(r"\s+", " ", str(val or "").strip())
        if name and name not in depts:
            depts.append(name)
    return depts or list(DEFAULT_DEPARTMENTS)


def _df_to_catalog(df):
    cols = {str(c).strip().lower(): c for c in df.columns}
    gn_c = find_col(cols, GN_NAMES)
    loc_c = find_col(cols, LOC_NAMES)
    shelf_c = find_col(cols, SHELF_NAMES)
    if loc_c is None:
        loc_c = shelf_c
    if gn_c is None or loc_c is None:
        raise ValueError("يجب أن يحتوي ملف البيانات على عمود GN وعمود location (أو الدولاب/الرف).")

    title_c = find_col(cols, TITLE_NAMES, ("title", "عنوان"))
    author_c = find_col(cols, AUTHOR_NAMES, ("author", "مؤلف"))
    dept_c = find_col(cols, DEPT_NAMES, ("dept", "department", "قسم"))

    book_info = {}
    for _, r in df.dropna(subset=[gn_c]).iterrows():
        k = norm_gn(r[gn_c])
        if not k or not gn_len_ok(k) or k in book_info:
            continue
        val = lambda c: "" if c is None or pd.isna(r[c]) else str(r[c]).

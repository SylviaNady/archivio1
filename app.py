# -*- coding: utf-8 -*-
import hashlib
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
MAX_UPLOAD_SIDE = 2600
MAX_BATCH_FILES = 5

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
    threads = min(2, max(1, (os.cpu_count() or 2) // 2))
    try:
        return RapidOCR(intra_op_num_threads=threads, inter_op_num_threads=1)
    except Exception:
        return RapidOCR()


def _image_hash(bgr_img):
    ok, buf = cv2.imencode(".jpg", bgr_img, [int(cv2.IMWRITE_JPEG_QUALITY), 92])
    data = buf.tobytes() if ok else bgr_img.tobytes()
    return hashlib.sha256(data).hexdigest()


def uploaded_to_bgr(uploaded_file, max_side=MAX_UPLOAD_SIDE):
    img = Image.open(uploaded_file)
    img = ImageOps.exif_transpose(img).convert("RGB")
    if max_side:
        w, h = img.size
        if max(w, h) > max_side:
            scale = max_side / float(max(w, h))
            img = img.resize(
                (max(1, int(w * scale)), max(1, int(h * scale))),
                Image.Resampling.LANCZOS,
            )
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

    return detections, entries


def _run_ocr_passes(eng, base, known, rot_codes, allow_bottom_fallback=True):
    found_keys = []
    key_boxes = {}
    raw_entries = []

    for code in rot_codes:
        rot = base if code is None else cv2.rotate(base, code)
        try:
            out = eng(rot, use_cls=True)
        except TypeError:
            out = eng(rot)
        if isinstance(out, tuple):
            out = out[0]

        dets, entries = _extract_from_ocr_items_with_boxes(
            out,
            known,
            code,
            rot.shape,
            False,
            0,
            1.0,
            base.shape,
        )
        for txt, _bbox in entries:
            if txt not in raw_entries:
                raw_entries.append(txt)
        for k, bbox in dets:
            found_keys.append(k)
            key_boxes.setdefault(k, []).append(bbox)

    if allow_bottom_fallback and not found_keys:
        bh, _ = base.shape[:2]
        bottom_y_start = int(bh * 0.55)
        bottom_scale = 2.0
        bottom_strip = base[bottom_y_start:, :]
        bottom_up = cv2.resize(
            bottom_strip,
            None,
            fx=bottom_scale,
            fy=bottom_scale,
            interpolation=cv2.INTER_CUBIC,
        )

        for code in (None, cv2.ROTATE_90_CLOCKWISE, cv2.ROTATE_90_COUNTERCLOCKWISE, cv2.ROTATE_180):
            rot = bottom_up if code is None else cv2.rotate(bottom_up, code)
            try:
                out = eng(rot, use_cls=True)
            except TypeError:
                out = eng(rot)
            if isinstance(out, tuple):
                out = out[0]

            dets, entries = _extract_from_ocr_items_with_boxes(
                out,
                known,
                code,
                rot.shape,
                True,
                bottom_y_start,
                bottom_scale,
                base.shape,
            )
            for txt, _bbox in entries:
                if txt not in raw_entries:
                    raw_entries.append(txt)
            for k, bbox in dets:
                found_keys.append(k)
                key_boxes.setdefault(k, []).append(bbox)

    counts = Counter(found_keys)
    ordered = []
    for k in found_keys:
        if k not in ordered:
            ordered.append(k)
    return ordered, counts, key_boxes, raw_entries[:80]


@st.cache_data(show_spinner=False, max_entries=64)
def _cached_ocr_core(img_hash, bgr_bytes, shape, known_tuple, fast_mode):
    eng = get_rapid_ocr()
    if eng is None:
        raise RuntimeError("محرك RapidOCR غير متوفر. تأكد من تثبيت rapidocr-onnxruntime و onnxruntime.")
    bgr_img = np.frombuffer(bgr_bytes, dtype=np.uint8).reshape(shape)
    h, w = bgr_img.shape[:2]
    target_max = 1800.0 if fast_mode else 2600.0
    scale = target_max / float(max(h, w))
    if abs(scale - 1.0) > 0.03:
        interp = cv2.INTER_CUBIC if scale > 1.0 else cv2.INTER_AREA
        base = cv2.resize(bgr_img, None, fx=scale, fy=scale, interpolation=interp)
    else:
        base = bgr_img

    rot_codes = (None, cv2.ROTATE_90_CLOCKWISE, cv2.ROTATE_90_COUNTERCLOCKWISE) if fast_mode else tuple(ROT_CODES)
    ordered, counts, key_boxes, raw_entries = _run_ocr_passes(
        eng,
        base,
        set(known_tuple),
        rot_codes=rot_codes,
        allow_bottom_fallback=True,
    )
    ok, enc = cv2.imencode(".jpg", base, [int(cv2.IMWRITE_JPEG_QUALITY), 92])
    base_bytes = enc.tobytes() if ok else base.tobytes()
    return ordered, dict(counts), key_boxes, base_bytes, bool(ok), raw_entries


def ocr_image_gn(bgr_img, known, fast_mode=False):
    img_hash = _image_hash(bgr_img)
    known_tuple = tuple(sorted(known or ()))
    ordered, counts_dict, key_boxes, base_bytes, is_jpeg, raw_entries = _cached_ocr_core(
        img_hash,
        bgr_img.tobytes(),
        bgr_img.shape,
        known_tuple,
        bool(fast_mode),
    )
    if is_jpeg:
        arr = np.frombuffer(base_bytes, dtype=np.uint8)
        base_bgr = cv2.imdecode(arr, cv2.IMREAD_COLOR)
    else:
        h, w = bgr_img.shape[:2]
        target_max = 1800.0 if fast_mode else 2600.0
        scale = target_max / float(max(h, w))
        bh, bw = (int(h * scale), int(w * scale)) if abs(scale - 1.0) > 0.03 else (h, w)
        base_bgr = np.frombuffer(base_bytes, dtype=np.uint8).reshape((bh, bw, 3))
    return ordered, Counter(counts_dict), base_bgr, key_boxes, raw_entries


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
        val = lambda c: "" if c is None or pd.isna(r[c]) else str(r[c]).strip()
        book_info[k] = {
            "gn": k,
            "location": val(loc_c),
            "shelf": val(shelf_c),
            "title": val(title_c),
            "author": val(author_c),
            "department": val(dept_c),
        }
    return book_info


def has_gsheets_secrets():
    return (
        gspread is not None
        and Credentials is not None
        and "gcp_service_account" in st.secrets
        and "gsheet_url" in st.secrets
    )


@st.cache_resource(show_spinner=False)
def _cached_gsheets_sheet(gsheet_url, sa_fingerprint):
    scopes = [
        "https://www.googleapis.com/auth/spreadsheets",
        "https://www.googleapis.com/auth/drive",
    ]
    sa_info = dict(st.secrets["gcp_service_account"])
    if "private_key" in sa_info:
        sa_info["private_key"] = _normalize_private_key(sa_info["private_key"])
    creds = Credentials.from_service_account_info(sa_info, scopes=scopes)
    client = gspread.authorize(creds)
    return client, client.open_by_url(gsheet_url)


def get_gsheets_client_and_sheet():
    gsheet_url = str(st.secrets["gsheet_url"])
    sa_raw = str(dict(st.secrets["gcp_service_account"]))
    fp = hashlib.sha256(sa_raw.encode("utf-8")).hexdigest()[:16]
    return _cached_gsheets_sheet(gsheet_url, fp)


@st.cache_data(ttl=300, show_spinner=False)
def _cached_users_data(gs_enabled, gs_fp):
    users = {}
    users_file = _find_file_case_insensitive("users.xlsx")
    if users_file:
        try:
            users.update(_df_to_users(pd.read_excel(users_file, dtype=str)))
        except Exception:
            pass

    if gs_enabled:
        try:
            _, sh = get_gsheets_client_and_sheet()
            ws_u = sh.worksheet("Users")
            gs_users = _df_to_users(pd.DataFrame(ws_u.get_all_records()))
            if gs_users:
                users.update(gs_users)
        except Exception:
            pass
    return users


def load_users_data():
    gs_enabled = has_gsheets_secrets()
    gs_fp = hashlib.sha256(str(st.secrets.get("gsheet_url", "")).encode("utf-8")).hexdigest()[:12] if gs_enabled else ""
    return _cached_users_data(gs_enabled, gs_fp)


@st.cache_data(ttl=300, show_spinner=False)
def _cached_departments_data(gs_enabled, gs_fp):
    depts = list(DEFAULT_DEPARTMENTS)
    dept_file = _find_file_case_insensitive("Departments.xlsx")
    if dept_file:
        try:
            loaded = _df_to_departments(pd.read_excel(dept_file, dtype=str))
            if loaded:
                depts = loaded
        except Exception:
            pass

    if gs_enabled:
        try:
            _, sh = get_gsheets_client_and_sheet()
            ws_d = sh.worksheet("Departments")
            gs_depts = _df_to_departments(pd.DataFrame(ws_d.get_all_records()))
            if gs_depts:
                depts = gs_depts
        except Exception:
            pass
    return depts


def load_departments_data():
    gs_enabled = has_gsheets_secrets()
    gs_fp = hashlib.sha256(str(st.secrets.get("gsheet_url", "")).encode("utf-8")).hexdigest()[:12] if gs_enabled else ""
    return _cached_departments_data(gs_enabled, gs_fp)


def log_user_login(username):
    entry = {
        "username": username,
        "login_at": time.strftime("%Y-%m-%d %H:%M:%S"),
    }
    st.session_state.login_history.append(entry)
    if has_gsheets_secrets():
        try:
            _, sh = get_gsheets_client_and_sheet()
            try:
                log_ws = sh.worksheet("Login_Logs")
            except Exception:
                log_ws = sh.add_worksheet(title="Login_Logs", rows=1000, cols=5)
                log_ws.append_row(["username", "login_at"], value_input_option="USER_ENTERED")
            log_ws.append_row([entry["username"], entry["login_at"]], value_input_option="USER_ENTERED")
        except Exception:
            pass


def load_catalog_from_gsheets():
    _, sh = get_gsheets_client_and_sheet()
    ws = sh.sheet1
    df = pd.DataFrame(ws.get_all_records())
    return _df_to_catalog(df), sh, ws


def append_to_gsheets(ws, row_dict):
    headers = ws.row_values(1)
    if not headers:
        headers = ["GN", "location", "title", "author", "department", "shelf", "updated_at"]
        ws.append_row(headers, value_input_option="USER_ENTERED")
    row = [row_dict.get(h, row_dict.get(h.lower(), "")) for h in headers]
    ws.append_row(row, value_input_option="USER_ENTERED")


def _cab_norm(v):
    t = re.sub(r"\s+", "", str(v or "").translate(ARABIC_DIGITS)).lower()
    return re.sub(r"\.0+$", "", t)


def evaluate_key(key, book_info, current_cabinet="", shelf_majority=None):
    info = book_info.get(key)
    ref = _cab_norm(current_cabinet)
    if info is None:
        return "غير موجود في ملف البيانات", "unknown", info
    loc = info.get("location", "")
    if ref:
        if not loc:
            return "الدولاب غير مسجّل", "unsure", info
        if _cab_norm(loc) == ref:
            return "✔ في مكانه الصحيح", "ok", info
        return f"✘ في مكان خاطئ (المسجّل: {loc} — الحالي: {current_cabinet.strip()})", "bad", info
    if not loc:
        return "الدولاب غير مسجّل", "unsure", info
    if shelf_majority and _cab_norm(loc) != _cab_norm(shelf_majority):
        return f"✘ في مكان خاطئ (الأغلبية: {shelf_majority})", "bad", info
    return "✔ متطابق مع المسجّل", "ok", info


def _is_wrong_place(status_text):
    s = str(status_text or "")
    return ("✘" in s) or ("مكان خاطئ" in s)


def _is_not_in_excel(status_text):
    s = str(status_text or "")
    return "غير موجود في ملف البيانات" in s


def filter_inventory_df(df, filter_mode):
    if df is None or df.empty or "الحالة" not in df.columns:
        return df
    if filter_mode == "not_found":
        return df[df["الحالة"].apply(_is_not_in_excel)]
    if filter_mode == "wrong_place":
        return df[df["الحالة"].apply(_is_wrong_place)]
    return df


def render_filter_buttons(state_key):
    if state_key not in st.session_state:
        st.session_state[state_key] = "all"

    c1, c2, c3 = st.columns([1, 1.5, 1.3])
    with c1:
        if st.button("📋 الكل", key=f"{state_key}_btn_all", use_container_width=True):
            st.session_state[state_key] = "all"
    with c2:
        if st.button("❓ غير موجود بالإكسل", key=f"{state_key}_btn_not_found", use_container_width=True):
            st.session_state[state_key] = "not_found"
    with c3:
        if st.button("✘ في مكان خاطئ", key=f"{state_key}_btn_wrong", use_container_width=True):
            st.session_state[state_key] = "wrong_place"

    return st.session_state[state_key]


def style_inventory_df(df):
    if df is None or df.empty:
        return df

    def _highlight_row(row):
        status = str(row.get("الحالة", "") or "")
        if _is_wrong_place(status):
            return ["background-color: rgba(255, 75, 75, 0.18);"] * len(row)
        return [""] * len(row)

    return df.style.apply(_highlight_row, axis=1)


# ======================================================================
# تهيئة الجلسة وتسجيل الدخول
# ======================================================================
if "logged_in_user" not in st.session_state:
    st.session_state.logged_in_user = None
if "login_history" not in st.session_state:
    st.session_state.login_history = []
if "departments" not in st.session_state:
    st.session_state.departments = load_departments_data()
if "catalog" not in st.session_state:
    st.session_state.catalog = {}
if "inventory_rows" not in st.session_state:
    st.session_state.inventory_rows = []
if "last_scan_rows" not in st.session_state:
    st.session_state.last_scan_rows = []
if "gs_sh" not in st.session_state:
    st.session_state.gs_sh = None
if "gs_ws" not in st.session_state:
    st.session_state.gs_ws = None
if "auto_loaded_gs" not in st.session_state:
    st.session_state.auto_loaded_gs = False

users_db = load_users_data()

if not st.session_state.logged_in_user:
    st.title("🔐 تسجيل الدخول — نظام مكتبة الكتب الجامعية")
    if not users_db:
        st.error("تعذر العثور على بيانات المستخدمين. تأكد من رفع users.xlsx أو ضبط ورقة Users.")
        st.stop()

    with st.form("login_form"):
        u_input = st.text_input("اسم المستخدم (username)")
        p_input = st.text_input("كلمة المرور (password)", type="password")
        login_btn = st.form_submit_button("دخول", type="primary")

    if login_btn:
        u_clean = _clean_text(u_input).lower()
        p_clean = _clean_text(p_input)
        rec = users_db.get(u_clean)
        if rec and rec["password"] == p_clean:
            st.session_state.logged_in_user = rec["username"]
            log_user_login(rec["username"])
            st.rerun()
        else:
            st.error("اسم المستخدم أو كلمة المرور غير صحيحة.")
    st.stop()


# ======================================================================
# واجهة المستخدم الرئيسية بعد تسجيل الدخول
# ======================================================================
st.title("📚 نظام التعرف على كتب المكتبة الجامعية — نسخة الويب")

if has_gsheets_secrets() and not st.session_state.auto_loaded_gs and not st.session_state.catalog:
    st.session_state.auto_loaded_gs = True
    try:
        cat, sh, ws = load_catalog_from_gsheets()
        st.session_state.catalog = cat
        st.session_state.gs_sh = sh
        st.session_state.gs_ws = ws
    except Exception:
        pass

with st.sidebar:
    st.markdown(f"**المستخدم الحالي:** `{st.session_state.logged_in_user}`")
    if st.button("🚪 تسجيل الخروج", use_container_width=True):
        st.session_state.logged_in_user = None
        st.rerun()

    st.divider()
    st.header("الإعدادات والبيانات")
    current_cab = st.text_input("رقم الدولاب الحالي (اختياري)", value="")
    search_gn = st.text_input("بحث برقم GN (مثال: 12345 أو GN12345)", value="")
    fast_ocr_mode = st.checkbox("⚡ وضع سريع (قد يقلل الدقة للصور المائلة)", value=False)

    if has_gsheets_secrets():
        if st.button("🔄 تحميل من Google Sheets", use_container_width=True):
            try:
                _cached_users_data.clear()
                _cached_departments_data.clear()
                cat, sh, ws = load_catalog_from_gsheets()
                st.session_state.catalog = cat
                st.session_state.gs_sh = sh
                st.session_state.gs_ws = ws
                st.session_state.departments = load_departments_data()
                st.success(f"تم تحميل {len(cat)} كتاب من Google Sheets.")
            except Exception as ex:
                st.error(f"تعذر الاتصال بـ Google Sheets: {ex}")
    else:
        st.info("لم يُضبط Google Sheets بعد في Secrets؛ يمكنك رفع ملف GN.xlsx مؤقتًا.")

    uploaded_excel = st.file_uploader("رفع ملف GN.xlsx", type=["xlsx", "xls"])
    if uploaded_excel is not None:
        try:
            df_ex = pd.read_excel(uploaded_excel, dtype=str)
            st.session_state.catalog = _df_to_catalog(df_ex)
            st.success(f"تم تحميل {len(st.session_state.catalog)} كتاب من الملف.")
        except Exception as ex:
            st.error(f"خطأ في قراءة ملف الإكسل: {ex}")
    elif not st.session_state.catalog:
        gn_file = _find_file_case_insensitive("GN.xlsx")
        if gn_file:
            try:
                st.session_state.catalog = _df_to_catalog(pd.read_excel(gn_file, dtype=str))
            except Exception:
                pass

catalog = st.session_state.catalog
known_keys = set(catalog.keys())
departments_list = st.session_state.departments or list(DEFAULT_DEPARTMENTS)

if search_gn.strip():
    q = norm_gn(search_gn)
    if q in catalog:
        b = catalog[q]
        st.success(
            f"تم العثور على GN:{q} — العنوان: {b['title'] or '—'} | "
            f"المؤلف: {b['author'] or '—'} | الدولاب: {b['location'] or '—'}"
        )
    else:
        st.warning(f"الرقم GN:{q} غير موجود في الفهرس المحمّل حاليًا.")

tab1, tab2, tab3 = st.tabs(["📷 تحليل صور الأرفف", "📋 سجل الجرد والتصدير", "➕ إضافة مقتنى جديد"])

with tab1:
    files = st.file_uploader(
        "اختر صورة رف أو أكثر",
        type=[e.lstrip(".") for e in IMG_EXT],
        accept_multiple_files=True,
    )
    if files and len(files) > MAX_BATCH_FILES:
        st.warning(f"تم اختيار {len(files)} صور؛ يُنصح بمعالجة {MAX_BATCH_FILES} صور كحد أقصى في الدفعة لتجنب الـ throttle.")

    if st.button("▶️ بدء التحليل", type="primary") and files:
        all_rows = []
        scan_records = []
        progress = st.progress(0.0, text="جاري تجهيز الصور...")
        total = len(files)

        for idx_f, uf in enumerate(files):
            progress.progress(idx_f / total, text=f"جاري تحليل {uf.name} ({idx_f + 1}/{total})...")
            bgr = uploaded_to_bgr(uf, max_side=1800 if fast_ocr_mode else MAX_UPLOAD_SIDE)
            keys, counts, base_bgr, key_boxes, raw_entries = ocr_image_gn(
                bgr,
                known_keys,
                fast_mode=fast_ocr_mode,
            )
            locs_in_img = [catalog[k]["location"] for k in keys if k in catalog and catalog[k].get("location")]
            majority_loc = Counter(locs_in_img).most_common(1)[0][0] if locs_in_img else None

            if not keys:
                scan_records.append({
                    "name": uf.name,
                    "base_bgr": base_bgr,
                    "key_boxes": key_boxes,
                    "keys": [],
                    "rows": [],
                    "raw_entries": raw_entries,
                })
            else:
                img_rows = []
                for k in keys:
                    status, _tag, info = evaluate_key(k, catalog, current_cab, majority_loc)
                    row = {
                        "الصورة": uf.name,
                        "GN": f"GN:{k}",
                        "العنوان": (info or {}).get("title", "—"),
                        "المؤلف": (info or {}).get("author", "—"),
                        "القسم": (info or {}).get("department", "—"),
                        "الدولاب": (info or {}).get("location", "—"),
                        "الحالة": status,
                        "التكرار": counts[k],
                        "المستخدم": st.session_state.logged_in_user,
                        "الوقت": time.strftime("%H:%M:%S"),
                    }
                    img_rows.append(row)
                    all_rows.append(row)
                scan_records.append({
                    "name": uf.name,
                    "base_bgr": base_bgr,
                    "key_boxes": key_boxes,
                    "keys": keys,
                    "rows": img_rows,
                    "raw_entries": raw_entries,
                })

        progress.progress(1.0, text="اكتمل التحليل.")
        st.session_state.last_scan_rows = scan_records

        if all_rows:
            st.session_state.inventory_rows.extend(all_rows)
            if st.session_state.gs_sh is not None:
                try:
                    sh = st.session_state.gs_sh
                    try:
                        inv_ws = sh.worksheet("Inventory")
                    except Exception:
                        inv_ws = sh.add_worksheet(title="Inventory", rows=1000, cols=11)
                        inv_ws.append_row(list(all_rows[0].keys()), value_input_option="USER_ENTERED")
                    inv_ws.append_rows([list(r.values()) for r in all_rows], value_input_option="USER_ENTERED")
                    st.toast("تم حفظ نتائج الجرد في ورقة Inventory داخل Google Sheets.")
                except Exception as ex:
                    st.warning(f"تعذر الحفظ التلقائي في ورقة Inventory: {ex}")

    if st.session_state.last_scan_rows:
        active_filter_1 = render_filter_buttons("tab1_filter_mode")
        for idx, rec in enumerate(st.session_state.last_scan_rows):
            col_img, col_tbl = st.columns([1, 1.6])
            with col_tbl:
                if not rec["rows"]:
                    st.info(f"لم يتم التعرف على أرقام GN واضحة في {rec['name']}.")
                    if rec.get("raw_entries"):
                        with st.expander("عرض النصوص الخام الملتقطة (للتشخيص)"):
                            st.write(rec["raw_entries"])
                    selected_key = None
                else:
                    df_img = filter_inventory_df(pd.DataFrame(rec["rows"]), active_filter_1).reset_index(drop=True)
                    if df_img.empty:
                        st.info("لا توجد صفوف مطابقة للتصفية المختارة في هذه الصورة.")
                        selected_key = None
                    else:
                        options_gn = [str(x).replace("GN:", "") for x in df_img["GN"].tolist()]
                        picked_gn = st.selectbox(
                            "🎯 اختر رقم GN للتأشير عليه بسهم ودائرة في الصورة:",
                            options=["— بدون تأشير —"] + options_gn,
                            key=f"pick_gn_{idx}",
                        )
                        selected_key = None if picked_gn == "— بدون تأشير —" else picked_gn

                        try:
                            event = st.dataframe(
                                style_inventory_df(df_img),
                                use_container_width=True,
                                hide_index=True,
                                on_select="rerun",
                                selection_mode="single-row",
                                key=f"tbl_scan_{idx}",
                            )
                            sel_rows = getattr(getattr(event, "selection", None), "rows", []) or []
                            if sel_rows:
                                row_idx = sel_rows[0]
                                if 0 <= row_idx < len(df_img):
                                    selected_key = str(df_img.loc[row_idx, "GN"]).replace("GN:", "")
                        except TypeError:
                            st.dataframe(style_inventory_df(df_img), use_container_width=True, hide_index=True)

            with col_img:
                annotated_rgb = draw_gn_pointer(rec["base_bgr"], rec["key_boxes"], selected_key=selected_key)
                caption_txt = f"{rec['name']} — التأشير على GN:{selected_key}" if selected_key else rec["name"]
                st.image(annotated_rgb, caption=caption_txt, use_container_width=True)

with tab2:
    if st.session_state.inventory_rows:
        active_filter_2 = render_filter_buttons("tab2_filter_mode")
        df_inv_all = pd.DataFrame(st.session_state.inventory_rows)
        df_inv_view = filter_inventory_df(df_inv_all, active_filter_2)

        if df_inv_view.empty:
            st.info("لا توجد عناصر مطابقة للتصفية المختارة في سجل الجلسة الحالية.")
        else:
            st.dataframe(style_inventory_df(df_inv_view), use_container_width=True, hide_index=True)

        csv_bytes = df_inv_all.to_csv(index=False).encode("utf-8-sig")
        st.download_button(
            "⬇️ تنزيل تقرير الجرد (CSV)",
            data=csv_bytes,
            file_name="inventory_report.csv",
            mime="text/csv",
        )
        if st.button("🗑️ مسح سجل الجلسة الحالية"):
            st.session_state.inventory_rows = []
            st.session_state.last_scan_rows = []
            st.rerun()
    else:
        st.info("لا توجد عناصر مجرودة في هذه الجلسة بعد.")

with tab3:
    default_dept_idx = 0
    if "Electrical eng" in departments_list:
        default_dept_idx = departments_list.index("Electrical eng")

    with st.form("new_book_form"):
        c1, c2 = st.columns(2)
        with c1:
            new_gn = st.text_input("الرقم العام (GN) *")
            new_title = st.text_input("العنوان *")
            new_author = st.text_input("المؤلف")
        with c2:
            new_dept = st.selectbox("القسم", options=departments_list, index=default_dept_idx)
            new_loc = st.text_input("الدولاب / مكان الكتاب (location) *")
            new_shelf = st.text_input("الرف (shelf)")
        submitted = st.form_submit_button("💾 حفظ المقتنى", type="primary")

    if submitted:
        k = norm_gn(new_gn)
        if not gn_len_ok(k) or not new_title.strip() or not new_loc.strip():
            st.error("يرجى إدخال رقم GN صحيح (1-5 خانات) والعنوان والدولاب.")
        else:
            record = {
                "GN": k,
                "location": new_loc.strip(),
                "title": new_title.strip(),
                "author": new_author.strip(),
                "department": str(new_dept).strip(),
                "shelf": new_shelf.strip(),
                "added_by": st.session_state.logged_in_user,
                "updated_at": time.strftime("%Y-%m-%d %H:%M"),
            }
            st.session_state.catalog[k] = record
            if st.session_state.gs_ws is not None:
                try:
                    append_to_gsheets(st.session_state.gs_ws, record)
                    st.success(f"تمت إضافة GN:{k} وحفظه في Google Sheets.")
                except Exception as ex:
                    st.warning(f"أُضيف في الجلسة ولكن تعذر الحفظ في Google Sheets: {ex}")
            else:
                st.success(f"تمت إضافة GN:{k} في الجلسة الحالية.")

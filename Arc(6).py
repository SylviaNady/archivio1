# -*- coding: utf-8 -*-
"""
برنامج مكتبة الكتب الجامعية
- يقرأ الرقم العام (GN) من ملصقات الكتب في صور الأرفف (حتى لو الصورة/الملصقات مائلة)
- يتعرف على الكتاب بشكله (الكعب) اعتمادًا على الصور المرجعية في booksimg
- يقارن مكان الكتاب في ملف GN.xlsx (عمود location = رقم الدولاب) برقم الدولاب الحالي المكتوب في الواجهة، وإن تُرك فارغًا فبأغلبية الكتب في نفس الرف

المتطلبات:
    pip install opencv-contrib-python pillow pandas openpyxl numpy pytesseract
    + (اختياري) برنامج Tesseract OCR (على ويندوز: https://github.com/UB-Mannheim/tesseract/wiki)
    لو لم يوجد Tesseract (أو لم يعمل، كما في ويندوز 7) يثبّت البرنامج rapidocr-onnxruntime تلقائيًا ويستعمله.
    ويندوز 7 + بايثون 3.8: استعمل الإصدارات الموجودة في requirements_win7.txt
    (اختياري) pip install pyzbar  لقراءة الباركود نفسه إن كانت الصورة عالية الدقة
"""
import os
import re
import sys
import json
import hashlib
import hmac
import time
import shutil
import queue
import threading
import traceback
import subprocess
from concurrent.futures import ThreadPoolExecutor
import tempfile
import site
import importlib
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog
from collections import Counter

os.environ.setdefault("OMP_THREAD_LIMIT", "1")   # كل عملية Tesseract بخيط واحد ليتوازى العمل بين الملصقات
import cv2
import numpy as np
import pandas as pd
from PIL import Image, ImageTk, ImageOps, ImageDraw

try:
    import pytesseract
    from pytesseract import Output
except Exception:
    pytesseract = None
    Output = None

try:
    import winsound
except Exception:
    winsound = None

# ======================================================================
#                              الإعدادات
# ======================================================================
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
BOOKS_DIR = os.path.join(BASE_DIR, "booksimg")        # الصور المرجعية للأرفف
INDEX_DIR = os.path.join(BOOKS_DIR, "index")          # صور كعوب الكتب المستخرجة (فهرس الشكل)
INDEX_JSON = os.path.join(INDEX_DIR, "done.json")     # الصور المرجعية التي تمت فهرستها
SCANS_DIR = os.path.join(BASE_DIR, "scans")           # الصور الملتقطة بالكاميرا للتحليل
EXCEL_PATH = os.path.join(BASE_DIR, "GN.xlsx")
USERS_PATH = os.path.join(BASE_DIR, "users.json")          # مستخدمو الجرد (كلمات المرور مشفّرة)
DEPT_FILE = os.path.join(BASE_DIR, "departments.txt")      # (اختياري) أقسام إضافية، قسم في كل سطر
INVENTORY_DIR = os.path.join(BASE_DIR, "inventory")        # جلسات وتقارير الجرد
BACKUP_DIR = os.path.join(BASE_DIR, "backup")              # نسخ احتياطية من GN.xlsx
LOST_PATH = os.path.join(BASE_DIR, "lost.xlsx")            # ملف الفاقد
USERS_XLSX_PATH = os.path.join(BASE_DIR, "users.xlsx")     # مستخدمو التعديل وإدخال المقتنيات (اسم + كلمة مرور)
EDIT_SESSION_MINUTES = 10                                  # بعد تسجيل الدخول لا يُطلب ثانية لمدة كذا دقيقة (0 = اطلبه كل مرة)
DEPARTMENTS = ["Electrical eng"]                           # أقسام الجرد (أضف هنا أو في departments.txt)
PASSWORD_MIN = 4                                           # أقل طول لكلمة المرور
USERNAME_MAX = 30
IMG_EXT = (".jpg", ".jpeg", ".png", ".bmp", ".webp", ".tif", ".tiff")

# ---- إعدادات الميل والأرفف (الخاصة بطلبك) ----
# الزوايا الإضافية (بالدرجات) التي تُجرَّب حول زاوية ميل الكتب المكتشفة تلقائيًا.
# زِد القيم لو الملصقات مائلة بشكل متفاوت: مثال (-16,-8,0,8,16)
ANGLE_OFFSETS = (-4, 2, 8)
# DEEP_SCAN=True: يقرأ الصورة كاملة بزوايا متعددة بالإضافة لقراءة كل ملصق (أدق لكن أبطأ)
DEEP_SCAN = True
# تكبير الصورة قبل قراءة النص. الأرقام الأكبر أدق لكن أبطأ (الهدف: أطول ضلع بالبكسل)
OCR_TARGET_SIDE = 3000
OCR_MAX_SCALE = 3.0
# تسامح اعتبار الكتب في نفس الرف = SHELF_FACTOR × طول الملصق (موازيًا للكعب)
SHELF_FACTOR = 1.5
# حدود قبول التعرف بالشكل (0..1)
SHAPE_ACCEPT = 0.55     # أقل درجة لقبول تعرف كتاب بشكله
SHAPE_MARGIN = 0.06     # أقل فرق بين أفضل تطابق وثاني تطابق
CROP_W, CROP_H = 96, 288

# ---- إعدادات الفيديو والويب كام ----
VIDEO_STEP_SEC = 0.25     # ملف الفيديو: نقرأ إطارًا كل كم ثانية
WEBCAM_INTERVAL = 0.2     # أقل فاصل (ثانية) بين معالجة إطارين من الويب كام (المعالجة نفسها أبطأ عادةً)
CAMERA_INDEX = 0          # رقم الكاميرا (0 = الأولى، 1 = الثانية ...)
CAMERA_SIZE = (1920, 1080)  # دقة الالتقاط المطلوبة (الكاميرا تختار الأقرب لما تدعمه)
VIDEO_MAX_SIDE = 1920     # أطول ضلع للإطار قبل المعالجة (الأكبر يُصغَّر لتسريع القراءة)
VIDEO_MAX_LABELS = 14     # أقصى عدد ملصقات مرشّحة تُقرأ في الإطار الواحد
GN_MIN_DIGITS = 1         # الرقم العام المقبول: من خانة واحدة ...
GN_MAX_DIGITS = 5         # ... حتى 5 خانات (أي رقم أطول يُرفض، مثل BibID)
TILT_PREFERENCE = 1.8       # الميل الكبير (أفقي تقريبًا) يُعتمد فقط لو كانت قوته ≥ هذه النسبة × قوة الاتجاه الرأسي
FUZZY_MIN_DIGITS = 5      # أقل طول للرقم حتى يُصحَّح تلقائيًا بمقارنته بالإكسل
MIN_SEEN_UNKNOWN_SHORT = 3   # رقم غير معروف أقل من 4 خانات: يُقبل بعد رؤيته 3 مرات (غالبًا قراءة مقطوعة)
MIN_SEEN_UNKNOWN = 2      # رقم غير موجود في الإكسل لا يُقبل إلا بعد رؤيته هذا العدد من المرات

# ======================================================================
#     محرك OCR الموحّد: Tesseract أولًا، وإلا RapidOCR (يُثبَّت تلقائيًا)
# ======================================================================
TESSERACT_CANDIDATES = [
    os.path.join(BASE_DIR, "Tesseract-OCR", "tesseract.exe"),      # نسخة محمولة بجوار البرنامج
    r"C:\Program Files\Tesseract-OCR\tesseract.exe",
    r"C:\Program Files (x86)\Tesseract-OCR\tesseract.exe",
]
AUTO_INSTALL_RAPIDOCR = True   # عند غياب Tesseract (أو عدم اشتغاله): ثبّت rapidocr-onnxruntime تلقائيًا
OCR_WORKERS = max(1, min(6, os.cpu_count() or 2))   # عدد الملصقات/المربعات التي تُقرأ بالتوازي (Tesseract)
GN_EARLY_EXIT = True    # قراءتان متفقتان ورقمهما في الإكسل: نتخطى إعادة قراءة السطر (توفير بلا خسارة دقة)
TILE_SKIP_READ = True   # في المسح العميق: تخطّي الملصقات التي قُرئ رقمها فعلًا (أكبر توفير: غالبًا لا يبقى شيء لمسحه)
LABEL_PROBE = False     # فحص سريع بدقة منخفضة قبل القراءة الكاملة: جرّبته فأضاع GN:63 (يحتاج الملصق تكبير x4)، لذلك متوقف
LINE_READ = True        # قراءة سطر GN وحده بعدة أحجام/معالجات ثم التصويت (أدق وأسرع للملصقات الصغيرة)
RAPID_FAST = True       # RapidOCR: مسح الصورة كلها على مربعات كبيرة (2-4 استدعاءات لكل زاوية) بدل قراءة كل ملصق بعدة استدعاءات
RAPID_MIN_SCORE = 0.8   # أقل ثقة يقبلها البرنامج من RapidOCR لسطر نصي (يمنع الأرقام المهلوَسة)
RAPID_LINE_MIN_SCORE = 0.6   # أقل ثقة لقراءة سطر واحد بـ RapidOCR (التصويت بين عدة قراءات يعوّض)
RAPID_FALLBACK_TILES = False  # لو لم يجد مسح الأسطر شيئًا: هل نجرّب القراءة الكاملة البطيئة بـ RapidOCR؟
TILE_SKIP_DARK = True   # في المسح العميق: تخطّي المربعات التي لا فيها مناطق فاتحة (لا ملصقات بيضاء)
TILE_MIN_BRIGHT = 0.02  # أقل نسبة بكسلات فاتحة لتُقرأ المربّع


def _is_win7_or_older():
    try:
        return sys.platform == "win32" and tuple(sys.getwindowsversion()[:2]) < (6, 2)
    except Exception:
        return False


def _no_window():
    return getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0


def _tlog(text):
    """سجل بسيط للأزمنة (ocr_timing.log) لمعرفة أين يضيع الوقت على الأجهزة البطيئة."""
    try:
        with open(os.path.join(BASE_DIR, "ocr_timing.log"), "a", encoding="utf-8") as fh:
            fh.write(time.strftime("%H:%M:%S ") + text + "\n")
    except Exception:
        pass


class OcrEngine:
    """واجهة واحدة لقراءة النص: string() و data() تعملان بنفس الشكل سواء كان المحرك Tesseract أو RapidOCR."""

    def __init__(self):
        self.name = None                 # "tesseract" | "rapid" | None
        self.tess_major = 5
        self._rapid = None
        self._rec_only_ok = None
        self._rapid_lock = threading.Lock()
        self.install_state = "idle"      # idle | running | done | failed
        self.last_error = ""
        self.detect()

    # ---------- الحالة
    @property
    def ready(self):
        return self.name is not None

    @property
    def parallel(self):
        return self.name == "tesseract"      # Tesseract عملية مستقلة لكل استدعاء فيتوازى؛ RapidOCR يستخدم أنوية الجهاز داخليًا

    @property
    def title(self):
        return {"tesseract": "Tesseract", "rapid": "RapidOCR"}.get(self.name, "—")

    # ---------- الكشف
    def detect(self):
        """يختار المحرك العامل: Tesseract لو يعمل فعلًا (حتى على ويندوز 7)، وإلا RapidOCR."""
        self.last_error = ""
        if self._try_tesseract():
            self.name = "tesseract"
        elif self._try_rapid():
            self.name = "rapid"
        else:
            self.name = None
        return self.ready

    @staticmethod
    def _find_tesseract_exe():
        for p in TESSERACT_CANDIDATES:
            if os.path.isfile(p):
                return p
        return shutil.which("tesseract")

    @staticmethod
    def _smoke_image():
        img = np.full((70, 260), 255, np.uint8)
        cv2.putText(img, "GN:1234", (8, 50), cv2.FONT_HERSHEY_SIMPLEX, 1.3, 0, 2, cv2.LINE_AA)
        return img

    def _try_tesseract(self):
        global pytesseract, Output
        if pytesseract is None:
            try:
                import pytesseract as _pt
                from pytesseract import Output as _out
                pytesseract, Output = _pt, _out
            except Exception:
                return False
        exe = self._find_tesseract_exe()
        if not exe:
            return False
        try:
            pytesseract.pytesseract.tesseract_cmd = exe
            ver = pytesseract.get_tesseract_version()
            self.tess_major = int(str(ver).split(".")[0])
            # اختبار تشغيل حقيقي: على ويندوز 7 قد يوجد الملف ولا يعمل (DLL ناقصة / لغة eng غير موجودة)
            pytesseract.image_to_string(self._smoke_image(), config="--psm 7", timeout=40)
            return True
        except Exception as ex:
            self.last_error = "Tesseract: " + str(ex)[:300]
            return False

    @staticmethod
    def _add_user_site():
        try:
            p = site.getusersitepackages()
            if p and os.path.isdir(p) and p not in sys.path:
                sys.path.append(p)
        except Exception:
            pass

    def _try_rapid(self):
        if self._rapid is not None:
            return True
        try:
            importlib.invalidate_caches()
            self._add_user_site()
            from rapidocr_onnxruntime import RapidOCR
            try:                       # استغلال أنوية المعالج (يتجاهله الإصدار الذي لا يدعمه)
                eng = RapidOCR(intra_op_num_threads=max(1, os.cpu_count() or 1), inter_op_num_threads=1)
            except Exception:
                eng = RapidOCR()
            self._rapid_call(eng, self._smoke_image())
            self._rapid = eng
            return True
        except Exception as ex:
            self.last_error = "RapidOCR: " + str(ex)[:300]
            return False

    # ---------- RapidOCR
    @staticmethod
    def _rapid_call(eng, img):
        if img.ndim == 2:
            img = cv2.cvtColor(img, cv2.COLOR_GRAY2BGR)
        try:
            out = eng(img, use_cls=False)       # اتجاه الملصق نجرّبه نحن (أسرع من مصنّف الاتجاه)
        except TypeError:
            out = eng(img)
        if isinstance(out, tuple):
            out = out[0]
        return out or []

    def _rapid_rec_line(self, img):
        """قراءة سطر نصي واحد (بدون مرحلة الكشف): أسرع بكثير من قراءة صورة كاملة. يرجع النص فقط."""
        if img.ndim == 2:
            img = cv2.cvtColor(img, cv2.COLOR_GRAY2BGR)
        if self._rec_only_ok is not False:
            try:
                with self._rapid_lock:
                    out = self._rapid(img, use_det=False, use_cls=False, use_rec=True)
                out = out[0] if isinstance(out, tuple) else out
                self._rec_only_ok = True
                if not out:
                    return ""
                first = out[0]
                text, score = (first[1], first[2]) if len(first) >= 3 else (first[0], first[1])
                return str(text) if float(score) >= RAPID_LINE_MIN_SCORE else ""
            except Exception as ex:
                if self._rec_only_ok is None:       # الإصدار لا يدعم قراءة السطر وحده: نرجع للقراءة الكاملة
                    self._rec_only_ok = False
                    _tlog("RapidOCR: use_det=False غير مدعوم، سنستعمل القراءة الكاملة: " + str(ex)[:120])
                else:
                    return ""
        return " ".join(t for _b, t, _s in self._rapid_lines(img))

    def _rapid_lines(self, img):
        with self._rapid_lock:
            raw = self._rapid_call(self._rapid, img)
        lines = []
        for item in raw:
            try:
                box = np.array(item[0], dtype=np.float32).reshape(-1, 2)
                txt = str(item[1]).strip()
                try:
                    score = float(item[2])
                except Exception:
                    score = 1.0
            except Exception:
                continue
            if txt and score >= RAPID_MIN_SCORE:      # ثقة منخفضة = غالبًا نص مهلوَس (مثل GN:285 من خط عربي)
                lines.append((box, txt, score))
        return lines

    # ---------- واجهة القراءة الموحّدة
    def _tess_cfg(self, psm, whitelist=None):
        cfg = "--psm %d -c tessedit_do_invert=0" % psm        # ملصقات سوداء على أبيض: لا حاجة لمرور القلب
        if self.tess_major >= 4:
            cfg = "--oem 1 " + cfg                            # LSTM فقط (أسرع)
        if whitelist:
            cfg += " -c tessedit_char_whitelist=" + whitelist
        return cfg

    def string(self, img, psm=6, whitelist=None):
        """مثل pytesseract.image_to_string."""
        if self.name == "tesseract":
            return pytesseract.image_to_string(img, config=self._tess_cfg(psm, whitelist))
        if self.name == "rapid" and psm == 7:              # سطر واحد: قراءة بدون كشف
            return self._rapid_rec_line(img)
        if self.name == "rapid":
            items = []
            for box, txt, _sc in self._rapid_lines(img):
                items.append((float(box[:, 1].mean()), float(box[:, 1].max() - box[:, 1].min()),
                              float(box[:, 0].min()), txt))
            items.sort()
            rows, cur, cur_y, cur_h = [], [], None, 1.0
            for cy, h, x, txt in items:
                if cur and abs(cy - cur_y) <= 0.5 * max(h, cur_h):
                    cur.append((x, txt))
                else:
                    if cur:
                        rows.append(cur)
                    cur, cur_y, cur_h = [(x, txt)], cy, h
            if cur:
                rows.append(cur)
            return "\n".join(" ".join(t for _x, t in sorted(r)) for r in rows)
        self.require()

    def data(self, img, psm=6):
        """مثل pytesseract.image_to_data(output_type=DICT): كلمات مع إحداثياتها ورقم السطر."""
        if self.name == "tesseract":
            return pytesseract.image_to_data(img, config=self._tess_cfg(psm), output_type=Output.DICT)
        if self.name != "rapid":
            self.require()
        d = {k: [] for k in ("text", "left", "top", "width", "height", "block_num", "par_num", "line_num", "conf")}
        for i, (box, txt, score) in enumerate(self._rapid_lines(img), 1):
            l, t = float(box[:, 0].min()), float(box[:, 1].min())
            r, b = float(box[:, 0].max()), float(box[:, 1].max())
            words = txt.split()
            if not words:
                continue
            total = float(sum(len(w) for w in words) + len(words) - 1)
            horiz = (r - l) >= (b - t)
            pos = 0.0
            for w in words:
                f0, f1 = pos / total, (pos + len(w)) / total
                pos += len(w) + 1
                if horiz:
                    wl, wt, ww, wh = l + f0 * (r - l), t, (f1 - f0) * (r - l), b - t
                else:
                    wl, wt, ww, wh = l, t + f0 * (b - t), r - l, (f1 - f0) * (b - t)
                d["text"].append(w)
                d["left"].append(int(wl))
                d["top"].append(int(wt))
                d["width"].append(max(1, int(ww)))
                d["height"].append(max(1, int(wh)))
                d["block_num"].append(i)
                d["par_num"].append(1)
                d["line_num"].append(1)
                d["conf"].append(int(score * 100))
        return d

    # ---------- رسائل الخطأ
    def require(self):
        if self.ready:
            return
        if self.install_state == "running":
            raise RuntimeError("جاري تثبيت محرك القراءة RapidOCR في الخلفية ...\nانتظر حتى تظهر رسالة اكتمال التثبيت ثم أعد المحاولة.")
        raise RuntimeError(self.explain())

    def explain(self):
        win7 = _is_win7_or_older()
        pin = "onnxruntime==1.14.1" if win7 else "onnxruntime"
        lines = ["لا يوجد محرك OCR يعمل على هذا الجهاز.",
                 "• Tesseract: غير موجود أو لا يعمل  (https://github.com/UB-Mannheim/tesseract/wiki)",
                 "• RapidOCR: لم يُثبَّت تلقائيًا (يلزم اتصال بالإنترنت)."]
        if self.last_error:
            lines += ["", "آخر خطأ:", self.last_error[-400:]]
        lines += ["", "للتثبيت اليدوي نفّذ في CMD:",
                  f"pip install {pin} pyclipper shapely PyYAML six tqdm",
                  "pip install --no-deps rapidocr-onnxruntime"]
        if win7:
            lines += ["", "ويندوز 7: يلزم Service Pack 1 + تحديث KB2999226 + Visual C++ Redistributable 2015-2019 (x64/x86 حسب بايثون)."]
        lines += ["", "تفاصيل التثبيت في الملف: ocr_install.log"]
        return "\n".join(lines)

    # ---------- التثبيت التلقائي لـ RapidOCR
    def install_async(self, progress=None, done=None):
        """يثبّت rapidocr-onnxruntime في خيط خلفي. progress(msg) و done(ok) تُستدعيان من الخيط الخلفي."""
        if self.install_state == "running":
            return False
        self.install_state = "running"

        def run():
            ok = False
            try:
                ok = self._install(progress or (lambda m: None))
            except Exception:
                self.last_error = traceback.format_exc()[-500:]
            self.install_state = "done" if ok else "failed"
            if done:
                try:
                    done(ok)
                except Exception:
                    pass

        threading.Thread(target=run, daemon=True).start()
        return True

    @staticmethod
    def _log(text):
        try:
            with open(os.path.join(BASE_DIR, "ocr_install.log"), "a", encoding="utf-8") as fh:
                fh.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n" + text + "\n\n")
        except Exception:
            pass

    def _pip(self, args, progress, label):
        if getattr(sys, "frozen", False):
            self.last_error = "البرنامج مجمّع كملف exe ولا يستطيع تشغيل pip. ثبّت الحزم يدويًا."
            return False
        base = [sys.executable, "-m", "pip", "install", "--disable-pip-version-check", "--no-input", "--prefer-binary"]
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        opts, out = [], ""
        for _attempt in range(3):
            progress(label)
            cmd = base + opts + list(args)
            try:
                r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env,
                                   creationflags=_no_window(), timeout=1800, encoding="utf-8", errors="replace")
                out, rc = r.stdout or "", r.returncode
            except Exception as ex:
                out, rc = str(ex), -1
            self._log(" ".join(cmd) + "\n" + out[-4000:])
            if rc == 0:
                return True
            low = out.lower()
            if "--user" not in opts and any(s in low for s in ("permission denied", "errno 13", "access is denied", "winerror 5")):
                opts = opts + ["--user"]                      # لا صلاحية الكتابة في مجلد بايثون
                continue
            if "--trusted-host" not in opts and ("ssl" in low or "certificate" in low):
                opts = opts + ["--trusted-host", "pypi.org", "--trusted-host", "files.pythonhosted.org",
                               "--trusted-host", "pypi.python.org"]   # شهادات قديمة (ويندوز 7)
                continue
            break
        self.last_error = ("pip: " + out[-450:]) if out else "pip فشل"
        return False

    def _install(self, progress):
        win7 = _is_win7_or_older()
        # 1) Tesseract موجود لكن مكتبة pytesseract ناقصة
        if pytesseract is None and self._find_tesseract_exe():
            if self._pip(["pytesseract"], progress, "تثبيت pytesseract ...") and self.detect():
                return True
        # 2) RapidOCR: على ويندوز 7 آخر إصدار onnxruntime يعمل هو 1.14.x
        specs = (["onnxruntime==1.14.1"], ["onnxruntime<1.15"], ["onnxruntime"]) if win7 else (["onnxruntime"],)
        if not any(self._pip(s, progress, "تثبيت onnxruntime (محرك الاستدلال) ...") for s in specs):
            return False
        if not self._pip(["pyclipper", "shapely", "PyYAML", "six", "tqdm", "Pillow"], progress, "تثبيت مكتبات RapidOCR المساعدة ..."):
            return False
        # --no-deps حتى لا يثبّت opencv-python فوق opencv-contrib-python الموجودة فيفسد cv2
        if not self._pip(["--no-deps", "rapidocr-onnxruntime"], progress, "تثبيت rapidocr-onnxruntime ..."):
            return False
        progress("تحميل نماذج RapidOCR واختبارها ...")
        return self.detect()


OCR = OcrEngine()

GREEN, RED, ORANGE, GRAY, MAGENTA = (0, 170, 0), (0, 0, 220), (0, 140, 255), (128, 128, 128), (255, 0, 255)

for _d in (BOOKS_DIR, INDEX_DIR, SCANS_DIR, INVENTORY_DIR, BACKUP_DIR):
    os.makedirs(_d, exist_ok=True)


# ======================================================================
#                              أدوات عامة
# ======================================================================
ARABIC_DIGITS = str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹", "01234567890123456789")
LOC_NAMES = ("location", "loc", "الدولاب", "رقم الدولاب", "مكان الكتاب", "المكان", "الموقع")
SHELF_NAMES = ("shelf", "الرف", "رقم الرف", "shelf no", "shelf_no")
TITLE_NAMES = ("title", "العنوان", "عنوان الكتاب", "اسم الكتاب", "book title")
AUTHOR_NAMES = ("author", "authors", "المؤلف", "اسم المؤلف", "المؤلفون")
USER_NAMES = ("username", "user name", "user", "name", "اسم المستخدم", "المستخدم", "الاسم")
PASS_NAMES = ("password", "pass", "pwd", "كلمة المرور", "كلمة السر", "الرقم السري", "باسورد")
DATE_NAMES = ("date", "تاريخ التعديل", "تاريخ", "modified date", "last modified")
MODBY_NAMES = ("modified by", "modified_by", "modifiedby", "عدل بواسطة", "المعدل", "تم التعديل بواسطة")
DEPT_WORDS = ("dept", "department", "قسم")        # أي عنوان يحتوي إحدى هذه الكلمات يُعتبر عمود القسم
TITLE_WORDS = ("title", "عنوان")
AUTHOR_WORDS = ("author", "مؤلف")
DEPT_NAMES = ("department", "departments", "dept", "القسم", "اسم القسم")
GN_NAMES = ("gn", "g.n", "g n", "الرقم العام", "رقم عام", "رقم الكتاب العام", "الرقم")


def norm_gn(value):
    """توحيد الرقم العام للمقارنة: أرقام فقط بدون أصفار بادئة."""
    s = str(value).strip().upper().replace("GN", "").translate(ARABIC_DIGITS)
    s = re.sub(r"\.0+$", "", s)
    s = re.sub(r"\D", "", s)
    return s.lstrip("0") or ("0" if s else "")


def lev1(a, b):
    """هل المسافة بين النصين <= 1 (استبدال/إضافة/حذف حرف واحد)؟"""
    if a == b:
        return True
    la, lb = len(a), len(b)
    if abs(la - lb) > 1:
        return False
    if la == lb:
        return sum(x != y for x, y in zip(a, b)) == 1
    if la > lb:
        a, b = b, a
    for i in range(len(b)):
        if b[:i] + b[i + 1:] == a:
            return True
    return False


def fuzzy_match(key, known):
    """تصحيح خطأ حرف واحد في قراءة الرقم بالاعتماد على أرقام ملف الإكسل (لو النتيجة وحيدة)."""
    hits = [k for k in known if lev1(key, k)]
    return hits[0] if len(hits) == 1 else None


def read_image(path):
    img = Image.open(path)
    img = ImageOps.exif_transpose(img).convert("RGB")
    return cv2.cvtColor(np.array(img), cv2.COLOR_RGB2BGR)


def save_image(path, img):
    ext = os.path.splitext(path)[1] or ".jpg"
    cv2.imencode(ext, img)[1].tofile(path)


def capture_from_camera():
    """يفتح الكاميرا: مسافة = التقاط، ESC = إلغاء."""
    cap = cv2.VideoCapture(0, cv2.CAP_DSHOW) if os.name == "nt" else cv2.VideoCapture(0)
    if not cap.isOpened():
        messagebox.showerror("الكاميرا", "تعذر فتح الكاميرا.")
        return None
    frame_out, win = None, "Camera - SPACE: capture / ESC: cancel"
    while True:
        ok, frame = cap.read()
        if not ok:
            break
        cv2.imshow(win, frame)
        k = cv2.waitKey(1) & 0xFF
        if k == 32:
            frame_out = frame.copy()
            break
        if k == 27 or cv2.getWindowProperty(win, cv2.WND_PROP_VISIBLE) < 1:
            break
    cap.release()
    cv2.destroyAllWindows()
    return frame_out


# ======================================================================
#                 قراءة الأرقام العامة من الصورة (OCR مع تحمل الميل)
# ======================================================================
DIGIT_FIX = str.maketrans({"!": "1", "|": "1", "l": "1", "I": "1", "i": "1", "O": "0", "o": "0",
                           "S": "5", "s": "5", "B": "8", "Z": "2", "z": "2", "g": "9", "q": "9"})
GN_CHARS = "0-9OoIil!|SsBZzgq"
GN_RE = re.compile(r"(?<![A-Za-z])G\s*N\s*[:;.,\-_=]?\s*([%s]{1,7})" % GN_CHARS, re.I)   # (?<!حرف): GN لا تُلتقط من وسط كلمة (design 285)
GN_ONLY_RE = re.compile(r"G\s*N\s*[:;.,\-_=]?$", re.I)
NUM_RE = re.compile(r"[%s]{1,7}$" % GN_CHARS)


def _digits(s):
    return re.sub(r"\D", "", s.translate(DIGIT_FIX))


def find_col(cols, names, contains=()):
    """يجد عمودًا: تطابق تام مع الأسماء أولًا، ثم أي عنوان يحتوي كلمة مفتاحية. cols: {عنوان_صغير: العنوان الأصلي/رقم العمود}."""
    for n in names:
        if n in cols:
            return cols[n]
    for key, orig in cols.items():
        if any(w in key for w in contains):
            return orig
    return None


def guess_department_column(df, used):
    """لو لم نجد عمود القسم بالاسم: نبحث عن عمود أغلب قيمه أسماء أقسام معروفة (DEPARTMENTS / departments.txt)."""
    known = {d.strip().lower() for d in load_departments()}
    best, best_ratio = None, 0.5
    for c in df.columns:
        if c in used:
            continue
        vals = df[c].dropna().astype(str).str.strip().str.lower()
        if len(vals) and float(vals.isin(known).mean()) >= best_ratio:
            best, best_ratio = c, float(vals.isin(known).mean())
    return best


def gn_label(key):
    """شكل عرض الرقم العام في الواجهة: GN:1879 (التخزين بالرقم فقط بدون GN:)."""
    return f"GN:{key}"


def gn_len_ok(n):
    """هل طول الرقم (بدون الأصفار البادئة) بين GN_MIN_DIGITS و GN_MAX_DIGITS؟"""
    if not n:
        return False
    return GN_MIN_DIGITS <= len(n.lstrip("0") or "0") <= GN_MAX_DIGITS


def gn_numbers(text):
    """كل الأرقام العامة المسبوقة بـ GN في النص، بعد تصحيح الأحرف المشابهة للأرقام وتطبيق حد الطول."""
    out = []
    for m in GN_RE.finditer(text):
        g = m.group(1)
        if not re.search(r"\d", g):          # لازم رقم حقيقي واحد على الأقل (يمنع كلمات مثل GNOSIS)
            continue
        n = _digits(g)
        tail = re.match(r"[ \t]{1,2}(\d{1,3})(?![A-Za-z0-9])", text[m.end():])      # GN:8 8 -> الرقم الثاني منفصل بمسافة
        if tail and re.fullmatch(r"\d+", g) and gn_len_ok(n + tail.group(1)):
            out.append(n + tail.group(1))
        if gn_len_ok(n):
            out.append(n)
            continue
        # القراءة أطول من الحد: ربما حرف زائد اتقرأ كرقم، مثل النقطتين بعد GN (GNi19522 -> 119522)
        # أو حرف في آخر الرقم (19522l -> 195221). نجرب إزالته من البداية أو النهاية.
        look = "OoIil!|SsBZzgq"
        for t in (g.lstrip(look), g.rstrip(look), g.strip(look)):
            n2 = _digits(t)
            if t != g and re.search(r"\d", t) and gn_len_ok(n2):
                out.append(n2)
                break
    return out


def estimate_spine_angle(gray):
    """زاوية اتجاه الكعوب السائدة (بالدرجات، 90 = رأسي تمامًا)."""
    s = 800.0 / max(gray.shape[:2])
    g = cv2.GaussianBlur(cv2.resize(gray, None, fx=s, fy=s), (3, 3), 0)
    edges = cv2.Canny(g, 50, 150)
    lines = cv2.HoughLinesP(edges, 1, np.pi / 180, 60, minLineLength=80, maxLineGap=6)
    if lines is None:
        return 90.0
    lines = np.asarray(lines).reshape(-1, 4)      # يعمل مع كل إصدارات OpenCV
    hist = np.zeros(180)
    for x1, y1, x2, y2 in lines:
        ang = np.degrees(np.arctan2(y2 - y1, x2 - x1)) % 180
        hist[int(ang) % 180] += np.hypot(x2 - x1, y2 - y1)
    sm = np.convolve(np.r_[hist[-3:], hist, hist[:3]], np.ones(7) / 7, "valid")
    wide = sm.copy()
    wide[:15] = 0
    wide[166:] = 0                # يشمل الكتب المائلة جدًا أو المستلقية (حتى ~75° عن الرأسي)
    if wide.max() <= 0:
        return 90.0
    near = sm.copy()
    near[:45] = 0
    near[136:] = 0                # الاتجاه الرأسي تقريبًا (الأشيع: كتب واقفة)
    a_wide = int(np.argmax(wide))
    if 45 <= a_wide < 136 or near.max() <= 0:
        return float(a_wide)
    # حواف الرف والملصقات الأفقية قد تتفوق قليلًا على خطوط الكعوب: لا نعتمد الميل الكبير إلا لو كان أقوى بوضوح
    return float(a_wide) if wide[a_wide] >= TILT_PREFERENCE * near.max() else float(np.argmax(near))


def _rotate(g, angle):
    h, w = g.shape[:2]
    c = (w / 2, h / 2)
    M = cv2.getRotationMatrix2D(c, angle, 1.0)
    cos, sin = abs(M[0, 0]), abs(M[0, 1])
    nw, nh = int(h * sin + w * cos), int(h * cos + w * sin)
    M[0, 2] += nw / 2 - c[0]
    M[1, 2] += nh / 2 - c[1]
    return cv2.warpAffine(g, M, (nw, nh), flags=cv2.INTER_CUBIC, borderValue=255), M


def find_white_labels(img):
    """يكتشف الملصقات البيضاء المستطيلة (بعدة عتبات سطوع) ويرجع مراكزها وأبعادها."""
    hsv = cv2.cvtColor(img, cv2.COLOR_BGR2HSV)
    A = img.shape[0] * img.shape[1]
    out = []
    for tv, ts in ((170, 60), (150, 70), (190, 50)):
        mask = ((hsv[..., 2] > tv) & (hsv[..., 1] < ts)).astype(np.uint8) * 255
        mask = cv2.morphologyEx(mask, cv2.MORPH_CLOSE, cv2.getStructuringElement(cv2.MORPH_RECT, (9, 9)))
        mask = cv2.morphologyEx(mask, cv2.MORPH_OPEN, cv2.getStructuringElement(cv2.MORPH_RECT, (5, 5)))
        cs, _ = cv2.findContours(mask, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
        for c in cs:
            a = cv2.contourArea(c)
            if not (0.004 * A < a < 0.16 * A):          # يشمل الملصقات الكبيرة عند التقريب
                continue
            rect = cv2.minAreaRect(c)
            (cx, cy), (w, h), _ang = rect
            if w * h == 0 or a / (w * h) < 0.7:
                continue
            lo, hi = min(w, h), max(w, h)
            if not (1.3 < hi / lo < 2.8):
                continue
            if any(np.hypot(o["cx"] - cx, o["cy"] - cy) < 0.3 * lo for o in out):
                continue
            out.append({"cx": cx, "cy": cy, "short": lo, "long": hi, "box": cv2.boxPoints(rect)})
    return out


def find_text_labels(img, existing):
    """يكتشف سطور النص الداكن داخل المناطق البيضاء (يعمل حتى لو الملصق ملتصق بشريط أبيض أو مقصوص)."""
    gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
    hsv = cv2.cvtColor(img, cv2.COLOR_BGR2HSV)
    side = max(img.shape[:2])
    A = img.shape[0] * img.shape[1]
    k = max(5, int(side * 0.012) | 1)
    bright = ((hsv[..., 2] > 140) & (hsv[..., 1] < 80)).astype(np.uint8) * 255
    bright = cv2.morphologyEx(bright, cv2.MORPH_CLOSE, cv2.getStructuringElement(cv2.MORPH_RECT, (k, k)))
    bright = cv2.erode(bright, np.ones((3, 3), np.uint8))
    thr = cv2.adaptiveThreshold(gray, 255, cv2.ADAPTIVE_THRESH_GAUSSIAN_C, cv2.THRESH_BINARY_INV, (k * 3) | 1, 12)
    text = cv2.bitwise_and(thr, bright)                      # حروف داكنة داخل منطقة بيضاء فقط
    text = cv2.morphologyEx(text, cv2.MORPH_OPEN, np.ones((2, 2), np.uint8))
    kd = max(7, int(side * 0.03))
    blob = cv2.dilate(text, cv2.getStructuringElement(cv2.MORPH_ELLIPSE, (kd, kd)))   # يربط حروف السطر ببعضها
    cs, _ = cv2.findContours(blob, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    out = []
    for c in cs:
        a = cv2.contourArea(c)
        if not (0.0008 * A < a < 0.08 * A):
            continue
        rect = cv2.minAreaRect(c)
        (cx, cy), (w, h), ang = rect
        lo, hi = min(w, h), max(w, h)
        if lo == 0 or hi / lo < 1.8:                          # سطر نص مستطيل الشكل
            continue
        if a / (w * h) < 0.45:
            continue
        tl, ts = hi - kd, lo - kd                              # أبعاد النص الفعلية بدون هامش التمدد
        if tl <= 0 or ts <= 0:
            continue
        box = cv2.boxPoints(((cx, cy), (hi * 1.15, lo * 1.8), ang if w >= h else ang + 90)).astype(np.float32)
        lab = {"cx": float(cx), "cy": float(cy), "short": float(ts * 1.8), "long": float(1.25 * tl), "box": box}
        if any(np.hypot(o["cx"] - lab["cx"], o["cy"] - lab["cy"]) < 0.5 * min(o["short"], lab["short"])
               for o in existing + out):
            continue
        out.append(lab)
    return out


def find_barcode_labels(gray, phi, existing):
    """يكتشف الملصقات من نسيج خطوط الباركود (يعمل حتى لو الملصق ملتصق بصفحة بيضاء)."""
    r, M = _rotate(gray, phi - 90)            # بعد هذا الدوران تصبح الكعوب رأسية
    Mi = cv2.invertAffineTransform(M)
    gx = cv2.Scharr(r, cv2.CV_32F, 1, 0)
    gy = cv2.Scharr(r, cv2.CV_32F, 0, 1)
    k = max(9, int(25 * max(gray.shape) / 1600) | 1)
    coh = cv2.blur(np.maximum(np.abs(gy) - np.abs(gx), 0), (k, k))
    # بعد التدوير تظهر حواف سوداء/بيضاء حول الصورة: نتجاهل الحواف
    valid = cv2.erode(cv2.warpAffine(np.full(gray.shape, 255, np.uint8), M, (r.shape[1], r.shape[0])),
                      np.ones((k * 2, k * 2), np.uint8))
    coh = coh * (valid > 0)
    if coh.max() <= 0:
        return []
    n = cv2.normalize(coh, None, 0, 255, cv2.NORM_MINMAX).astype(np.uint8)
    thr, _ = cv2.threshold(n, 0, 255, cv2.THRESH_BINARY + cv2.THRESH_OTSU)
    mask = (n > max(thr, 40)).astype(np.uint8) * 255
    mask = cv2.morphologyEx(mask, cv2.MORPH_CLOSE, cv2.getStructuringElement(cv2.MORPH_RECT, (k // 2 | 1, k // 2 | 1)))
    num, lab_im, stats, cents = cv2.connectedComponentsWithStats(mask)
    A = gray.shape[0] * gray.shape[1]
    cands = []
    for i in range(1, num):
        x, y, w, h, a = stats[i]
        if not (0.0006 * A < a < 0.02 * A):
            continue
        if not (1.0 <= h / max(w, 1) <= 4.0):
            continue
        cands.append((float(n[lab_im == i].mean()), x, y, w, h))
    cands.sort(reverse=True)
    out = []
    for _e, x, y, w, h in cands[:30]:
        bx, by = x + w / 2, y + h / 2
        w, h = max(w - k, 0.5 * w), max(h - k, 0.5 * h)      # إزالة هامش التمويه
        win_w, win_h = 3.8 * w, 2.3 * h
        cx_r, cy_r = bx - 0.9 * w, by
        pts_r = np.array([[cx_r - win_w / 2, cy_r - win_h / 2], [cx_r + win_w / 2, cy_r - win_h / 2],
                          [cx_r + win_w / 2, cy_r + win_h / 2], [cx_r - win_w / 2, cy_r + win_h / 2]], np.float32)
        box = (Mi @ np.c_[pts_r, np.ones(4)].T).T.astype(np.float32)
        c = box.mean(axis=0)
        lab = {"cx": float(c[0]), "cy": float(c[1]), "short": float(win_w), "long": float(win_h), "box": box}
        if any(np.hypot(o["cx"] - lab["cx"], o["cy"] - lab["cy"]) < 0.5 * min(o["short"], lab["short"]) for o in existing + out):
            continue
        out.append(lab)
    return out


def _warp_label_portrait(img, box):
    s = box.sum(1)
    d = np.diff(box, axis=1)[:, 0]
    tl, br, tr, bl = box[np.argmin(s)], box[np.argmax(s)], box[np.argmin(d)], box[np.argmax(d)]
    wl, hl = np.linalg.norm(tr - tl), np.linalg.norm(bl - tl)
    src = np.float32([tl, tr, br, bl]) if hl >= wl else np.float32([bl, tl, tr, br])
    Wd, Hd = int(min(wl, hl)), int(max(wl, hl))
    dst = np.float32([[0, 0], [Wd, 0], [Wd, Hd], [0, Hd]])
    return cv2.warpPerspective(img, cv2.getPerspectiveTransform(src, dst), (Wd, Hd), flags=cv2.INTER_CUBIC)


def glyph_count(text):
    """عدد الرموز بعد GN: في القراءة العادية (يُحسب حتى لو أخطأ OCR في شكل أحدها: GN:8d = رمزان)."""
    m = re.search(r"G\s*N\s*[:;.,\-_=]?\s*(\S{1,8}(?:[ \t]\d{1,3}(?![A-Za-z0-9]))?)", text, re.I)
    if not m:
        return None
    return len(re.sub(r"\W", "", m.group(1))) or None


def reconcile_readings(plain, refined):
    """يوفّق بين القراءة العادية (مع عدد رموزها) وإعادة قراءة السطر:
    - عادية مكتملة (عدد أرقامها = عدد الرموز): نعتمدها ولا نسمح لإعادة القراءة بتغييرها (55 تبقى 55).
    - عادية ناقصة (8 والرموز اثنان): نأخذ من إعادة القراءة ما يبدأ بها ويطابق عدد الرموز (88)."""
    if not plain:
        return []
    complete = [n for n, g in plain if g and len(n) == g]
    if complete:
        return complete * 2 + [r for r in refined if r in complete]
    out = []
    for n, g in plain:
        fixes = [r for r in refined if g and r.startswith(n) and len(r) == g]
        out += fixes * 3 if fixes else [n]
    return out + list(refined)


def refine_gn_line(g):
    """يحدد سطر GN في صورة الملصق (بعد تقويمها) ويعيد قراءته وحده: سطر واحد + أرقام فقط.
    الإعدادات (تكبير بارتفاع 60 و90 بكسل، بدون تثنية، صندوق السطر كاملًا) اختيرت بالتجربة على صور حقيقية."""
    if OCR.name != "tesseract":        # إعادة القراءة بقائمة أحرف مسموحة ميزة خاصة بـ Tesseract
        return []
    try:
        d = OCR.data(g, 6)
        n = len(d["text"])
        box = None
        for i in range(n):
            if re.search(r"G\s*N", d["text"][i] or "", re.I):
                key = (d["block_num"][i], d["par_num"][i], d["line_num"][i])
                idx = [k for k in range(n) if (d["block_num"][k], d["par_num"][k], d["line_num"][k]) == key
                       and (d["text"][k] or "").strip()]
                box = (min(d["left"][k] for k in idx), min(d["top"][k] for k in idx),
                       max(d["left"][k] + d["width"][k] for k in idx), max(d["top"][k] + d["height"][k] for k in idx))
                break
        if box is None:
            return []
        l, t, r, b = box
        pad = int(0.35 * (b - t)) + 4
        crop = g[max(0, t - pad): b + pad, max(0, l - pad): r + pad]
        if crop.size == 0:
            return []
        out = []
        for target_h in (60, 90):
            sc = float(np.clip(target_h / crop.shape[0], 0.5, 8.0))
            v = cv2.resize(crop, None, fx=sc, fy=sc, interpolation=cv2.INTER_CUBIC)
            v = cv2.copyMakeBorder(v, 20, 20, 20, 20, cv2.BORDER_CONSTANT, value=255)
            txt = OCR.string(v, 7, whitelist="GN:0123456789").strip()
            nums = gn_numbers(txt)
            if not nums:                                   # لو ضاع الحرف G: نأخذ الأرقام بعد النقطتين
                m = re.search(r"[:;.]\s*(\d{1,5})\s*$", txt)
                nums = [m.group(1)] if m and gn_len_ok(m.group(1)) else []
            out += nums
        return out
    except Exception:
        return []


def _gn_line_boxes(g, lo=0.045, hi=0.2):
    """مستطيلات أسطر النص في صورة رمادية نصها أفقي (مع استبعاد الباركود والكتل الكبيرة)."""
    H, W = g.shape
    m = min(H, W)
    bw = cv2.adaptiveThreshold(cv2.GaussianBlur(g, (3, 3), 0), 255, cv2.ADAPTIVE_THRESH_GAUSSIAN_C,
                               cv2.THRESH_BINARY_INV, max(int(m * 0.25) | 1, 15), 12)
    big = hi > 0.2        # نص كبير: حروفه متباعدة ومتعرجة فنحتاج دمجًا أوسع
    k = cv2.getStructuringElement(cv2.MORPH_RECT, (max(9, int(m * (0.2 if big else 0.09))), 9 if big else 3))
    cs, _h = cv2.findContours(cv2.morphologyEx(bw, cv2.MORPH_CLOSE, k), cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    out = []
    for c in cs:
        x, y, w, h = cv2.boundingRect(c)
        if lo * m <= h <= hi * m and w >= 1.5 * h and w <= (0.95 if hi <= 0.2 else 1.0) * W:
            out.append((x, y, w, h))
    return sorted(out, key=lambda b: b[1])


# أفضل تركيبات (ارتفاع السطر بالبكسل، المعالجة) من تجربة على ملصقات صغيرة ضبابية؛ الرقم الذي تتفق عليه أغلبها يُقبل
GN_LINE_VARIANTS = ((48, "gam"), (104, "sharp"), (72, "raw"), (72, "sharp"), (72, "gam"),
                    (72, "bil"), (104, "bold"), (128, "lzsharp"), (128, "gam"), (48, "thin"))


# RapidOCR مدرَّب على صور أسطر طبيعية: التغميق/التفتيح/الغاما تشوّه قراءته، فنستعمل تركيبات أخف
RAPID_LINE_VARIANTS = ((48, "gam"), (72, "gam"), (72, "raw"), (96, "raw"),
                       (64, "sharp"), (104, "sharp"), (64, "clahe"), (96, "clahe"))


def _line_variants():
    return RAPID_LINE_VARIANTS if OCR.name == "rapid" else GN_LINE_VARIANTS


def _line_thresholds():
    """(أصوات الاتفاق القوي، أقل أصوات مقبولة). RapidOCR بلا قراءة كاملة احتياطية: نشترط أغلبية صريحة،
    فالقراءة العابرة بصوتين أو ثلاثة (مثل 285 المهلوَسة) لا تُقبل."""
    return (5, 4) if OCR.name == "rapid" else (6, 2)


def _prep_gn_line(ln, height, mode):
    if mode.startswith("lz"):
        interp = cv2.INTER_LANCZOS4
    else:
        interp = cv2.INTER_CUBIC if height > ln.shape[0] else cv2.INTER_AREA
    x = cv2.resize(ln, None, fx=height / ln.shape[0], fy=height / ln.shape[0], interpolation=interp)
    mode = mode.replace("lz", "")
    if mode == "clahe":
        x = cv2.createCLAHE(2.0, (4, 4)).apply(x)
    elif mode == "sharp":
        x = cv2.addWeighted(x, 1.8, cv2.GaussianBlur(x, (0, 0), 2.0), -0.8, 0)
    elif mode == "bold":
        x = cv2.erode(x, np.ones((2, 2), np.uint8))
    elif mode == "thin":
        x = cv2.dilate(x, np.ones((2, 2), np.uint8))
    elif mode == "gam":
        x = (255.0 * (x / 255.0) ** 1.6).astype(np.uint8)
    elif mode == "bil":
        x = cv2.bilateralFilter(x, 7, 40, 7)
    return cv2.copyMakeBorder(x, 12, 12, 12, 12, cv2.BORDER_REPLICATE)


def _read_gn_lines(crop):
    """يحدد سطر GN داخل الملصق (بأي اتجاه) ويقرؤه بعدة تركيبات (GN_LINE_VARIANTS) ثم يصوّت.
    يرجع (Counter للأرقام وأصواتها، كود الدوران الذي وُجد فيه السطر)."""
    g0 = cv2.resize(cv2.cvtColor(crop, cv2.COLOR_BGR2GRAY), None, fx=3.0, fy=3.0, interpolation=cv2.INTER_CUBIC)
    wl = "GN:0123456789"
    cand = []
    # ملصقات صغيرة: نص GN = 4.5%-20% من أصغر بُعد. ملصقات فيها الرقم وحده بخط كبير (مثل GN:1724):
    # النص يملأ عرض الملصق تقريبًا، فنعيد البحث بمدى ارتفاع أكبر
    for lo, hi in ((0.045, 0.2), (0.2, 0.7)):
        for code in ROT_CODES:
            g = g0 if code is None else cv2.rotate(g0, code)
            for (x, y, w, h) in _gn_line_boxes(g, lo, hi):
                pad = int(h * 0.35)
                ln = g[max(0, y - pad): y + h + pad, max(0, x - pad): x + w + pad]
                t = OCR.string(_prep_gn_line(ln, 64, "raw"), 7, whitelist=wl).strip()
                if re.search(r"G\s*N|N\s*:", t) and re.search(r"\d{2,}", t):
                    cand.append((code, ln, w, h))
        if cand:
            break
    votes, code_used, tops = Counter(), None, set()
    for code, ln, lw, lh in cand:
        one = Counter()
        for height, mode in _line_variants():
            t = OCR.string(_prep_gn_line(ln, height, mode), 7, whitelist=wl).strip()
            nums = gn_numbers(t)
            if nums:
                one[nums[0]] += 1
                code_used = code
        one = one
        votes.update(one)
        if one and one.most_common(1)[0][1] >= max(3, _line_thresholds()[1]):
            tops.add(one.most_common(1)[0][0])
    # أكثر من رقم GN مختلف في نفس المرشّح = مرشّح يضم عدة ملصقات: مركزه لا يمثل أي ملصق منها،
    # فنتجاهله (مسح أسطر GN على الصورة كلها يلتقط كل ملصق بموضعه الصحيح)
    return votes, code_used, len(tops) >= 2


_PREF_ORDER = {0: (0, 3, 1, 2), 3: (3, 0, 1, 2), 1: (1, 2, 0, 3), 2: (2, 1, 0, 3)}


def _agree(pairs_a, pairs_b, known):
    """قراءتان مستقلتان (الصورة العادية وصورة CLAHE) اتفقتا على رقم مكتمل وموجود في الإكسل.
    قراءة واحدة لا تكفي: قد تخطئ في رقم يوجد مثله في الإكسل (1691 -> 1693)."""
    if not known:
        return False
    nb = {n for n, _g in pairs_b}
    return any(g and len(n) == g and norm_gn(n) in known and n in nb for n, g in pairs_a)


def _read_gn_in_crop(crop, known=None, state=None):
    """يقرأ GN من صورة ملصق. يرجع قائمة بالأرقام المقروءة.
    تسريع: (1) نبدأ بالاتجاه الذي نجح في الملصق السابق، (2) نوقف القراءة عند أول قراءة مكتملة موجودة
    في الإكسل، (3) نحسب نسخة CLAHE وإعادة قراءة السطر فقط عند الحاجة."""
    if state is None:
        state = {}
    line_votes = Counter()
    if LINE_READ and OCR.ready:
        line_votes, lcode, multi = _read_gn_lines(crop)
        if multi:
            return []
        if lcode is not None and state.get("pref") is None:
            state["pref"] = ROT_CODES.index(lcode)
        if line_votes:
            n, v = line_votes.most_common(1)[0]
            strong, minimum = _line_thresholds()
            if v >= strong or (v >= max(3, minimum) and known and norm_gn(n) in known):
                return [n] * 2                          # اتفاق قوي بين القراءات: لا حاجة للقراءة الكاملة البطيئة
        if OCR.name == "rapid":                         # RapidOCR: القراءة الكاملة للملصق بطيئة جدًا؛ نكتفي بقراءة الأسطر
            minimum = _line_thresholds()[1]
            if line_votes:
                _tlog(f"label-line: {dict(line_votes.most_common(3))} حجم الملصق={crop.shape[:2]}")
            return [n for n, v in line_votes.most_common(2) if v >= minimum for _ in range(min(v // 2, 3))]
    rapid = OCR.name == "rapid"
    if rapid:       # RapidOCR يعمل على الصورة بحجمها (التكبير x4 يبطّئه جدًا بلا فائدة)
        f = float(np.clip(1000.0 / max(crop.shape[:2]), 0.6, 2.0))
    else:
        f = float(np.clip(4000.0 / max(crop.shape[:2]), 2.0, 4.0))
    g0 = cv2.cvtColor(cv2.resize(crop, None, fx=f, fy=f, interpolation=cv2.INTER_CUBIC if f > 1 else cv2.INTER_AREA),
                      cv2.COLOR_BGR2GRAY)
    g1 = None
    plain, refined = [], []
    if LABEL_PROBE and not rapid and state.get("pref") is not None and not state.get("no_probe"):
        fp = float(np.clip(700.0 / max(crop.shape[:2]), 0.8, 2.0))
        gp = cv2.cvtColor(cv2.resize(crop, None, fx=fp, fy=fp, interpolation=cv2.INTER_AREA if fp < 1 else cv2.INTER_CUBIC),
                          cv2.COLOR_BGR2GRAY)
        hit = False
        for idx in _PREF_ORDER[state["pref"]][:2]:
            gq = gp if ROT_CODES[idx] is None else cv2.rotate(gp, ROT_CODES[idx])
            if re.search(r"\d{2,}", OCR.string(gq, 6)):
                hit = True
                break
        if not hit:
            state["skipped"] = state.get("skipped", 0) + 1
            return []
    # Tesseract: القراءتان (عادية + CLAHE) في كل اتجاه. RapidOCR: قراءة واحدة لكل اتجاه، وCLAHE فقط لو فشلت كل الاتجاهات
    passes = ((0,), (1,)) if rapid else ((0, 1),)
    pref = state.get("pref")
    # بعد معرفة اتجاه الملصقات في الصورة: القراءتان في الاتجاه المعروف وعكسه فقط، وقراءة واحدة في المحورين الآخرين
    full = set(_PREF_ORDER[pref][:2]) if pref is not None else {0, 1, 2, 3}
    for variants in passes:
        for idx in _PREF_ORDER.get(pref, (0, 1, 2, 3)):
            code = ROT_CODES[idx]
            reads, first_gg = [], None
            for variant in (variants if (rapid or idx in full) else variants[:1]):
                if variant == 1 and g1 is None:
                    g1 = cv2.createCLAHE(2.0, (4, 4)).apply(g0)
                g = g0 if variant == 0 else g1
                gg = g if code is None else cv2.rotate(g, code)
                t = OCR.string(gg, 6)
                nums = gn_numbers(t)
                if not nums:
                    continue
                gl = glyph_count(t)
                pairs = [(n, gl) for n in nums]
                plain += pairs
                reads.append(pairs)
                if first_gg is None:
                    first_gg = gg
            if plain:
                agreed = GN_EARLY_EXIT and len(reads) == 2 and _agree(reads[0], reads[1], known)
                if not agreed:                         # إعادة قراءة سطر GN وحده تُتخطى فقط عند اتفاق قراءتين
                    refined = refine_gn_line(first_gg)
                state["pref"] = idx
                break
        if plain:
            break
    res = reconcile_readings(plain, refined)
    if len(set(res)) >= 2:
        return []             # رقمان مختلفان في مرشّح واحد = ملصقان ملتصقان: يلتقطهما مسح الأسطر بموضع كل منهما
    for n, v in line_votes.items():                     # قراءات السطر المتفرقة تُضاف كأصوات (والحسم للإكسل/الأغلبية)
        if v >= 2:
            res += [n] * min(v // 2, 3)
    return res


def _ocr_labels(img, labels, progress=None, known=None, n_white=0):
    dets = []
    if not labels:
        return dets
    crops = [_warp_label_portrait(img, lab["box"]) for lab in labels]
    # مرشّحات أكبر بكثير من الملصق المعتاد في هذه الصورة (رفوف/كتل بيضاء/ملصقات ملتصقة): قراءتها بطيئة جدًا
    # وغالبًا تخلط عدة ملصقات؛ مسح أسطر GN على الصورة كلها يلتقط ما فيها بموضعه الصحيح
    # المرجع للحجم المعتاد: الملصقات البيضاء المستطيلة الواضحة (أول n_white مرشّحًا)، ولا يُستبعد منها شيء
    sizes = sorted(max(c.shape[:2]) for c in crops[:n_white])
    med = sizes[len(sizes) // 2] if len(sizes) >= 3 else None
    big = [med is not None and i >= n_white and max(c.shape[:2]) > 1.9 * med for i, c in enumerate(crops)]
    state, counter = {}, [0]

    def work(i):
        if big[i]:
            counter[0] += 1
            return []
        r = _read_gn_in_crop(crops[i], known, state)
        counter[0] += 1
        if progress:
            progress(f"قراءة الملصقات {counter[0]}/{len(labels)} ({OCR.title})")
        return r

    def run_all(start):
        out = []
        if len(labels) > start:
            if OCR.parallel and OCR_WORKERS > 1:
                with ThreadPoolExecutor(max_workers=OCR_WORKERS) as ex:
                    out += list(ex.map(work, range(start, len(labels))))
            else:
                out += [work(i) for i in range(start, len(labels))]
        return out

    # نقرأ الملصقات حتى ينجح أحدها فنتعلّم الاتجاه، ثم الباقي بالتوازي (مع الفحص السريع للمرشّحات)
    reads = []
    for i in range(len(labels)):
        reads.append(work(i))
        if reads[-1] or i >= 2:
            break
    reads += run_all(len(reads))
    if not any(reads) and state.get("skipped"):          # أمان: لو لم نقرأ شيئًا والفحص استبعد مرشّحات: أعد بدونه
        state["no_probe"] = True
        counter[0] = 0
        reads = [work(i) for i in range(len(labels))] if not OCR.parallel else run_all(0)
    for lab, nums in zip(labels, reads):
        for n in nums:
            dets.append({"num": n, "strong": True, "cx": lab["cx"], "cy": lab["cy"],
                         "tw": lab["long"] / 2.8, "conf": 85.0})
    return dets


def _read_gn_line_votes(ln, lw, lh):
    """يقرأ سطرًا واحدًا بعدة تركيبات (GN_LINE_VARIANTS) ويرجع Counter بالأرقام المقروءة بعد إسقاط المقطوعة."""
    votes = Counter()
    for height, mode in _line_variants():
        t = OCR.string(_prep_gn_line(ln, height, mode), 7, whitelist="GN:0123456789").strip()
        nums = gn_numbers(t)
        if nums:
            votes[nums[0]] += 1
    return votes


def _scan_gn_lines(g, scale, base_angles, labels, covered, progress=None):
    """مسح الصورة كلها بحثًا عن أسطر GN مباشرة (بدون الاعتماد على اكتشاف الملصق كمستطيل):
    يدوّر الصورة بعدة زوايا ويلتقط أسطر النص الداكن داخل المناطق البيضاء ثم يقرؤها بالتصويت.
    ينفع للملصقات الصغيرة والملتصقة ببعضها (كتلة بيضاء واحدة)."""
    side = max(g.shape[:2])
    bright = (g > 0.62 * float(np.percentile(g[::4, ::4], 99))).astype(np.uint8)
    if TILE_SKIP_READ and covered:
        for lab in covered:
            poly = (np.asarray(lab["box"], dtype=np.float32) * scale).astype(np.int32)
            cv2.fillPoly(bright, [poly], 0)
            cv2.polylines(bright, [poly], True, 0, thickness=9)
    hmin, hmax = max(8, int(side * 0.0035)), max(24, int(side * 0.02))
    jobs = []
    for a in base_angles:
        r, M = _rotate(g, a)
        Mi = cv2.invertAffineTransform(M)
        H, W = r.shape[:2]
        rb = cv2.warpAffine(bright, M, (W, H), flags=cv2.INTER_NEAREST, borderValue=0)
        rb_d = cv2.dilate(rb, np.ones((5, 5), np.uint8))
        thr = cv2.adaptiveThreshold(cv2.GaussianBlur(r, (3, 3), 0), 255, cv2.ADAPTIVE_THRESH_GAUSSIAN_C,
                                    cv2.THRESH_BINARY_INV, (hmax * 2) | 1, 12)
        text = cv2.bitwise_and(thr, cv2.bitwise_and(rb_d, cv2.erode(rb_d, np.ones((3, 3), np.uint8))))
        # مستويان: نص صغير (الملصقات الصغيرة) ونص كبير (ملصق فيه الرقم وحده بخط كبير مثل GN:1724)
        for (lo_h, hi_h, kx, ky) in ((hmin, hmax, max(7, int(hmin * 1.3)), 3),
                                     (hmax, int(side * 0.05), max(25, int(hmax * 0.8)), 9)):
            blob = cv2.morphologyEx(text, cv2.MORPH_CLOSE, cv2.getStructuringElement(cv2.MORPH_RECT, (kx, ky)))
            cs, _h = cv2.findContours(blob, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
            for c in cs:
                x, y, w, h = cv2.boundingRect(c)
                if not (lo_h < h <= hi_h and 2.5 * h <= w <= 14 * h):
                    continue
                pad = int(h * 0.35)
                x0, y0 = max(0, x - pad), max(0, y - pad)
                if rb[y0:y + h + pad, x0:x + w + pad].mean() < 0.6:     # السطر لازم يقع داخل منطقة بيضاء
                    continue
                jobs.append((r[y0:y + h + pad, x0:x + w + pad], Mi, x + w / 2.0, y + h / 2.0, w, h))
    _tlog(f"gn-lines: {len(jobs)} سطرًا مرشّحًا ({len(base_angles)} زاوية)")
    counter = [0]

    def work(job):
        ln, Mi, lx, ly, lw, lh = job
        counter[0] += 1
        if progress and counter[0] % 5 == 0:
            progress(f"البحث عن أسطر GN {counter[0]}/{len(jobs)} ({OCR.title})")
        t = OCR.string(_prep_gn_line(ln, 64, "raw"), 7, whitelist="GN:0123456789").strip()
        if not (re.search(r"G\s*N|N\s*:", t) and re.search(r"\d{2,}", t)):
            return []
        votes = _read_gn_line_votes(ln, lw, lh)
        if not votes:
            return []
        p = Mi @ np.array([lx, ly, 1.0])
        cx, cy = p[0] / scale, p[1] / scale
        out = []
        for n, v in votes.most_common(3):
            if v >= _line_thresholds()[1] and gn_len_ok(n):
                if OCR.name == "rapid":
                    _tlog(f"gn-line: {n} أصوات={v} عند ({int(cx)},{int(cy)})")
                for _ in range(min(v // 2, 3)):
                    # نصف طول السطر (وليس كله): حتى لا يندمج ملصقان متجاوران في مجموعة واحدة
                    out.append({"num": n, "strong": True, "cx": cx, "cy": cy,
                                "tw": max(0.5 * lw, 2.0 * lh) / scale, "conf": 75.0})
        return out

    dets = []
    if OCR.parallel and OCR_WORKERS > 1 and len(jobs) > 1:
        with ThreadPoolExecutor(max_workers=OCR_WORKERS) as ex:
            for res in ex.map(work, jobs):
                dets += res
    else:
        for job in jobs:
            dets += work(job)
    return dets


def _ocr_tiles(g, angles, scale, labels, progress=None, tile=None, step=None, covered=None, all_angles=False):
    """قراءة الصورة كاملة على مربعات (لالتقاط الملصقات التي لم تُكتشف كمستطيلات بيضاء).
    covered: ملصقات قُرئ رقمها فعلًا فلا حاجة لمسحها ثانية."""
    if tile is None:
        tile, step = (900, 600) if OCR.name == "tesseract" else (1600, 1500)
    if OCR.name != "tesseract" and not all_angles:
        angles = list(angles)[:1]                       # RapidOCR يكتشف النص المائل بنفسه: زاوية واحدة تكفي
    bright = None
    if TILE_SKIP_DARK:        # خريطة المناطق الفاتحة (الملصقات البيضاء) تُدوَّر مع الصورة بحواف سوداء
        bright = (g > 0.7 * float(np.percentile(g[::4, ::4], 99))).astype(np.uint8)
        if TILE_SKIP_READ and covered:
            for lab in covered:
                poly = (np.asarray(lab["box"], dtype=np.float32) * scale).astype(np.int32)
                cv2.fillPoly(bright, [poly], 0)
                cv2.polylines(bright, [poly], True, 0, thickness=21)
    tasks = []
    for n, a in enumerate(angles):
        r, M = _rotate(g, a)
        Mi = cv2.invertAffineTransform(M)
        H, W = r.shape[:2]
        rb = cv2.warpAffine(bright, M, (W, H), flags=cv2.INTER_NEAREST, borderValue=0) if bright is not None else None
        for y in range(0, H, step):
            for x in range(0, W, step):
                t = r[y:y + tile, x:x + tile]
                if t.size == 0 or t.std() < 8:
                    continue
                if rb is not None and float(rb[y:y + tile, x:x + tile].mean()) < TILE_MIN_BRIGHT:
                    continue                            # لا مناطق فاتحة = لا ملصق أبيض هنا
                tasks.append((n, a, Mi, x, y, t))
    counter = [0]

    def work(task):
        n, a, Mi, x, y, t = task
        counter[0] += 1
        if progress:
            progress(f"مسح الصورة بزاوية {a:.0f}° — مربع {counter[0]}/{len(tasks)} ({OCR.title})")
        d = OCR.data(t, 11)
        out = []
        toks = []
        words_in_line = Counter(d["block_num"])
        for i, s in enumerate(d["text"]):
            s = s.strip()
            if s and not (OCR.name == "rapid" and words_in_line[d["block_num"][i]] > 3):     # سطر GN: "GN:55" أو "GN: 55" فقط
                toks.append((s, d["left"][i] + x, d["top"][i] + y, d["width"][i], d["height"][i]))
        for (s, tx, ty, tw_, th_) in toks:
            num, strong = None, True
            nums = gn_numbers(s)
            if nums:
                num = nums[0]
            elif GN_ONLY_RE.match(s):
                for (s2, x2, y2, w2, h2) in toks:
                    if NUM_RE.match(s2) and re.search(r"\d", s2) and gn_len_ok(_digits(s2)) and \
                            abs((y2 + h2 / 2) - (ty + th_ / 2)) < 0.7 * th_ and 0 <= x2 - (tx + tw_) < 2.5 * th_:
                        num = _digits(s2)
                        tw_ = (x2 + w2) - tx
                        break
            elif re.fullmatch(r"\d{4,5}", s):         # رقم بدون GN: نقبله فقط لو كان 4-5 خانات وموجودًا في الإكسل
                num, strong = s, False
            if not num or not gn_len_ok(num):
                continue
            p = Mi @ np.array([tx + tw_ / 2, ty + th_ / 2, 1.0])
            cx, cy, ttw = p[0] / scale, p[1] / scale, max(tw_, th_) / scale
            # لو الكلمة داخل ملصق مكتشف: ننسبها لمركز الملصق
            for lab in labels:
                if cv2.pointPolygonTest(lab["box"].astype(np.float32), (float(cx), float(cy)), False) >= 0:
                    cx, cy, ttw = lab["cx"], lab["cy"], lab["long"] / 2.8
                    break
            if OCR.name == "rapid":
                _tlog(f"rapid GN: {num} عند ({int(cx)},{int(cy)}) زاوية {a:.0f}° من النص '{s}'")
            out.append({"num": num, "strong": strong, "cx": cx, "cy": cy, "tw": ttw, "conf": 60.0})
        return out

    dets = []
    _tlog(f"tiles: {len(tasks)} مربعًا ({OCR.title})")
    if OCR.parallel and OCR_WORKERS > 1 and len(tasks) > 1:
        with ThreadPoolExecutor(max_workers=OCR_WORKERS) as ex:
            for res in ex.map(work, tasks):
                dets += res
    else:
        for task in tasks:
            dets += work(task)
    return dets


def _cluster_and_resolve(dets, known):
    dets = sorted(dets, key=lambda d: -d["tw"])
    clusters = []
    for d in dets:
        for c in clusters:
            if np.hypot(d["cx"] - c["cx"], d["cy"] - c["cy"]) < 0.9 * min(c["tw"], d["tw"]):   # الأصغر: حتى لا يُدمج ملصقان متجاوران
                c["items"].append(d)
                break
        else:
            clusters.append({"cx": d["cx"], "cy": d["cy"], "tw": d["tw"], "items": [d]})
    books = []
    for c in clusters:
        votes, info = Counter(), {}
        # الأرقام القصيرة (خانة أو خانتان) أكثر عرضة للقراءة الخاطئة وقد تطابق رقمًا في الإكسل صدفة (88، 1):
        # لا تُقبل إلا بقراءتين على الأقل من قراءة الملصق نفسه (وليس من مسح المربعات)
        solid = Counter(norm_gn(it["num"]) for it in c["items"] if it["conf"] >= 70)
        for it in c["items"]:
            key = norm_gn(it["num"])
            if len(key) <= 2 and solid[key] < 2:
                continue
            corrected = False
            if key in known:
                pri = 3
            elif it["strong"]:
                # التصحيح التقريبي للأرقام الطويلة فقط (الأرقام القصيرة المتسلسلة قد تُصحَّح لكتاب مجاور خطأ)
                fk = fuzzy_match(key, known) if known and len(key) >= FUZZY_MIN_DIGITS else None
                if fk:
                    key, pri, corrected = fk, 2, True
                else:
                    pri = 1
            else:
                continue            # رقم بدون GN وغير موجود في الإكسل: نتجاهله
            if not gn_len_ok(key):
                continue
            if pri == 1 and known and any(k != key and k.startswith(key) for k in known):
                continue            # قراءة مقطوعة (بداية رقم موجود في الإكسل) غالبًا ملصق عند حافة الصورة
            votes[key] += pri + it["conf"] / 100.0
            info.setdefault(key, []).append((it, corrected))
        if not votes:
            continue
        # رقم قصير هو بداية رقم أطول مقروء مرتين على الأقل (285 من 28594): هو قراءة مقطوعة، حتى لو كان موجودًا في الإكسل
        for short in sorted(list(votes), key=len):
            if len(short) < 3:
                continue
            longer = [lg for lg in votes if lg != short and lg.startswith(short) and 0 < len(lg) - len(short) <= 3
                      and len(info.get(lg, [])) >= 2]
            if longer:
                best = max(longer, key=lambda lg: votes[lg])
                votes[best] += votes.pop(short)
                info[best] = info[best] + info.pop(short)
        if len(votes) > 1:                                 # القراءة القصيرة التي هي بداية قراءة أطول تدعم الأطول
            boosted = Counter(votes)
            for short in votes:
                for longer in votes:
                    if longer != short and longer.startswith(short):
                        boosted[longer] += votes[short] * (0.9 if longer in known else 0.3)
            votes = boosted
        key = votes.most_common(1)[0][0]
        its = info[key]
        books.append({
            "gn": key, "key": key, "src": "label",
            "cx": float(np.mean([i[0]["cx"] for i in its])),
            "cy": float(np.mean([i[0]["cy"] for i in its])),
            "tw": c["tw"], "corrected": any(i[1] for i in its),
            "known": key in known,
        })
    # دمج التكرارات (نفس الرقم وقريب مكانيًا)
    merged = []
    for b in sorted(books, key=lambda b: -b["tw"]):
        if any(m["key"] == b["key"] and np.hypot(m["cx"] - b["cx"], m["cy"] - b["cy"]) < 3.0 * m["tw"] for m in merged):
            continue
        merged.append(b)
    return merged


def _detect_rapid(gray, phi, labels, known, progress, n_expect=0):
    """مسار RapidOCR السريع: بدل قراءة كل ملصق على حدة (عدة استدعاءات لكل ملصق) نقرأ الصورة كلها
    على مربعات كبيرة بزاويتين متعاكستين (الملصقات قد تكون بالاتجاهين)، ونكتفي بالزوج الأول إن وجد كتبًا."""
    shorts = [lab["short"] for lab in labels if lab.get("short")]
    med = float(np.median(shorts)) if shorts else 150.0
    # نص GN ≈ 7.5% من عرض الملصق؛ نكبّر ليصير ارتفاعه ≈ 22 بكسل (أدنى حد لقراءة جيدة)
    s = float(np.clip(22.0 / max(1.0, 0.075 * med), 1.0, 3.0))
    s = max(1.0, min(s, 4200.0 / max(gray.shape)))
    g = cv2.resize(gray, None, fx=s, fy=s, interpolation=cv2.INTER_CUBIC if s > 1.01 else cv2.INTER_AREA)
    dets, books = [], []
    for pair in ((0, 180), (90, 270)):
        t0 = time.time()
        dets += _ocr_tiles(g, [phi + a for a in pair], s, labels, progress, tile=1800, step=1600, all_angles=True)
        books = _cluster_and_resolve(dets, known)
        _tlog(f"rapid scan {pair}: {len(books)} كتاب في {time.time() - t0:.1f}ث (تكبير x{s:.2f})")
        if len(books) >= max(1, int(0.7 * n_expect)):      # وجدنا معظم الملصقات المتوقعة: لا حاجة للزاوية الأخرى
            break
    return books, dets


def detect_labels_ocr(img, known, progress=None):
    """يرجع (قائمة الكتب المكتشفة، زاوية الكعوب)."""
    OCR.require()
    gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
    phi = estimate_spine_angle(gray)
    labels = find_white_labels(img)
    n_white = len(labels)                       # ملصقات بيضاء مستطيلة واضحة = تقدير لعدد الملصقات الفعلية
    labels += find_text_labels(img, labels)
    labels += find_barcode_labels(gray, phi, labels)
    fast_dets = []
    rapid_lines = OCR.name == "rapid" and LINE_READ        # RapidOCR: قراءة الأسطر وحدها (بدون كشف) = أسرع بكثير
    if OCR.name == "rapid" and RAPID_FAST and not rapid_lines:
        books, fast_dets = _detect_rapid(gray, phi, labels, known, progress, n_white)
        if books:
            return books, phi
        # لم يجد المسح السريع أي كتاب: نكمل بالمسار الأبطأ (قراءة كل ملصق) كاحتياط
    t0 = time.time()
    dets = _ocr_labels(img, labels, progress, known, n_white)
    t1 = time.time()
    read_pts = {(round(d["cx"], 1), round(d["cy"], 1)) for d in dets}
    covered = [lab for lab in labels if (round(lab["cx"], 1), round(lab["cy"], 1)) in read_pts]
    _tlog(f"labels: {len(labels)} ملصقًا، مقروء منها {len(covered)} في {t1 - t0:.1f}ث ({OCR.title})")
    if DEEP_SCAN:
        scale = float(np.clip(OCR_TARGET_SIDE / max(gray.shape), 1.0, OCR_MAX_SCALE))
        g = cv2.resize(gray, None, fx=scale, fy=scale, interpolation=cv2.INTER_CUBIC)
        base = [phi + o for o in ANGLE_OFFSETS]
        fast_lines = LINE_READ and OCR.ready
        if not rapid_lines:
            dets += _ocr_tiles(g, base[:1] if fast_lines else base, scale, labels, progress, covered=covered)
        if fast_lines:
            offs = (-3, 0, 3)          # انحراف طفيف للزوايا: النص المائل قليلًا يُقرأ بشكل أفضل
            line_angles = [phi + q + o for q in (0, 90, 180, 270) for o in offs]
            dets += _scan_gn_lines(g, scale, line_angles, labels, covered, progress)
        _tlog(f"deep scan: {time.time() - t1:.1f}ث")
    dets += fast_dets
    books = _cluster_and_resolve(dets, known)
    if not books and rapid_lines and RAPID_FALLBACK_TILES and DEEP_SCAN:
        dets += _ocr_tiles(g, base[:1], scale, labels, progress, covered=covered, all_angles=True)
        books = _cluster_and_resolve(dets, known)
    if not books and DEEP_SCAN and not rapid_lines:   # ربما الملصقات مقلوبة 180°
        dets = _ocr_tiles(g, [a + 180 for a in base], scale, labels, progress)
        books = _cluster_and_resolve(dets, known)
    return books, phi


# ======================================================================
#            هندسة الكتاب (مستطيل الكعب) والتعرف بالشكل
# ======================================================================
def spine_vectors(phi):
    v = np.array([np.cos(np.radians(phi)), np.sin(np.radians(phi))])
    u = -v if v[1] > 0 else v          # u: اتجاه الكعب لأعلى
    p = np.array([-u[1], u[0]])        # p: يمين الكعب
    return u, p


def compute_geometry(books, phi, img_shape):
    """يحسب لكل كتاب مضلع الكعب (quad) حسب سمك الكتب المجاورة."""
    if not books:
        return
    u, p = spine_vectors(phi)
    for b in books:
        b["label_len"] = 2.8 * b["tw"]
        b["proj_p"] = float(np.dot([b["cx"], b["cy"]], p))
        b["proj_u"] = float(np.dot([b["cx"], b["cy"]], u))
    order = sorted(books, key=lambda b: b["proj_p"])
    maxw = 0.3 * max(img_shape[:2])
    for i, b in enumerate(order):
        gaps = []
        if i > 0:
            gaps.append(b["proj_p"] - order[i - 1]["proj_p"])
        if i < len(order) - 1:
            gaps.append(order[i + 1]["proj_p"] - b["proj_p"])
        gaps = [g for g in gaps if g > 25]
        W = float(np.mean(gaps)) if gaps else 2.0 * b["tw"]
        # لو الفرق كبير جدًا فالأرجح أنه رف آخر أو كتاب ناقص
        W = float(np.clip(W, 0.8 * b["tw"], min(maxw, 3.0 * b["tw"])))
        b["W"] = W
        c = np.array([b["cx"], b["cy"]])
        bottom = c - u * 0.45 * b["label_len"]
        L = 3.0 * W
        top = bottom + u * L
        quad = np.array([bottom - p * W / 2, bottom + p * W / 2, top + p * W / 2, top - p * W / 2], np.float32)
        b["quad"] = quad
        b["rect"] = cv2.boundingRect(quad.astype(np.int32))
        b["u"], b["p"] = u, p


def warp_spine(img, quad):
    dst = np.float32([[0, CROP_H], [CROP_W, CROP_H], [CROP_W, 0], [0, 0]])
    M = cv2.getPerspectiveTransform(np.float32(quad), dst)
    return cv2.warpPerspective(img, M, (CROP_W, CROP_H), flags=cv2.INTER_CUBIC, borderMode=cv2.BORDER_REPLICATE)


_SIFT = None


def _sift():
    global _SIFT
    if _SIFT is None:
        _SIFT = cv2.SIFT_create(nfeatures=600)
    return _SIFT


def describe_crop(crop):
    g = cv2.cvtColor(crop, cv2.COLOR_BGR2GRAY)
    g = cv2.createCLAHE(2.0, (4, 4)).apply(g)
    kp, des = _sift().detectAndCompute(g, None)
    hsv = cv2.cvtColor(crop, cv2.COLOR_BGR2HSV)
    # نركز على الجزء العلوي من الكعب (بعيدًا عن الملصق الأبيض في الأسفل)
    hsv = hsv[: int(CROP_H * 0.78)]
    hist = cv2.calcHist([hsv], [0, 1], None, [18, 8], [0, 180, 0, 256])
    cv2.normalize(hist, hist, 1, 0, cv2.NORM_L1)
    return {"kp": kp, "des": des, "hist": hist}


def appearance_score(a, b):
    """درجة تشابه بين كعبين (0..1) = لون + نقاط مميزة."""
    h = max(0.0, cv2.compareHist(a["hist"], b["hist"], cv2.HISTCMP_CORREL))
    good = 0
    if a["des"] is not None and b["des"] is not None and len(a["des"]) > 2 and len(b["des"]) > 2:
        bf = cv2.BFMatcher(cv2.NORM_L2)
        for pair in bf.knnMatch(a["des"], b["des"], k=2):
            if len(pair) == 2 and pair[0].distance < 0.75 * pair[1].distance:
                good += 1
    return 0.5 * h + 0.5 * min(1.0, good / 12.0)


class RefIndex:
    """فهرس شكل الكتب: key -> قائمة (وصف الكعب، مسار الصورة)."""

    def __init__(self):
        self.items = {}
        self.reload()

    def reload(self):
        self.items = {}
        for f in os.listdir(INDEX_DIR):
            if f.lower().endswith(".png") and "__" in f:
                key = f.split("__")[0]
                try:
                    crop = cv2.imdecode(np.fromfile(os.path.join(INDEX_DIR, f), np.uint8), cv2.IMREAD_COLOR)
                    self.items.setdefault(key, []).append((describe_crop(crop), os.path.join(INDEX_DIR, f)))
                except Exception:
                    pass

    def add(self, key, crop, tag):
        path = os.path.join(INDEX_DIR, f"{key}__{tag}.png")
        save_image(path, crop)
        self.items.setdefault(key, []).append((describe_crop(crop), path))

    def score_for(self, key, desc):
        if key not in self.items:
            return None
        return max(appearance_score(desc, d) for d, _ in self.items[key])

    def best_match(self, desc):
        """أفضل رقم عام مطابق شكليًا: (key, score, margin)."""
        scores = sorted(((max(appearance_score(desc, d) for d, _ in v), k) for k, v in self.items.items()),
                        reverse=True)
        if not scores:
            return None, 0.0, 0.0
        margin = scores[0][0] - (scores[1][0] if len(scores) > 1 else 0.0)
        return scores[0][1], scores[0][0], margin

    def count(self):
        return len(self.items)


def locate_by_appearance(img, ref_crops):
    """يبحث عن شكل كعب مرجعي داخل صورة كاملة (SIFT + Homography). يرجع quad أو None."""
    s = 1600.0 / max(img.shape[:2])
    s = min(s, 1.0) if max(img.shape[:2]) > 1600 else 1.0
    gray = cv2.cvtColor(cv2.resize(img, None, fx=s, fy=s) if s != 1 else img, cv2.COLOR_BGR2GRAY)
    big = cv2.SIFT_create(nfeatures=4000)
    kp2, des2 = big.detectAndCompute(gray, None)
    if des2 is None:
        return None
    best = None
    for path in ref_crops:
        crop = cv2.imdecode(np.fromfile(path, np.uint8), cv2.IMREAD_COLOR)
        g = cv2.createCLAHE(2.0, (4, 4)).apply(cv2.cvtColor(crop, cv2.COLOR_BGR2GRAY))
        kp1, des1 = big.detectAndCompute(g, None)
        if des1 is None or len(kp1) < 6:
            continue
        good = [m for m, n in (p for p in cv2.BFMatcher().knnMatch(des1, des2, k=2) if len(p) == 2)
                if m.distance < 0.75 * n.distance]
        if len(good) < 8:
            continue
        src = np.float32([kp1[m.queryIdx].pt for m in good]).reshape(-1, 1, 2)
        dst = np.float32([kp2[m.trainIdx].pt for m in good]).reshape(-1, 1, 2)
        H, mask = cv2.findHomography(src, dst, cv2.RANSAC, 5.0)
        if H is None or mask.sum() < 8:
            continue
        box = np.float32([[0, CROP_H], [CROP_W, CROP_H], [CROP_W, 0], [0, 0]]).reshape(-1, 1, 2)
        quad = cv2.perspectiveTransform(box, H).reshape(-1, 2) / s
        if best is None or mask.sum() > best[0]:
            best = (int(mask.sum()), quad)
    return best[1] if best else None


# ======================================================================
#   كتب لم تُقرأ ملصقاتها: نكتشف الملصقات البيضاء ونتعرف عليها بالشكل
# ======================================================================
def add_books_by_shape(img, books, phi, refs, known):
    """يضيف كتبًا لم تُقرأ ملصقاتها إذا تعرّفنا عليها بالشكل."""
    if refs.count() == 0:
        return
    u, p = spine_vectors(phi)
    for lab in find_white_labels(img):
        if any(np.hypot(b["cx"] - lab["cx"], b["cy"] - lab["cy"]) < 0.8 * lab["short"] for b in books):
            continue
        W = 1.15 * lab["short"]
        c = np.array([lab["cx"], lab["cy"]])
        bottom = c - u * 0.5 * lab["long"]
        top = bottom + u * 3.0 * W
        quad = np.array([bottom - p * W / 2, bottom + p * W / 2, top + p * W / 2, top - p * W / 2], np.float32)
        key, score, margin = refs.best_match(describe_crop(warp_spine(img, quad)))
        if key in {b["key"] for b in books}:
            continue
        if key and score >= SHAPE_ACCEPT and margin >= SHAPE_MARGIN:
            books.append({"gn": key, "key": key, "src": "shape", "cx": float(lab["cx"]), "cy": float(lab["cy"]),
                          "tw": lab["long"] / 2.8, "corrected": False, "quad": quad, "W": W,
                          "label_len": lab["long"], "u": u, "p": p,
                          "rect": cv2.boundingRect(quad.astype(np.int32)), "shape_score": score})


# ======================================================================
#                 تقييم الأماكن (الأغلبية داخل نفس الرف)
# ======================================================================
REF_CABINET = ""      # رقم الدولاب الحالي (من الواجهة). لو كُتب: هو المرجع لصحة مكان كل كتاب بدل أغلبية الرف


def _cab_norm(v):
    t = re.sub(r"\s+", "", str(v or "").translate(ARABIC_DIGITS)).lower()
    return re.sub(r"\.0+$", "", t)


def evaluate_books(books, gn_map, phi):
    if not books:
        return
    u, _p = spine_vectors(phi)
    lens = [b.get("label_len", 2.8 * b["tw"]) for b in books]
    thr = SHELF_FACTOR * float(np.median(lens))
    order = sorted(books, key=lambda b: float(np.dot([b["cx"], b["cy"]], u)))
    shelves, cur = [], [order[0]]
    for b in order[1:]:
        mean_u = np.mean([np.dot([x["cx"], x["cy"]], u) for x in cur])
        if float(np.dot([b["cx"], b["cy"]], u)) - mean_u > thr:
            shelves.append(cur)
            cur = [b]
        else:
            cur.append(b)
    shelves.append(cur)
    for i, sh in enumerate(shelves, 1):
        for b in sh:
            b["shelf"] = i
    for b in books:
        b["location"] = gn_map.get(b["key"])
    ref = _cab_norm(REF_CABINET)
    if ref:                       # المرجع = رقم الدولاب المكتوب، ومكان الكتاب = عمود location في GN.xlsx
        for b in books:
            if b["location"] is None:
                b["status"], b["tag"] = "غير موجود في ملف الإكسل", "unknown"
            elif b["location"] == "":
                b["status"], b["tag"] = "الدولاب غير مسجّل في ملف الإكسل", "unsure"
            elif _cab_norm(b["location"]) == ref:
                b["status"], b["tag"] = "✔ في مكانه الصحيح", "ok"
            else:
                b["status"], b["tag"] = f"✘ في مكان خاطئ (دولابه في الإكسل: {b['location']} — الحالي: {REF_CABINET.strip()})", "bad"
        return
    for b in books:
        same = [o for o in books if o["shelf"] == b["shelf"] and o is not b and o["location"]]
        if b["location"] is None:
            b["status"], b["tag"] = "غير موجود في ملف الإكسل", "unknown"
        elif b["location"] == "":
            b["status"], b["tag"] = "الدولاب غير مسجّل في ملف الإكسل", "unsure"
        elif not same:
            b["status"], b["tag"] = "غير مؤكد (لا توجد كتب مجاورة للمقارنة)", "unsure"
        else:
            cnt = Counter(o["location"] for o in same)
            top = max(cnt.values())
            leaders = [k for k, v in cnt.items() if v == top]
            if b["location"] in leaders:
                b["status"], b["tag"] = "✔ في مكانه الصحيح", "ok"
            else:
                b["status"], b["tag"] = f"✘ في مكان خاطئ (الرف غالبًا: {leaders[0]})", "bad"


def analyze_image(img, gn_map, refs, progress=None):
    books, phi = detect_labels_ocr(img, set(gn_map.keys()), progress)
    compute_geometry(books, phi, img.shape)
    if progress:
        progress("مطابقة الشكل مع الصور المرجعية ...")
    for b in books:
        b["shape_score"] = None
        if "quad" in b and refs.count():
            b["shape_score"] = refs.score_for(b["key"], describe_crop(warp_spine(img, b["quad"])))
    add_books_by_shape(img, books, phi, refs, gn_map)
    evaluate_books(books, gn_map, phi)
    return books, phi


def index_reference_image(img, name, gn_map, refs, progress=None):
    """يقرأ صورة مرجعية ويحفظ كعب كل كتاب مقروء في الفهرس. يرجع عدد الكتب."""
    books, phi = detect_labels_ocr(img, set(gn_map.keys()), progress)
    compute_geometry(books, phi, img.shape)
    stem = os.path.splitext(name)[0]
    for b in books:
        refs.add(b["key"], warp_spine(img, b["quad"]), re.sub(r"[^\w\-]", "_", stem))
    return len(books)


# ======================================================================
#                 قراءة الأرقام من الفيديو / الويب كام
# ======================================================================
ROT_CODES = [None, cv2.ROTATE_90_CLOCKWISE, cv2.ROTATE_90_COUNTERCLOCKWISE, cv2.ROTATE_180]


def _looks_like_label(crop, img_side):
    """فلتر سريع: الملصق أبيض في أغلبه وحجمه معقول (يستبعد نصوص الكعوب والخلفيات)."""
    if min(crop.shape[:2]) < 0.045 * img_side:
        return False
    g = cv2.cvtColor(crop, cv2.COLOR_BGR2GRAY)
    return float((g > 150).mean()) >= 0.35


def _read_gn_fast(crop, state):
    """قراءة سريعة لملصق: بعد أول نجاح نجرّب عائلة الاتجاه المعروفة فقط."""
    f = float(np.clip(700 / max(crop.shape[:2]), 2.0, 5.0))
    g = cv2.cvtColor(cv2.resize(crop, None, fx=f, fy=f, interpolation=cv2.INTER_CUBIC), cv2.COLOR_BGR2GRAY)
    g_alt = cv2.createCLAHE(2.0, (4, 4)).apply(g)
    # الاتجاه يتكرر كعائلة: (90° يمين/يسار) أو (0°/180°) لأن قص الملصق قد يخرج مقلوبًا 180°
    family = {0: [0, 3], 3: [0, 3], 1: [1, 2], 2: [1, 2]}
    order = family[state["pref"]] if state.get("pref") is not None else [1, 2, 0, 3]
    raws = []
    for variant in (g, g_alt):                      # العادي ثم المحسّن التباين
        for idx in order:
            gg = variant if ROT_CODES[idx] is None else cv2.rotate(variant, ROT_CODES[idx])
            t = OCR.string(gg, 6)
            nums = gn_numbers(t)
            if nums:
                state["pref"] = idx
                gl = glyph_count(t)
                return reconcile_readings([(n, gl) for n in nums], refine_gn_line(gg))
            raws.append(t.strip().replace("\n", " ")[:28])
    rw = state.setdefault("raw", [])
    rw.append(" | ".join(raws[:2]))
    del rw[:-6]
    return []


def detect_labels_fast(img, known, state):
    """نسخة سريعة من الكشف للفيديو (بدون قراءة معمّقة). ترجع (الكتب، زاوية الكعوب)."""
    OCR.require()
    state["known"] = known
    gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
    ph = state.setdefault("phis", [])
    ph.append(estimate_spine_angle(gray))
    del ph[:-9]
    phi = float(np.median(ph))                       # تنعيم الزاوية عبر الإطارات
    labels = find_white_labels(img)
    labels += find_text_labels(img, labels)
    labels += find_barcode_labels(gray, phi, labels)
    side = max(img.shape[:2])
    crops_all = [(lab, _warp_label_portrait(img, lab["box"])) for lab in labels]
    crops = [(lab, c) for lab, c in crops_all if _looks_like_label(c, side)]
    fallback = False
    if not crops and crops_all:                     # الفلتر رفض الكل: نجرب أفضل 4 مرشحات على أي حال
        crops, fallback = crops_all[:4], True
    crops = crops[:VIDEO_MAX_LABELS]
    dets = []
    workers = OCR_WORKERS if OCR.parallel else 1
    with ThreadPoolExecutor(max_workers=workers) as ex:
        reads = list(ex.map(lambda lc: _read_gn_fast(lc[1], state), crops))
    for (lab, _c), nums in zip(crops, reads):
        for n in nums:
            dets.append({"num": n, "strong": True, "cx": lab["cx"], "cy": lab["cy"],
                         "tw": lab["long"] / 2.8, "conf": 85.0})
    if crops and not dets:                           # لو فشلنا كثيرًا نعيد تجربة كل الاتجاهات
        state["miss"] = state.get("miss", 0) + 1
        if state["miss"] >= 6:
            state["pref"], state["miss"] = None, 0
    else:
        state["miss"] = 0
    books = _cluster_and_resolve(dets, known)
    compute_geometry(books, phi, img.shape)
    state["info"] = {
        "cand": len(labels), "passed": len(crops), "read": len(dets), "fallback": fallback, "phi": phi,
        "label_px": int(np.median([min(c.shape[:2]) for _l, c in crops])) if crops else 0,
        "boxes_all": [l["box"] for l, _c in crops_all], "boxes_ok": [l["box"] for l, _c in crops]}
    return books, phi


def sharpness(img):
    """مقياس حدّة الإطار (الأعلى = أوضح). نستخدمه لاختيار أوضح إطار بين عدة إطارات."""
    m = max(img.shape[:2])
    g = cv2.cvtColor(cv2.resize(img, None, fx=640.0 / m, fy=640.0 / m, interpolation=cv2.INTER_AREA)
                     if m > 640 else img, cv2.COLOR_BGR2GRAY)
    return float(cv2.Laplacian(g, cv2.CV_64F).var())


def draw_books_simple(img, books):
    out = img.copy()
    t = max(2, out.shape[1] // 700)
    colors = {"ok": GREEN, "bad": RED, "unsure": ORANGE, "unknown": GRAY}
    for b in books:
        c = colors.get(b.get("tag"), GRAY)
        cv2.polylines(out, [b["quad"].astype(np.int32)], True, c, t)
        cv2.putText(out, b["gn"], tuple(int(v) for v in b["quad"][0]), cv2.FONT_HERSHEY_SIMPLEX,
                    0.6 * t, c, t, cv2.LINE_AA)
    return out


class VideoScanner:
    """يقرأ الأرقام العامة من ملف فيديو أو من الويب كام في خيوط خلفية."""

    def __init__(self, gn_map, q, mode, path=None, target=""):
        self.gn_map, self.q, self.mode, self.path, self.target = gn_map, q, mode, path, target
        self.known = set(gn_map.keys())
        self.stop_flag = threading.Event()
        self.lock = threading.Lock()
        self.latest, self.latest_id, self.preview = None, 0, None
        self.seen, self.frames, self.pending = {}, {}, Counter()
        self.state = {}
        self.n_proc = self.fid = 0
        self.t0 = time.time()
        self.progress, self.last_gn, self.error = "", "", None
        self.target_hit = self.target_notified = False
        self.info_text, self.info_warn = "", False
        self.recent = []                       # آخر إطارات الويب كام (id, حدّة, إطار)
        self.dbg_count = 0

    def start(self):
        threading.Thread(target=self._run, daemon=True).start()

    def stop(self):
        self.stop_flag.set()

    # ---- التشغيل
    def _open(self):
        if self.mode == "file":
            return cv2.VideoCapture(self.path)
        cap = cv2.VideoCapture(CAMERA_INDEX, cv2.CAP_DSHOW) if os.name == "nt" else cv2.VideoCapture(CAMERA_INDEX)
        if not cap.isOpened():
            cap = cv2.VideoCapture(CAMERA_INDEX)
        cap.set(cv2.CAP_PROP_FRAME_WIDTH, CAMERA_SIZE[0])
        cap.set(cv2.CAP_PROP_FRAME_HEIGHT, CAMERA_SIZE[1])
        cap.set(cv2.CAP_PROP_BUFFERSIZE, 1)
        try:
            cap.set(cv2.CAP_PROP_AUTOFOCUS, 1)
        except Exception:
            pass
        return cap

    def _run(self):
        cap = None
        try:
            cap = self._open()
            if not cap.isOpened():
                raise RuntimeError("تعذر فتح الكاميرا أو ملف الفيديو.")
            OCR.require()
            self._loop_file(cap) if self.mode == "file" else self._loop_cam(cap)
        except Exception as ex:
            self.error = ex
            try:
                with open(os.path.join(BASE_DIR, "errors.log"), "a", encoding="utf-8") as fh:
                    fh.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n" + traceback.format_exc() + "\n")
            except Exception:
                pass
        finally:
            if cap is not None:
                cap.release()
            self.q.put(("scan_end", self))

    def _loop_file(self, cap):
        fps = cap.get(cv2.CAP_PROP_FPS) or 25.0
        total = int(cap.get(cv2.CAP_PROP_FRAME_COUNT) or 0)
        chunk = max(1, int(round(fps * VIDEO_STEP_SEC)))
        idx, best, best_s, best_i = 0, None, -1.0, 0
        while not self.stop_flag.is_set():
            ok, frame = cap.read()
            if not ok:
                break
            sh = sharpness(frame)                      # نختار أوضح إطار في كل مجموعة (يتفادى الإطارات المهزوزة)
            if sh > best_s:
                best, best_s, best_i = frame, sh, idx
            idx += 1
            if idx % chunk == 0:
                self._process(best, best_i / fps, best_s)
                best, best_s = None, -1.0
                self.progress = f"{min(100, int(100 * idx / total))}%" if total else f"{idx / fps:.0f}ث"

    def _loop_cam(self, cap):
        def grab_loop():
            while not self.stop_flag.is_set():
                ok, fr = cap.read()
                if not ok:
                    time.sleep(0.05)
                    continue
                sh = sharpness(fr)
                with self.lock:
                    self.latest, self.preview = fr, fr
                    self.latest_id += 1
                    self.recent.append((self.latest_id, sh, fr))
                    del self.recent[:-6]
        th = threading.Thread(target=grab_loop, daemon=True)
        th.start()
        last = 0
        while not self.stop_flag.is_set():
            with self.lock:
                fresh = [r for r in self.recent if r[0] > last]
                best = max(fresh, key=lambda r: r[1]) if fresh else None
            if best is None:
                time.sleep(0.05)
                continue
            last = best[0]
            self._process(best[2].copy(), time.time() - self.t0, best[1])
            time.sleep(WEBCAM_INTERVAL)
        th.join(timeout=1.5)

    # ---- معالجة إطار
    def _process(self, frame, t, sharp=0.0):
        m = max(frame.shape[:2])
        if m > VIDEO_MAX_SIDE:
            frame = cv2.resize(frame, None, fx=VIDEO_MAX_SIDE / m, fy=VIDEO_MAX_SIDE / m, interpolation=cv2.INTER_AREA)
        books, phi = detect_labels_fast(frame, self.known, self.state)
        evaluate_books(books, self.gn_map, phi)
        self.fid += 1
        self.n_proc += 1
        self._debug(frame, t, sharp, books)
        changed = self._ingest(frame, books, phi, t, self.fid)
        if self.mode == "file":
            self.preview = draw_books_simple(frame, books)
        if changed:
            self.q.put(("live", changed))

    def _debug(self, frame, t, sharp, books):
        """يكتب تقريرًا تشخيصيًا في scans/video_debug.log ويحفظ صور المرشحات (أول 40 إطارًا)."""
        info = self.state.get("info", {})
        px = info.get("label_px", 0)
        self.info_text = (f"ملصقات مرشحة: {info.get('cand', 0)} | اجتازت الفلتر: {info.get('passed', 0)} | "
                          f"قُرئ: {info.get('read', 0)} | عرض الملصق ≈ {px}px | حدّة: {sharp:.0f}")
        self.info_warn = False
        if not info.get("cand"):
            self.info_text += " — لا توجد ملصقات في الإطار"
            self.info_warn = True
        elif px and px < 90:
            self.info_text += " — ⚠ الملصقات صغيرة: قرّب الكاميرا"
            self.info_warn = True
        try:
            mode = "a" if self.fid > 1 else "w"
            with open(os.path.join(SCANS_DIR, "video_debug.log"), mode, encoding="utf-8") as fh:
                fh.write(f"[{self.fid}] t={t:.1f}s size={frame.shape[1]}x{frame.shape[0]} sharp={sharp:.0f} "
                         f"cand={info.get('cand')} passed={info.get('passed')} fallback={info.get('fallback')} "
                         f"label_px={px} read={info.get('read')} books={[b['gn'] for b in books]} "
                         f"raw_ocr={self.state.get('raw', [])[-3:]}\n")
            if self.dbg_count < 40 and (self.fid <= 6 or self.fid % 5 == 0):
                dbg = frame.copy()
                for bx in info.get("boxes_all", []):
                    cv2.polylines(dbg, [bx.astype(np.int32)], True, (0, 0, 255), 2)
                for bx in info.get("boxes_ok", []):
                    cv2.polylines(dbg, [bx.astype(np.int32)], True, (0, 200, 0), 3)
                os.makedirs(os.path.join(SCANS_DIR, "debug"), exist_ok=True)
                save_image(os.path.join(SCANS_DIR, "debug", f"dbg_{self.fid:04d}.jpg"), dbg)
                self.dbg_count += 1
        except Exception:
            pass

    def _ingest(self, frame, books, phi, t, fid):
        """يحدّث قائمة الأرقام المقروءة ويحتفظ بأفضل إطار لكل كتاب. يرجع المفاتيح الجديدة."""
        new_keys, jpg = [], None
        with self.lock:
            for b in books:
                key = b["key"]
                if not b.get("known") and key not in self.seen:
                    self.pending[key] += 1               # رقم غير معروف: نطلب رؤيته أكثر من مرة
                    need = MIN_SEEN_UNKNOWN if len(key) >= 4 else MIN_SEEN_UNKNOWN_SHORT
                    if self.pending[key] < need:
                        continue
                nb = sum(1 for o in books if o is not b and o["shelf"] == b["shelf"] and o["location"])
                ent = self.seen.get(key)
                if ent is None:
                    ent = self.seen[key] = {"count": 0, "quality": -1}
                    new_keys.append(key)
                    self.last_gn = key
                ent["count"] += 1
                if nb > ent["quality"] or "book" not in ent:
                    if jpg is None:
                        jpg = cv2.imencode(".jpg", frame, [cv2.IMWRITE_JPEG_QUALITY, 88])[1]
                        self.frames[fid] = {"jpg": jpg, "phi": phi, "t": t}
                    ent.update(quality=nb, fid=fid, book=b, t=t)
                if key == self.target:
                    self.target_hit = True
            used = {e["fid"] for e in self.seen.values()}
            for f in list(self.frames):
                if f not in used:
                    del self.frames[f]
        return new_keys

    def finalize(self):
        """يحوّل الإطارات المحفوظة إلى نتائج بنفس شكل تحليل الصور (بدون تكرار)."""
        owners = {}
        for key, ent in self.seen.items():
            owners.setdefault(ent["fid"], []).append(ent["book"])
        results = []
        for fid in sorted(owners):
            meta = self.frames[fid]
            img = cv2.imdecode(meta["jpg"], cv2.IMREAD_COLOR)
            results.append({"name": f"إطار {meta['t']:.1f}ث", "img": img, "books": owners[fid], "phi": meta["phi"]})
        return results


def open_with_system(path):
    """يفتح الملف في البرنامج الافتراضي في الكمبيوتر (مستعرض الصور)."""
    if sys.platform.startswith("win"):
        os.startfile(path)
    elif sys.platform == "darwin":
        subprocess.Popen(["open", path])
    else:
        subprocess.Popen(["xdg-open", path])


# ======================================================================
#                                الواجهة
# ======================================================================
def make_book_icon(size=256):
    """أيقونة كتاب: غلاف أزرق بكعب داكن، حافة أوراق بيضاء، شريط أحمر، وشريط عنوان ذهبي."""
    S = 512
    im = Image.new("RGBA", (S, S), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    # ظل خفيف
    d.rounded_rectangle((70, 70, 450, 478), radius=34, fill=(0, 0, 0, 60))
    # حافة الأوراق (يمين وأسفل الغلاف)
    d.rounded_rectangle((104, 48, 462, 462), radius=26, fill=(236, 228, 205, 255), outline=(150, 140, 115, 255), width=6)
    for k in range(5):                                       # خطوط الأوراق على الحافة السفلية
        y = 436 - k * 7
        d.line((130, y, 452, y), fill=(190, 180, 150, 255), width=3)
    # الغلاف
    d.rounded_rectangle((56, 34, 430, 440), radius=30, fill=(30, 87, 160, 255), outline=(14, 48, 100, 255), width=8)
    # الكعب
    d.rounded_rectangle((56, 34, 128, 440), radius=30, fill=(18, 58, 118, 255))
    d.rectangle((100, 34, 128, 440), fill=(18, 58, 118, 255))
    d.line((128, 46, 128, 428), fill=(10, 36, 78, 255), width=5)
    for y in (96, 372):                                      # شريطان ذهبيان على الكعب
        d.rectangle((60, y, 124, y + 14), fill=(236, 190, 70, 255))
    # لوحة العنوان
    d.rounded_rectangle((170, 110, 396, 250), radius=16, fill=(244, 206, 96, 255), outline=(190, 140, 30, 255), width=5)
    for i, w in enumerate((176, 140, 160)):
        y = 140 + i * 34
        d.rounded_rectangle((192, y, 192 + w, y + 14), radius=7, fill=(120, 72, 14, 255))
    d.rounded_rectangle((170, 300, 396, 316), radius=8, fill=(236, 190, 70, 255))
    d.rounded_rectangle((170, 340, 330, 354), radius=7, fill=(236, 190, 70, 255))
    # الشريط الأحمر (فاصل الصفحات)
    d.polygon([(330, 440), (330, 500), (352, 482), (374, 500), (374, 440)], fill=(200, 30, 45, 255))
    return im.resize((size, size), Image.LANCZOS)


MAIN_COLS = (("img", "الصورة", 55), ("gn", "الرقم العام GN", 95), ("title", "العنوان", 230), ("author", "المؤلف", 140),
             ("dept", "القسم", 120), ("loc", "الدولاب", 70), ("shelf", "الرف", 80), ("status", "الحالة", 240),
             ("row", "صف الصورة", 65), ("how", "التعرف", 65), ("shape", "الشكل", 55))


def _fix_treeview_tag_colors(style):
    """بايثون 3.7.3 - 3.8.x على ويندوز (Tk 8.6.9) فيه خطأ معروف: ألوان صفوف Treeview (tag_configure) لا تظهر،
    فلا يُظلَّل الكتاب الخاطئ المكان بالأحمر. الحل: حذف إدخالات '!disabled','!selected' من خريطة النمط."""
    try:
        for opt in ("foreground", "background"):
            fixed = [e for e in style.map("Treeview", query_opt=opt) if e[:2] != ("!disabled", "!selected")]
            style.map("Treeview", **{opt: fixed})
    except Exception:
        pass


def _tag_style(tag, bg):
    """ألوان صف الجدول: الكتاب الخاطئ المكان يُظلَّل بالأحمر مع نص أحمر داكن."""
    if tag == "bad":
        return {"background": "#f4a6ad", "foreground": "#7f0000"}
    return {"background": bg}


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self._set_app_icon()
        self.title("نظام التعرف على كتب المكتبة الجامعية (GN + الشكل)")
        self.geometry("1400x820")
        self.minsize(1050, 640)
        self.gn_map, self.results, self.highlight = {}, [], None
        self.refs = RefIndex()
        self.tkimg = None
        self.q = queue.Queue()
        self.busy = False
        self.scanner = None
        self.dept_map = {}
        self.book_info = {}
        self.excel_sheet = None
        self.excel_headers, self.excel_columns = [], {}
        self.inventory_windows = []
        self.search_hits, self.hit_pos = [], 0
        self.editor, self.editor_time = None, 0.0
        self.protocol("WM_DELETE_WINDOW", self._on_app_close)
        self._build_ui()
        self.load_excel(silent=True)
        self.after(150, self._poll)
        self._index_pending = False
        self.after(300, self._ensure_ocr)
        self.after(600, self.index_new_references)

    # ---------- محرك OCR (Tesseract أو RapidOCR)
    def _show_engine(self):
        self.title("نظام التعرف على كتب المكتبة الجامعية (GN + الشكل) — محرك القراءة: " + OCR.title)

    def _ensure_ocr(self):
        """عند غياب Tesseract (أو عدم اشتغاله): يثبّت rapidocr-onnxruntime تلقائيًا في الخلفية."""
        if OCR.ready:
            self._show_engine()
        if OCR.ready or OCR.install_state == "running":
            return
        if not AUTO_INSTALL_RAPIDOCR:
            messagebox.showwarning("OCR", OCR.explain())
            return
        self.status.set("لم يُعثر على Tesseract يعمل — جاري تثبيت RapidOCR تلقائيًا (يلزم اتصال بالإنترنت) ...")
        OCR.install_async(progress=lambda m: self.q.put(("progress", m)),
                          done=lambda ok: self.q.put(("ocr_ready", ok)))

    def _ocr_ok(self, parent=None):
        """True لو المحرك جاهز؛ وإلا يشرح الحالة ويعيد محاولة التثبيت عند الحاجة."""
        if OCR.ready:
            return True
        if OCR.install_state == "running":
            messagebox.showinfo("OCR", "جاري تثبيت محرك القراءة RapidOCR في الخلفية ...\nانتظر حتى يكتمل ثم أعد المحاولة.", parent=parent)
        elif messagebox.askyesno("OCR", OCR.explain() + "\n\nهل تريد إعادة محاولة التثبيت التلقائي الآن؟", parent=parent):
            self._ensure_ocr()
        return False

    def _ocr_finished(self, ok):
        if ok and OCR.ready:
            self._show_engine()
            self.status.set(f"تم تجهيز محرك القراءة: {OCR.title} — جاهز.")
            if self._index_pending:
                self._index_pending = False
                self.index_new_references()
        else:
            self.status.set("تعذر تجهيز محرك OCR.")
            messagebox.showerror("OCR", OCR.explain())

    # ---------- بناء الواجهة
    def _build_ui(self):
        st = ttk.Style(self)
        try:
            st.theme_use("clam")
        except tk.TclError:
            pass
        _fix_treeview_tag_colors(st)
        st.configure("TButton", padding=8, font=("Tahoma", 10))
        st.configure("Accent.TButton", background="#1a73e8", foreground="white", font=("Tahoma", 10, "bold"))
        st.map("Accent.TButton", background=[("active", "#1558b0")])
        st.configure("Treeview", rowheight=26, font=("Tahoma", 10))
        st.configure("Treeview.Heading", font=("Tahoma", 10, "bold"))

        top = ttk.Frame(self, padding=8)
        top.pack(fill="x")
        # خانة البحث تُبنى أولًا: في pack يأخذ الأسبق المساحة، فلا تختفي عند ضيق النافذة (شاشات ويندوز 11 عالية التكبير)
        self.search_var = tk.StringVar()
        ttk.Button(top, text="🔍 بحث", command=self.search_book).pack(side="left", padx=4)
        e = ttk.Entry(top, textvariable=self.search_var, width=22, justify="center", font=("Tahoma", 11))
        e.pack(side="left", padx=4)
        e.bind("<Return>", lambda _e: self.search_book())
        ttk.Label(top, text="الرقم العام المطلوب:").pack(side="left", padx=4)
        ttk.Button(top, text="📚 إضافة صور مرجعية للأرفف", command=self.add_reference).pack(side="right", padx=4)
        ttk.Button(top, text="📷 تحليل صور الأرفف", style="Accent.TButton", command=self.scan_shelves
                   ).pack(side="right", padx=4)
        ttk.Button(top, text="📋 الجرد", style="Accent.TButton", command=self.open_inventory).pack(side="right", padx=4)
        ttk.Button(top, text="➕ مقتنى جديد", command=self.add_new_holding).pack(side="right", padx=4)
        self.video_btn = ttk.Button(top, text="🎥 مسح بالفيديو / الويب كام", command=self.toggle_video_scan)
        self.video_btn.pack(side="right", padx=4)
        ttk.Button(top, text="🧱 فهرسة المرجعيات", command=lambda: self.index_new_references(force=True)
                   ).pack(side="right", padx=4)
        ttk.Button(top, text="🔄 تحديث الإكسل", command=self.load_excel).pack(side="right", padx=4)

        self.deep_var = tk.BooleanVar(value=DEEP_SCAN)
        ttk.Checkbutton(top, text="قراءة معمّقة (أدق وأبطأ)", variable=self.deep_var,
                        command=self._toggle_deep).pack(side="right", padx=10)


        bar2 = ttk.Frame(self, padding=(8, 0, 8, 4))
        bar2.pack(fill="x")
        # الدولاب الحالي وزر التصفية في الصف الثاني (الصف الأول مزدحم: لا نزاحم خانة البحث عن الرقم العام)
        self.cab_var = tk.StringVar()
        ttk.Label(bar2, text="الدولاب الحالي:").pack(side="left", padx=(4, 4))
        ce = ttk.Entry(bar2, textvariable=self.cab_var, width=8, justify="center", font=("Tahoma", 11))
        ce.pack(side="left", padx=4)
        ce.bind("<KeyRelease>", lambda _e: self._cabinet_changed())
        self.only_bad = tk.BooleanVar(value=False)
        ttk.Checkbutton(bar2, text="⚠ تصفية: الكتب في مكان خاطئ فقط", variable=self.only_bad,
                        style="Toolbutton", command=self.fill_table).pack(side="left", padx=(14, 4))
        ttk.Button(bar2, text="✏️ تصحيح الرقم / البيانات", command=self.correct_selected).pack(side="right", padx=4)
        ttk.Button(bar2, text="🖼️ عرض الصورة", command=self.open_in_viewer).pack(side="right", padx=4)
        self.next_btn = ttk.Button(bar2, text="⏭ النتيجة التالية", command=self.next_hit, state="disabled")
        self.next_btn.pack(side="right", padx=4)
        self.hit_label = ttk.Label(bar2, text="", font=("Tahoma", 10, "bold"))
        self.hit_label.pack(side="right", padx=8)
        self.auto_open_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(bar2, text="عند البحث: افتح صورة الكتاب المطلوب تلقائيًا في مستعرض الصور",
                        variable=self.auto_open_var).pack(side="right", padx=10)

        body = ttk.PanedWindow(self, orient="horizontal")
        body.pack(fill="both", expand=True, padx=8, pady=4)
        left = ttk.Frame(body)
        body.add(left, weight=2)
        self.img_combo = ttk.Combobox(left, state="readonly")
        self.img_combo.pack(fill="x", pady=(0, 4))
        self.img_combo.bind("<<ComboboxSelected>>", lambda _e: self.render())
        self.canvas = tk.Canvas(left, bg="#202124", highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Configure>", lambda _e: self.render())
        self.canvas.bind("<Button-1>", self.open_in_viewer)   # للضغط المزدوج استبدل بـ "<Double-Button-1>"

        right = ttk.Frame(body)
        body.add(right, weight=3)
        self.tree = ttk.Treeview(right, columns=[c[0] for c in MAIN_COLS], show="headings")
        for c, t, w in MAIN_COLS:
            self.tree.heading(c, text=t)
            self.tree.column(c, width=w, anchor="center", stretch=False)
        sb = ttk.Scrollbar(right, orient="vertical", command=self.tree.yview)
        hsb = ttk.Scrollbar(right, orient="horizontal", command=self.tree.xview)      # لأن الأعمدة أكثر من عرض الجدول
        self.tree.configure(yscrollcommand=sb.set, xscrollcommand=hsb.set)
        hsb.pack(side="bottom", fill="x")
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        for tag, bg in (("ok", "#d9f2d9"), ("bad", "#f8d7da"), ("unsure", "#fff3cd"), ("unknown", "#e2e3e5")):
            self.tree.tag_configure(tag, **_tag_style(tag, bg))
        self.tree.bind("<<TreeviewSelect>>", self.on_row_select)
        self.tree.bind("<Double-1>", self._on_tree_double)      # نقر مزدوج على الصف = تصحيح رقمه

        self.status = tk.StringVar(value="جاهز.")
        ttk.Label(self, textvariable=self.status, relief="sunken", anchor="w", padding=4
                  ).pack(fill="x", side="bottom")

    def _set_app_icon(self):
        """أيقونة البرنامج: كتاب (تُرسم برمجيًا). على ويندوز تُحفظ أيضًا كملف book_icon.ico بجانب البرنامج."""
        try:
            self._icon_img = ImageTk.PhotoImage(make_book_icon(64))          # يجب الاحتفاظ بها حتى لا تُحذف
            self.iconphoto(True, self._icon_img)                              # كل النوافذ (الرئيسية والجرد) تستخدمها
            if sys.platform.startswith("win"):
                ico = os.path.join(BASE_DIR, "book_icon.ico")
                if not os.path.exists(ico):
                    make_book_icon(256).save(ico, format="ICO", sizes=[(16, 16), (24, 24), (32, 32), (48, 48),
                                                                       (64, 64), (128, 128), (256, 256)])
                self.iconbitmap(default=ico)
        except Exception:
            log_exception()

    def _on_app_close(self):
        for w in list(self.inventory_windows):             # كل نافذة جرد مفتوحة تُصدِّر جردها قبل الإغلاق
            try:
                w._on_close()
            except Exception:
                log_exception()
        self.destroy()

    def open_inventory(self):
        """زر الجرد: نافذة بها (تسجيل الدخول / تسجيل مستخدم جديد)."""
        try:
            GateWindow(self)
        except Exception as ex:
            log_exception()
            messagebox.showerror("الجرد", f"تعذر فتح نافذة الجرد:\n{ex}\nالتفاصيل في الملف errors.log")

    def _toggle_deep(self):
        global DEEP_SCAN
        DEEP_SCAN = bool(self.deep_var.get())

    # ---------- مهام خلفية (حتى لا تتجمد الواجهة)
    def run_bg(self, fn, done):
        if self.busy:
            messagebox.showinfo("انتظر", "هناك عملية قيد التنفيذ.")
            return
        self.busy = True
        self.config(cursor="watch")

        def worker():
            try:
                res, err = fn(lambda m: self.q.put(("progress", m))), None
            except Exception as ex:
                res, err = None, ex
                try:
                    with open(os.path.join(BASE_DIR, "errors.log"), "a", encoding="utf-8") as fh:
                        fh.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n" + traceback.format_exc() + "\n")
                except Exception:
                    pass
            self.q.put(("done", (done, res, err)))
        threading.Thread(target=worker, daemon=True).start()

    def _poll(self):
        try:
            while True:
                kind, data = self.q.get_nowait()
                if kind == "progress":
                    self.status.set(data)
                elif kind == "live":
                    self._live_refresh(data)
                elif kind == "scan_end":
                    self._scan_finished(data)
                elif kind == "ocr_ready":
                    self._ocr_finished(data)
                else:
                    done, res, err = data
                    self.busy = False
                    self.config(cursor="")
                    if err:
                        tb = traceback.extract_tb(err.__traceback__)
                        where = f"\n\n(الدالة: {tb[-1].name} - السطر {tb[-1].lineno})" if tb else ""
                        messagebox.showerror("خطأ", f"{err}{where}\nالتفاصيل في الملف errors.log")
                    else:
                        done(res)
        except queue.Empty:
            pass
        self.after(150, self._poll)

    # ---------- الإكسل
    def load_excel(self, silent=False):
        try:
            self.dept_map, self.book_info, self.excel_sheet = {}, {}, None
            self.excel_headers, self.excel_columns = [], {}
            sheets = pd.read_excel(EXCEL_PATH, dtype=str, sheet_name=None)     # كل الأوراق
            found, seen_cols = None, []
            for name, df in sheets.items():
                cols = {str(c).strip().lower(): c for c in df.columns}
                seen_cols.append(f"{name}: {[str(c) for c in df.columns]}")
                pick = lambda names, cols=cols: next((cols[n] for n in names if n in cols), None)
                loc_c, shelf_c = pick(LOC_NAMES), pick(SHELF_NAMES)
                if loc_c is None:                       # لا يوجد location: نعتبر عمود الرف هو المكان
                    loc_c, shelf_c = shelf_c, None
                gn_c = pick(GN_NAMES)
                if loc_c is not None and gn_c is not None:
                    title_c = find_col(cols, TITLE_NAMES, TITLE_WORDS)
                    author_c = find_col(cols, AUTHOR_NAMES, AUTHOR_WORDS)
                    dept_c = find_col(cols, DEPT_NAMES, DEPT_WORDS)
                    if dept_c is None:
                        dept_c = guess_department_column(df, {loc_c, gn_c, title_c, author_c, shelf_c})
                    found = (name, df, loc_c, gn_c, dept_c, title_c, author_c, shelf_c,
                             find_col(cols, DATE_NAMES), find_col(cols, MODBY_NAMES))
                    break
            if found is None:
                raise KeyError("columns:" + " | ".join(seen_cols))
            name, df, loc_c, gn_c, dept_c, title_c, author_c, shelf_c, date_c, by_c = found
            self.excel_sheet = name
            self.excel_headers = [str(c) for c in df.columns]
            self.excel_columns = {"GN": gn_c, "location": loc_c, "title": title_c, "author": author_c,
                                  "department": dept_c, "shelf": shelf_c, "date": date_c, "modified_by": by_c}
            self.gn_map, skipped = {}, 0
            val = lambda r, c: "" if c is None or pd.isna(r[c]) else str(r[c]).strip()
            for _, r in df.dropna(subset=[gn_c]).iterrows():
                k = norm_gn(r[gn_c])
                if not k or not gn_len_ok(k):
                    skipped += 1
                    continue
                if k not in self.gn_map:
                    self.gn_map[k] = val(r, loc_c)
                    self.book_info[k] = {"title": val(r, title_c), "author": val(r, author_c),
                                         "department": val(r, dept_c), "location": self.gn_map[k],
                                         "shelf": val(r, shelf_c), "date": val(r, date_c), "modified_by": val(r, by_c)}
                    if self.book_info[k]["department"]:
                        self.dept_map[k] = self.book_info[k]["department"]
            extra = f" (تم تجاهل {skipped} صف رقمه أطول من {GN_MAX_DIGITS} خانات أو غير مفهوم)" if skipped else ""
            self.status.set(f"تم تحميل {len(self.gn_map)} كتاب من الورقة «{name}»{extra} — "
                            f"الكتب المفهرسة بالشكل: {self.refs.count()}")
            if not self.gn_map and not silent:
                messagebox.showwarning("الإكسل", "تمت قراءة الملف لكن لا توجد أرقام عامة صالحة في عمود GN.")
        except FileNotFoundError:
            self.gn_map = {}
            if not silent:
                messagebox.showwarning("الإكسل", f"لم يتم العثور على الملف:\n{EXCEL_PATH}\n"
                                       "تأكد أن اسمه GN.xlsx بالظبط (بدون .xlsx مكررة) وأنه في نفس مجلد library_app.py")
            self.status.set(f"ملف GN.xlsx غير موجود في: {BASE_DIR}")
        except KeyError as ex:
            self.gn_map = {}
            messagebox.showerror("الإكسل", "لم أجد عمودي location و GN (أو ما يقابلهما بالعربي: الدولاب / الرقم العام).\n"
                                 "تأكد أن العناوين في الصف الأول من الورقة.\n\nالأعمدة التي وجدتها:\n"
                                 + str(ex).replace("'columns:", "").replace("columns:", "").strip("'\""))
        except PermissionError:
            self.gn_map = {}
            messagebox.showerror("الإكسل", "الملف مفتوح أو مقفول من برنامج آخر. احفظه وأغلقه ثم اضغط «تحديث الإكسل».")
        except Exception as ex:
            self.gn_map = {}
            messagebox.showerror("الإكسل", f"خطأ في قراءة الملف:\n{ex}")

    # ---------- مصدر الصور
    def ask_source(self, title):
        choice = {"v": None}
        win = tk.Toplevel(self)
        win.title(title)
        win.transient(self)
        win.resizable(False, False)
        ttk.Label(win, text=title, font=("Tahoma", 11, "bold")).pack(padx=30, pady=(18, 10))

        def pick(v):
            choice["v"] = v
            win.destroy()
        ttk.Button(win, text="🖼️ تحميل صورة / صور من ملف", command=lambda: pick("file")).pack(fill="x", padx=30, pady=4)
        ttk.Button(win, text="📸 التقاط بالكاميرا", command=lambda: pick("camera")).pack(fill="x", padx=30, pady=(4, 18))
        win.grab_set()
        self.wait_window(win)
        return choice["v"]

    def get_images(self, title, save_dir):
        src = self.ask_source(title)
        out = []
        if src == "file":
            paths = filedialog.askopenfilenames(title=title, filetypes=[("Images", " ".join("*" + e for e in IMG_EXT))])
            for p in paths:
                try:
                    out.append((os.path.basename(p), read_image(p), p))
                except Exception as ex:
                    messagebox.showerror("صورة", f"تعذر فتح {p}\n{ex}")
        elif src == "camera":
            frame = capture_from_camera()
            if frame is not None:
                name = f"cam_{time.strftime('%Y%m%d_%H%M%S')}.jpg"
                path = os.path.join(save_dir, name)
                save_image(path, frame)
                out.append((name, frame, path))
        return out

    # ---------- الصور المرجعية + الفهرسة
    def add_reference(self):
        imgs = self.get_images("إضافة صور مرجعية لأرفف الكتب", BOOKS_DIR)
        n = 0
        for name, _img, path in imgs:
            if os.path.dirname(os.path.abspath(path)) != BOOKS_DIR:
                base, ext = os.path.splitext(name)
                shutil.copy2(path, os.path.join(BOOKS_DIR, f"{base}_{int(time.time() * 1000)}{ext}"))
            n += 1
        if n:
            self.status.set(f"تم حفظ {n} صورة مرجعية في booksimg — جاري الفهرسة ...")
            self.index_new_references()

    def index_new_references(self, force=False):
        if self.busy:
            return
        if not OCR.ready:
            if force:
                self._ocr_ok()
            else:
                self._index_pending = True             # يبدأ تلقائيًا بعد تجهيز محرك OCR
            return
        done_list = []
        if os.path.exists(INDEX_JSON) and not force:
            try:
                done_list = json.load(open(INDEX_JSON, encoding="utf-8"))
            except Exception:
                done_list = []
        files = [f for f in os.listdir(BOOKS_DIR) if f.lower().endswith(IMG_EXT)]
        todo = files if force else [f for f in files if f not in done_list]
        if not todo:
            if force:
                self.status.set("لا توجد صور مرجعية للفهرسة.")
            return
        if not self.gn_map:
            self.load_excel(silent=True)
        if force:
            for f in os.listdir(INDEX_DIR):
                if f.lower().endswith(".png"):
                    os.remove(os.path.join(INDEX_DIR, f))
            self.refs.items = {}
            done_list = []

        def job(progress):
            total = 0
            for i, f in enumerate(todo, 1):
                progress(f"فهرسة الصورة المرجعية {i}/{len(todo)}: {f}")
                total += index_reference_image(read_image(os.path.join(BOOKS_DIR, f)), f, self.gn_map, self.refs,
                                               lambda m: progress(f"[{i}/{len(todo)}] {m}"))
                done_list.append(f)
            json.dump(done_list, open(INDEX_JSON, "w", encoding="utf-8"))
            return total

        self.run_bg(job, lambda n: self.status.set(
            f"تمت الفهرسة: {n} كتاب — إجمالي الكتب المفهرسة بالشكل: {self.refs.count()}"))

    # ---------- تحليل صور الأرفف
    def scan_shelves(self):
        if not self.gn_map:
            self.load_excel(silent=True)
        imgs = self.get_images("اختيار صور الأرفف للتحليل", SCANS_DIR)
        if not imgs:
            return
        append = False
        if self.results:
            ans = messagebox.askyesnocancel(
                "إضافة الصور", f"توجد نتائج سابقة ({len(self.results)} صورة).\n\n"
                               "نعم = إضافة الصور الجديدة إليها (فيبحث البرنامج في الكل)\n"
                               "لا = استبدال النتائج السابقة\nإلغاء = عدم التحليل")
            if ans is None:
                return
            append = bool(ans)

        def job(progress):
            res = []
            for i, (name, img, _p) in enumerate(imgs, 1):
                books, phi = analyze_image(img, self.gn_map, self.refs,
                                           lambda m: progress(f"[{i}/{len(imgs)}] {name}: {m}"))
                res.append({"name": name, "img": img, "books": books, "phi": phi})
            return res

        self.run_bg(job, lambda res: self._scan_done(res, append))

    def _scan_done(self, res, append=False):
        first = len(self.results) if append else 0
        self.results = (self.results + res) if append else res
        self.highlight, self.search_hits, self.hit_pos = None, [], 0
        self._update_hit_ui()
        self.img_combo["values"] = [f"{i + 1}) {r['name']} — {len(r['books'])} كتاب" for i, r in enumerate(self.results)]
        self.img_combo.current(first)
        self.fill_table()
        total = sum(len(r["books"]) for r in self.results)
        if append:
            added = sum(len(r["books"]) for r in res)
            self.status.set(f"تمت إضافة {len(res)} صورة ({added} كتاب) — الإجمالي: {total} كتاب في {len(self.results)} صورة.")
        else:
            self.status.set(f"تم التحليل: {total} كتاب في {len(res)} صورة.")
        self.render()
        if self.search_var.get().strip():
            self.search_book()

    def fill_table(self):
        self.tree.delete(*self.tree.get_children())
        only_bad = self.only_bad.get()
        shown = 0
        for i, r in enumerate(self.results):
            u, p = spine_vectors(r["phi"])
            for j, b in sorted(enumerate(r["books"]), key=lambda t: (t[1]["shelf"], np.dot([t[1]["cx"], t[1]["cy"]], p))):
                if only_bad and b["tag"] != "bad":
                    continue
                shown += 1
                how = "شكل" if b["src"] == "shape" else ("يدوي ✏️" if b.get("manual_fix") else ("ملصق*" if b.get("corrected") else "ملصق"))
                sc = b.get("shape_score")
                info = self.book_info.get(b["key"], {})
                self.tree.insert("", "end", iid=f"{i}:{j}", tags=(b["tag"],),
                                 values=(f"#{i + 1}", gn_label(b["gn"]), info.get("title") or "—", info.get("author") or "—",
                                         info.get("department") or "—", b["location"] or "—", info.get("shelf") or "—",
                                         b["status"], b["shelf"], how, f"{int(sc * 100)}%" if sc is not None else "—"))
        if only_bad and self.results:
            self.status.set(f"الكتب في مكان خاطئ: {shown}" if shown else "لا توجد كتب في مكان خاطئ.")

    # ---------- البحث
    def search_book(self):
        if self.scanner is not None:
            messagebox.showinfo("بحث", "اكتب الرقم قبل بدء المسح بالفيديو وسيصدر البرنامج صوتًا عند العثور عليه.")
            return
        q = norm_gn(self.search_var.get())
        if not q:
            messagebox.showinfo("بحث", "اكتب الرقم العام (مثال: GN12345 أو 12345)")
            return
        if not self.results:
            messagebox.showinfo("بحث", "قم أولًا بتحليل صورة رف.")
            return
        hits = [(i, j) for i, r in enumerate(self.results) for j, b in enumerate(r["books"]) if b["key"] == q]
        if hits:
            self.search_hits, self.hit_pos = hits, 0
            self._show_hit(beep=True)
            return
        self.search_hits, self.hit_pos = [], 0
        self._update_hit_ui()
        # لم يُقرأ الملصق: نحاول بالشكل
        if q in self.refs.items:
            paths = [p for _d, p in self.refs.items[q]]
            self.status.set("لم يُقرأ الملصق — جاري البحث بالشكل ...")

            def job(_progress):
                for i, r in enumerate(self.results):
                    quad = locate_by_appearance(r["img"], paths)
                    if quad is not None:
                        return i, quad
                return None

            def done(res):
                if res:
                    i, quad = res
                    self.highlight = (i, q, quad)
                    self.img_combo.current(i)
                    self.render()
                    self.beep()
                    self.status.set(f"تم التعرف على GN:{q} بالشكل (الملصق غير مقروء) — موضح بالعلامة.")
                    if self.auto_open_var.get():
                        self.open_in_viewer()
                else:
                    self.highlight = None
                    self.render()
                    self.status.set(f"الرقم GN:{q} غير ظاهر في الصور المحللة.")
                    messagebox.showinfo("بحث", "الكتاب المطلوب غير ظاهر في الصور.")
            self.run_bg(job, done)
            return
        self.highlight = None
        self.render()
        self.status.set(f"الرقم GN:{q} غير ظاهر في الصور المحللة.")
        messagebox.showinfo("بحث", "الكتاب المطلوب غير ظاهر في الصور.")

    def _on_tree_double(self, e):
        if self.tree.identify_row(e.y):
            self.correct_selected()

    def authenticate_editor(self, parent=None):
        """تسجيل دخول من ملف users.xlsx قبل تعديل بيانات الكتب أو إدخال مقتنى جديد. يرجع اسم المستخدم أو None.
        بعد النجاح لا يُطلب الدخول ثانية لمدة EDIT_SESSION_MINUTES دقيقة (0 = يُطلب كل مرة)."""
        now = time.time()
        if self.editor and EDIT_SESSION_MINUTES > 0 and now - self.editor_time <= EDIT_SESSION_MINUTES * 60:
            self.editor_time = now
            return self.editor
        self.editor = None
        try:
            users = load_xlsx_users()
        except UsersFileError as ex:
            messagebox.showerror("تسجيل الدخول", str(ex), parent=parent or self)
            return None
        host = parent or self
        dlg = LoginDialog(host, users=sorted(users, key=str.lower), check=lambda n, p: check_xlsx_login(users, n, p),
                          ask_dept=False, title="تسجيل الدخول — تعديل البيانات", heading="تسجيل الدخول للتعديل")
        host.wait_window(dlg)
        if dlg.result:
            self.editor, self.editor_time = dlg.result[0], time.time()
            return self.editor
        return None

    def _cabinet_changed(self):
        """رقم الدولاب الحالي = مرجع صحة المكان (فارغ = المقارنة بأغلبية الكتب في الرف)."""
        global REF_CABINET
        REF_CABINET = self.cab_var.get().strip()
        if self.results:
            self._reevaluate_all()
            self.fill_table()

    def _reevaluate_all(self):
        for rr in self.results:
            evaluate_books(rr["books"], self.gn_map, rr["phi"])

    def add_new_holding(self):
        """➕ مقتنى جديد: بعد تسجيل الدخول (users.xlsx) تُفتح نافذة إدخال بيانات كتاب جديد وتُحفظ في GN.xlsx."""
        user = self.authenticate_editor(self)
        if not user:
            return
        dlg = BookEditDialog(self, self, user, key="", mode="new")
        self.wait_window(dlg)
        if dlg.saved_keys:
            if self.results:                                   # قد يكون أحد الكتب المقروءة غير معروف قبل الآن
                self._reevaluate_all()
                self.fill_table()
                self.render()
            self.status.set("تمت إضافة " + "، ".join(gn_label(k) for k in dlg.saved_keys) + " إلى GN.xlsx.")

    def correct_selected(self):
        """✏️ تصحيح الرقم / البيانات: بعد تسجيل الدخول (users.xlsx) تُفتح نافذة بكل بيانات الكتاب المحدد
        (الرقم والعنوان والمؤلف والقسم والدولاب والرف) للتصحيح، وتُحفظ في GN.xlsx مع التاريخ واسم المستخدم."""
        if self.scanner is not None:
            messagebox.showinfo("تصحيح الرقم", "انتظر انتهاء المسح ثم صحّح الرقم.")
            return
        sel = self.tree.selection()
        if not sel or not re.fullmatch(r"\d+:\d+", sel[0]):          # صفوف المسح المباشر (live:...) لا تُصحَّح
            messagebox.showinfo("تصحيح الرقم", "حدد صفًا من الجدول أولًا.")
            return
        i, j = map(int, sel[0].split(":"))
        r = self.results[i]
        b = r["books"][j]
        old = b["key"]
        user = self.authenticate_editor(self)
        if not user:
            return

        def precheck(k):
            if k != old and any(o is not b and o["key"] == k for o in r["books"]):
                return messagebox.askyesno("رقم مكرر", f"الرقم {gn_label(k)} مقروء لكتاب آخر في نفس الصورة.\nهل تريد المتابعة؟")
            return True
        dlg = BookEditDialog(self, self, user, key=old, mode="edit", precheck=precheck)
        self.wait_window(dlg)
        res = dlg.result
        if not res:
            return
        key = res["key"]
        if key != old:
            b["key"], b["gn"], b["src"], b["corrected"], b["manual_fix"], b["shape_score"] = key, key, "label", False, True, None
            try:                                                   # سجل التصحيحات (يفيد في تحسين القراءة لاحقًا)
                with open(os.path.join(BASE_DIR, "corrections.log"), "a", encoding="utf-8") as fh:
                    fh.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')}\t{r['name']}\t{old}\t{key}\t{user}\n")
            except Exception:
                pass
        self._reevaluate_all()
        iid = f"{i}:{j}"
        self.highlight, self.search_hits, self.hit_pos = (i, key, None), [], 0
        self._update_hit_ui()
        self.fill_table()
        self.tree.selection_set(iid)
        self.tree.see(iid)
        self.img_combo.current(i)
        self.render()
        what = {"update": "وحُفظت بياناته في GN.xlsx", "append": "وأُضيف كمقتنى جديد في GN.xlsx",
                "rename": "وغُيِّر رقمه في GN.xlsx", "none": ""}.get(res["action"], "")
        head = f"تم تصحيح الرقم من {gn_label(old)} إلى {gn_label(key)}" if key != old else f"تم تعديل {gn_label(key)}"
        if key == old and res["action"] == "none":
            head = f"لا توجد تغييرات في {gn_label(key)}"
        self.status.set(f"{head} {what} — الدولاب: {b['location'] or '—'} — {b['status']}".replace("  ", " "))

    def _show_hit(self, beep=False):
        """يعرض الصورة التي بها الكتاب المطلوب (النتيجة الحالية) مع العلامة عليه."""
        i, j = self.search_hits[self.hit_pos]
        b = self.results[i]["books"][j]
        self.highlight = (i, b["key"], None)
        self.img_combo.current(i)
        self.render()
        self.tree.selection_set(f"{i}:{j}")
        self.tree.see(f"{i}:{j}")
        self._update_hit_ui()
        n = len(self.search_hits)
        extra = f" — النتيجة {self.hit_pos + 1} من {n}" if n > 1 else ""
        title = (self.book_info.get(b["key"], {}) or {}).get("title")
        self.status.set(f"تم العثور على GN:{b['gn']}{f' «{title}»' if title else ''} في الصورة {i + 1} ({self.results[i]['name']}){extra}"
                        f" — الدولاب: {b['location'] or '—'} — {b['status']}")
        if beep:
            self.beep()
        if self.auto_open_var.get():
            self.open_in_viewer()

    def next_hit(self):
        """الانتقال للنتيجة التالية (لو ظهر الرقم في أكثر من صورة)."""
        if len(self.search_hits) < 2:
            return
        self.hit_pos = (self.hit_pos + 1) % len(self.search_hits)
        self._show_hit()

    def _update_hit_ui(self):
        n = len(self.search_hits)
        self.hit_label.config(text=f"ظهر في {n} صور — النتيجة {self.hit_pos + 1}/{n}" if n > 1 else "")
        self.next_btn.config(state="normal" if n > 1 else "disabled")

    def beep(self):
        try:
            if winsound:
                winsound.Beep(1200, 250)
                winsound.Beep(1600, 250)
            else:
                self.bell()
        except Exception:
            self.bell()

    def on_row_select(self, _e):
        if self.scanner is not None:
            return
        sel = self.tree.selection()
        if not sel:
            return
        i, j = map(int, sel[0].split(":"))
        self.highlight = (i, self.results[i]["books"][j]["key"], None)
        self.img_combo.current(i)
        self.render()

    # ---------- الرسم
    def annotate(self, idx):
        r = self.results[idx]
        img = r["img"].copy()
        t = max(2, img.shape[1] // 700)
        colors = {"ok": GREEN, "bad": RED, "unsure": ORANGE, "unknown": GRAY}
        hl = None
        for b in r["books"]:
            if self.highlight and self.highlight[0] == idx and self.highlight[1] == b["key"] and self.highlight[2] is None:
                hl = b
                continue
            cv2.polylines(img, [b["quad"].astype(np.int32)], True, colors[b["tag"]], t)
            cv2.putText(img, b["gn"], tuple(int(v) for v in b["quad"][0]), cv2.FONT_HERSHEY_SIMPLEX,
                        0.5 * t, colors[b["tag"]], t, cv2.LINE_AA)
        quad, label = None, ""
        if hl is not None:
            quad, label = hl["quad"], "GN:" + hl["gn"]
        elif self.highlight and self.highlight[0] == idx and self.highlight[2] is not None:
            quad, label = self.highlight[2], "GN:" + self.highlight[1] + " (shape)"
        if quad is not None:
            q = np.array(quad, np.float32)
            cv2.polylines(img, [q.astype(np.int32)], True, MAGENTA, 4 * t)
            ctr, rad = q.mean(axis=0), 0
            if hl is not None:                       # دائرة حول الملصق نفسه (حلقة بيضاء تُبرزها على أي خلفية)
                ctr = np.array([hl["cx"], hl["cy"]], np.float32)
                rad = int(max(28, 0.65 * hl.get("label_len", 2.8 * hl["tw"])))
                cv2.circle(img, (int(ctr[0]), int(ctr[1])), rad + 4 * t, (255, 255, 255), max(1, t // 2) + 1)
                cv2.circle(img, (int(ctr[0]), int(ctr[1])), rad, MAGENTA, 4 * t)
            h, w = img.shape[:2]
            start = np.clip(ctr + np.array([-0.25 * w, -0.2 * h]), 20, [w - 20, h - 20])
            vec = start - ctr
            end = ctr + vec / (float(np.linalg.norm(vec)) or 1.0) * rad     # السهم ينتهي عند حافة الدائرة
            cv2.arrowedLine(img, tuple(int(v) for v in start), tuple(int(v) for v in end), MAGENTA, 4 * t, tipLength=0.15)
            cv2.putText(img, label, (int(start[0]), max(30, int(start[1]) - 10)), cv2.FONT_HERSHEY_SIMPLEX,
                        0.9 * t, MAGENTA, 2 * t, cv2.LINE_AA)
        return img

    def _draw_bgr(self, bgr):
        cw, ch = max(1, self.canvas.winfo_width()), max(1, self.canvas.winfo_height())
        h, w = bgr.shape[:2]
        sc = min(cw / w, ch / h)
        small = cv2.resize(bgr, (max(1, int(w * sc)), max(1, int(h * sc))),
                           interpolation=cv2.INTER_AREA if sc < 1 else cv2.INTER_LINEAR)
        self.tkimg = ImageTk.PhotoImage(Image.fromarray(cv2.cvtColor(small, cv2.COLOR_BGR2RGB)))
        self.canvas.create_image(cw // 2, ch // 2, image=self.tkimg)

    def render(self):
        if self.scanner is not None:
            return
        self.canvas.delete("all")
        cw, ch = self.canvas.winfo_width(), self.canvas.winfo_height()
        if not self.results:
            self.canvas.configure(cursor="")
            self.canvas.create_text(cw // 2, ch // 2, fill="#9aa0a6", font=("Tahoma", 14),
                                    text="اضغط على «تحليل صور الأرفف» أو «مسح بالفيديو» للبدء")
            return
        self.canvas.configure(cursor="hand2")
        self._draw_bgr(self.annotate(max(0, self.img_combo.current())))

    # ---------- فتح الصورة في مستعرض الصور الخاص بالكمبيوتر
    def open_in_viewer(self, _e=None):
        if self.scanner is not None or not self.results:
            return
        idx = max(0, self.img_combo.current())
        folder = os.path.join(tempfile.gettempdir(), "library_annotated")
        os.makedirs(folder, exist_ok=True)
        path = os.path.join(folder, f"shelf_{idx + 1}_{int(time.time())}.jpg")
        try:
            save_image(path, self.annotate(idx))       # الصورة بعلاماتها (والكتاب الموضَّح إن وُجد)
            open_with_system(path)
        except Exception as ex:
            messagebox.showerror("فتح الصورة", f"تعذر فتح الصورة:\n{ex}")

    # ---------- المسح بالفيديو / الويب كام
    def ask_video_source(self):
        choice = {"v": None}
        win = tk.Toplevel(self)
        win.title("مصدر الفيديو")
        win.transient(self)
        win.resizable(False, False)
        ttk.Label(win, text="قراءة الأرقام العامة من:", font=("Tahoma", 11, "bold")).pack(padx=30, pady=(18, 10))

        def pick(v):
            choice["v"] = v
            win.destroy()
        ttk.Button(win, text="🎞️ ملف فيديو", command=lambda: pick("file")).pack(fill="x", padx=30, pady=4)
        ttk.Button(win, text="🎥 ويب كام الكمبيوتر (مباشر)", command=lambda: pick("camera")).pack(fill="x", padx=30, pady=(4, 18))
        win.grab_set()
        self.wait_window(win)
        return choice["v"]

    def toggle_video_scan(self):
        if self.scanner is not None:                    # إيقاف
            self.scanner.stop()
            self.video_btn.config(state="disabled")
            self.status.set("جاري إيقاف المسح وتجهيز النتائج ...")
            return
        if self.busy:
            messagebox.showinfo("انتظر", "هناك عملية قيد التنفيذ.")
            return
        if not self._ocr_ok():
            return
        if not self.gn_map:
            self.load_excel(silent=True)
        mode = self.ask_video_source()
        path = None
        if mode == "file":
            path = filedialog.askopenfilename(title="اختيار ملف فيديو", filetypes=[
                ("Video", "*.mp4 *.avi *.mov *.mkv *.wmv *.webm *.m4v"), ("All files", "*.*")])
            if not path:
                return
        elif mode != "camera":
            return
        self.results, self.highlight = [], None
        self.img_combo["values"] = []
        self.img_combo.set("")
        self.tree.delete(*self.tree.get_children())
        self.scanner = VideoScanner(self.gn_map, self.q, mode, path, norm_gn(self.search_var.get()))
        self.busy = True
        self.video_btn.config(text="⏹ إيقاف المسح")
        self.status.set("بدأ المسح — حرّك الكاميرا ببطء على الأرفف (ثانية تقريبًا لكل مجموعة ملصقات).")
        self.scanner.start()
        self._live_tick()

    def _live_tick(self):
        sc = self.scanner
        if sc is None:
            return
        frame = sc.preview
        self.canvas.delete("all")
        if frame is not None:
            self._draw_bgr(frame)
        txt = f"{'ملف فيديو' if sc.mode == 'file' else 'ويب كام'} — أطر معالَجة: {sc.n_proc} — أرقام مقروءة: {len(sc.seen)}"
        if sc.progress:
            txt += f" — {sc.progress}"
        if sc.last_gn:
            txt += f" — آخر رقم: GN:{sc.last_gn}"
        if sc.target_hit:
            txt += f"   ✔ تم العثور على GN:{sc.target}"
        self.canvas.create_text(12, 10, anchor="nw", fill="#ffd54f", font=("Tahoma", 12, "bold"), text=txt)
        if sc.info_text:
            self.canvas.create_text(12, 36, anchor="nw", fill="#ff8a65" if sc.info_warn else "#a5d6a7",
                                    font=("Tahoma", 11, "bold"), text=sc.info_text)
        self.after(40, self._live_tick)

    def _live_refresh(self, new_keys):
        sc = self.scanner
        if sc is None:
            return
        with sc.lock:
            items = [(k, e["book"], e["count"]) for k, e in sc.seen.items()]
        for key, b, cnt in items:
            iid = f"live:{key}"
            info = self.book_info.get(key, {})
            vals = (f"فيديو ×{cnt}", gn_label(key), info.get("title") or "—", info.get("author") or "—",
                    info.get("department") or "—", b["location"] or "—", info.get("shelf") or "—", b["status"],
                    b["shelf"], "ملصق*" if b.get("corrected") else "ملصق", "—")
            if self.tree.exists(iid):
                self.tree.item(iid, values=vals, tags=(b["tag"],))
            else:
                self.tree.insert("", 0, iid=iid, values=vals, tags=(b["tag"],))
        if sc.target_hit and not sc.target_notified:
            sc.target_notified = True
            self.beep()
            self.status.set(f"تم العثور على الكتاب المطلوب GN:{sc.target}!")
        elif new_keys:
            try:
                winsound.Beep(1000, 90) if winsound else self.bell()
            except Exception:
                self.bell()

    def _scan_finished(self, sc):
        if sc is not self.scanner:
            return
        self.scanner = None
        self.busy = False
        self.video_btn.config(text="🎥 مسح بالفيديو / الويب كام", state="normal")
        if sc.error:
            messagebox.showerror("الفيديو", f"{sc.error}\nالتفاصيل في الملف errors.log")
        results = sc.finalize() if sc.seen else []
        self.results, self.highlight = results, None
        self.img_combo["values"] = [f"{i + 1}) {r['name']} — {len(r['books'])} كتاب" for i, r in enumerate(results)]
        if results:
            self.img_combo.current(0)
        self.fill_table()
        msg = f"انتهى المسح: {len(sc.seen)} رقم عام مقروء من {sc.n_proc} إطار."
        if sc.seen:
            try:
                rows = [{"GN": gn_label(k), "location": e["book"]["location"] or "", "الحالة": e["book"]["status"],
                         "عدد المرات": e["count"], "الثانية": round(e["t"], 1)}
                        for k, e in sorted(sc.seen.items(), key=lambda kv: kv[1]["t"])]
                rp = os.path.join(SCANS_DIR, f"video_{time.strftime('%Y%m%d_%H%M%S')}.xlsx")
                pd.DataFrame(rows).to_excel(rp, index=False)
                msg += f" تم حفظ التقرير: {os.path.basename(rp)} (في المجلد scans)"
            except Exception:
                pass
        if sc.target and sc.target in sc.seen:
            for i, r in enumerate(results):
                if any(b["key"] == sc.target for b in r["books"]):
                    self.highlight = (i, sc.target, None)
                    self.img_combo.current(i)
                    break
        self.status.set(msg)
        self.render()


# ======================================================================
#                       الجرد: المستخدمون والنوافذ
# ======================================================================
LOGIN_BG = "#1478c3"
LOGIN_FG = "#d6e9fa"


def log_exception():
    try:
        with open(os.path.join(BASE_DIR, "errors.log"), "a", encoding="utf-8") as fh:
            fh.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n" + traceback.format_exc() + "\n")
    except Exception:
        pass


def _safe(text):
    return re.sub(r"[^\w\-]+", "_", str(text)).strip("_") or "x"


def load_departments():
    deps = list(DEPARTMENTS)
    try:
        if os.path.exists(DEPT_FILE):
            with open(DEPT_FILE, encoding="utf-8-sig") as fh:
                for line in fh:
                    d = line.strip()
                    if d and d.lower() not in [x.lower() for x in deps]:
                        deps.append(d)
    except Exception:
        pass
    return deps


def _hash_password(password, salt):
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, 200_000).hex()


def load_users():
    try:
        with open(USERS_PATH, encoding="utf-8") as fh:
            data = json.load(fh)
        return data if isinstance(data, dict) else {}
    except (FileNotFoundError, ValueError, OSError):
        return {}


def save_users(users):
    tmp = USERS_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(users, fh, ensure_ascii=False, indent=2)
    os.replace(tmp, USERS_PATH)


def add_user(name, password, confirm):
    """يسجّل مستخدمًا جديدًا (كلمة المرور تُحفظ مشفّرة بملح عشوائي). يرفع ValueError برسالة عربية."""
    name = (name or "").strip()
    if not name:
        raise ValueError("اكتب اسم المستخدم.")
    if len(name) > USERNAME_MAX:
        raise ValueError(f"اسم المستخدم لا يزيد عن {USERNAME_MAX} حرفًا.")
    users = load_users()
    if any(n.lower() == name.lower() for n in users):
        raise ValueError("اسم المستخدم مسجّل من قبل، اختر اسمًا آخر.")
    if len(password or "") < PASSWORD_MIN:
        raise ValueError(f"كلمة المرور يجب ألا تقل عن {PASSWORD_MIN} أحرف.")
    if password != confirm:
        raise ValueError("كلمة المرور وتأكيدها غير متطابقتين.")
    salt = os.urandom(16)
    users[name] = {"salt": salt.hex(), "hash": _hash_password(password, salt),
                   "created": time.strftime("%Y-%m-%d %H:%M")}
    save_users(users)


def check_login(name, password):
    rec = load_users().get(name)
    if not rec:
        return False
    try:
        return hmac.compare_digest(rec["hash"], _hash_password(password, bytes.fromhex(rec["salt"])))
    except Exception:
        return False


def _safe_init(init):
    """لو فشل بناء النافذة نغلقها (حتى لا تبقى نافذة فاضية) ثم نرفع الخطأ."""
    def wrapper(self, *a, **k):
        try:
            init(self, *a, **k)
        except Exception:
            try:
                self.destroy()
            except Exception:
                pass
            raise
    wrapper.__name__ = init.__name__
    return wrapper


def _center(win, w, h):
    win.update_idletasks()
    x = max(0, (win.winfo_screenwidth() - w) // 2)
    y = max(0, (win.winfo_screenheight() - h) // 3)
    win.geometry(f"{w}x{h}+{x}+{y}")


def _modal(win):
    try:
        win.update_idletasks()
        win.grab_set()
        win.focus_force()
    except tk.TclError:
        pass


def _backup_excel_once():
    """نسخة احتياطية من GN.xlsx مرة واحدة كل يوم قبل أول تعديل (في مجلد backup)."""
    try:
        os.makedirs(BACKUP_DIR, exist_ok=True)
        bak = os.path.join(BACKUP_DIR, f"GN_backup_{time.strftime('%Y%m%d')}.xlsx")
        if os.path.exists(EXCEL_PATH) and not os.path.exists(bak):
            shutil.copy2(EXCEL_PATH, bak)
    except Exception:
        log_exception()


def write_book_to_excel(key, data, user=None, old_key=None, sheet_name=None, hints=None):
    """يكتب بيانات كتاب في GN.xlsx: لو old_key موجود في الملف يُحدَّث صفه (ويُغيَّر رقمه إن اختلف عن key)، وإلا يُضاف صف جديد.
    لو مُرّر user يُسجَّل تاريخ التعديل في عمود date واسم المستخدم في عمود modified by (يُنشآن لو غير موجودين).
    يرجع (اسم الورقة، رقم الصف، 'update' أو 'append'، ختم التاريخ)."""
    import openpyxl
    if not os.path.exists(EXCEL_PATH):
        wb = openpyxl.Workbook()
        ws = wb.active
        ws.title = "Sheet1"
        ws.append(["GN", "location", "title", "author", "department", "shelf"])
    else:
        _backup_excel_once()
        wb = openpyxl.load_workbook(EXCEL_PATH)
        ws = wb[sheet_name] if sheet_name in wb.sheetnames else wb.worksheets[0]
    headers = {}
    for c in ws[1]:
        if c.value is not None and str(c.value).strip():
            headers[str(c.value).strip().lower()] = c.column
    hints = hints if isinstance(hints, dict) else {}
    find = lambda names, contains=(): find_col(headers, names, contains)
    hint = lambda f: headers.get(str(hints.get(f) or "").strip().lower())      # عمود عرفه البرنامج عند التحميل
    gn_c = find(GN_NAMES)
    if gn_c is None:
        raise ValueError("لم أجد عمود GN في الصف الأول من الورقة.")
    last = [max(headers.values())]

    def ensure(names, new_name, contains=()):
        c = find(names, contains)
        if c is None:
            last[0] += 1
            ws.cell(row=1, column=last[0], value=new_name)
            headers[new_name.lower()] = last[0]
            c = last[0]
        return c
    loc_c, shelf_c, shelf_is_loc = find(LOC_NAMES), find(SHELF_NAMES), False
    if loc_c is None and shelf_c is not None:
        loc_c, shelf_c, shelf_is_loc = shelf_c, None, True       # عمود الرف هو عمود المكان
    elif loc_c is None:
        loc_c = ensure(LOC_NAMES, "location")
    cols = {"location": loc_c}
    for field, names, words in (("title", TITLE_NAMES, TITLE_WORDS), ("author", AUTHOR_NAMES, AUTHOR_WORDS),
                                ("department", DEPT_NAMES, DEPT_WORDS)):
        c = hint(field) or find(names, words)
        if c is None and data.get(field):
            c = ensure(names, field, words)
        if c is not None:
            cols[field] = c
    if not shelf_is_loc:
        c = shelf_c
        if c is None and data.get("shelf"):
            c = ensure(SHELF_NAMES, "shelf")
        if c is not None:
            cols["shelf"] = c
    # الصف: تحديث الصف الموجود أو إضافة صف جديد
    row, action = None, "append"
    if old_key:
        for r in range(2, ws.max_row + 1):
            v = ws.cell(row=r, column=gn_c).value
            if v not in (None, "") and norm_gn(v) == old_key:
                row, action = r, "update"
                break
    if row is None:
        r = ws.max_row
        while r > 1 and ws.cell(row=r, column=gn_c).value in (None, ""):
            r -= 1
        row = r + 1
        prev = ws.cell(row=r, column=gn_c).value if r > 1 else None
    else:
        prev = ws.cell(row=row, column=gn_c).value
    if action == "append" or old_key != key:
        ws.cell(row=row, column=gn_c, value=str(key) if isinstance(prev, str) else int(key))
    for field, col in cols.items():
        ws.cell(row=row, column=col, value=data.get(field, ""))
    stamp = time.strftime("%Y-%m-%d %H:%M")
    if user is not None:
        ws.cell(row=row, column=ensure(DATE_NAMES, "date"), value=stamp)
        ws.cell(row=row, column=ensure(MODBY_NAMES, "modified by"), value=user)
    wb.save(EXCEL_PATH)
    return ws.title, row, action, stamp


def append_book_to_excel(key, data, sheet_name=None, hints=None, user=None):
    """يضيف سجل كتاب جديد في آخر GN.xlsx (اختصار لـ write_book_to_excel). يرجع اسم الورقة."""
    return write_book_to_excel(key, data, user=user, old_key=None, sheet_name=sheet_name, hints=hints)[0]


def apply_book_to_memory(app, key, data, user=None, stamp=None, old_key=None):
    """يحدّث بيانات البرنامج في الذاكرة بعد الحفظ في GN.xlsx (ويحذف الرقم القديم لو تغيّر رقم الكتاب نفسه)."""
    if old_key and old_key != key:
        app.gn_map.pop(old_key, None)
        app.book_info.pop(old_key, None)
        app.dept_map.pop(old_key, None)
    app.gn_map[key] = data["location"]
    info = {k: data.get(k, "") for k in ("title", "author", "department", "location", "shelf")}
    info["date"], info["modified_by"] = stamp or "", user or ""
    app.book_info[key] = info
    if data.get("department"):
        app.dept_map[key] = data["department"]
    else:
        app.dept_map.pop(key, None)


def save_new_book(app, key, data, user=None):
    """يحفظ الكتاب الجديد في GN.xlsx (مع التاريخ واسم المستخدم لو معروف) ثم يحدّث بيانات البرنامج."""
    sheet, _row, _act, stamp = write_book_to_excel(key, data, user=user, sheet_name=getattr(app, "excel_sheet", None),
                                                    hints=getattr(app, "excel_columns", None))
    if not getattr(app, "excel_sheet", None):
        app.excel_sheet = sheet
    apply_book_to_memory(app, key, data, user, stamp if user is not None else "")


def judge_place(current, info):
    """يقارن المكان الحالي (الذي يجرد منه المستخدم) بمكان الكتاب في GN.xlsx. يرجع (الحالة، الوسم)."""
    norm = lambda t: re.sub(r"\s+", "", str(t or "").translate(ARABIC_DIGITS)).lower()
    cur = (current or "").strip()
    if not cur:
        return "جرد يدوي — اكتب المكان الحالي لمعرفة هل الكتاب في مكانه", "manual"
    loc, shelf = (info.get("location") or "").strip(), (info.get("shelf") or "").strip()
    targets = {norm(loc), norm(shelf)} - {""}
    if not targets:
        return "جرد يدوي — مكان الكتاب غير مسجّل في الإكسل", "unsure"
    tokens = {norm(t) for t in re.split(r"[\s\-_/\\،,:;|]+", cur) if t} | {norm(cur)}
    if tokens & targets:
        return "✔ في مكانه الصحيح", "ok"
    return f"✘ في مكان خاطئ (المفروض: {loc or shelf})", "bad"


def collect_inventoried(folder=None):
    """يقرأ كل ملفات Excel في مجلد الجرد (الورقة الأولى فقط) ويرجع:
    (الأرقام المجرودة، أقسام الجرد، الملفات المقروءة، الملفات المتجاهلة [(الاسم، السبب)])."""
    folder = folder or INVENTORY_DIR
    inventoried, depts, read, skipped = set(), set(), [], []
    for f in sorted(os.listdir(folder)):
        if not f.lower().endswith((".xlsx", ".xlsm")) or f.startswith("~$"):
            continue
        try:
            df = pd.read_excel(os.path.join(folder, f), dtype=str, sheet_name=0)
        except Exception as ex:
            skipped.append((f, f"تعذرت قراءته: {str(ex)[:50]}"))
            continue
        cols = {str(c).strip().lower(): c for c in df.columns}
        gn_c = next((cols[n] for n in GN_NAMES if n in cols), None)
        if gn_c is None:
            skipped.append((f, "لا يوجد عمود GN"))
            continue
        for v in df[gn_c].dropna():
            k = norm_gn(v)
            if k and gn_len_ok(k):
                inventoried.add(k)
        if "قسم الجرد" in cols:
            depts.update(str(d).strip() for d in df[cols["قسم الجرد"]].dropna() if str(d).strip())
        read.append(f)
    return inventoried, depts, read, skipped


LOST_COLS = ["GN", "العنوان", "المؤلف", "القسم", "الدولاب (location)", "الرف"]


def compute_lost(book_info, inventoried, dept_filter=None):
    """المقتنيات (من GN.xlsx) التي لم تُجرد. dept_filter: مجموعة أقسام (حروف صغيرة) أو None لكل المقتنيات."""
    rows = []
    for k in sorted(book_info, key=lambda x: int(x) if x.isdigit() else 0):
        info = book_info[k]
        if k in inventoried:
            continue
        if dept_filter is not None and (info.get("department") or "").strip().lower() not in dept_filter:
            continue
        rows.append({"GN": k, "العنوان": info.get("title", ""), "المؤلف": info.get("author", ""),
                     "القسم": info.get("department", ""), "الدولاب (location)": info.get("location", ""),
                     "الرف": info.get("shelf", "")})
    return rows


def write_lost_file(rows, summary, path=None):
    """يكتب lost.xlsx في مسار البرنامج. لو الملف مفتوح يكتب باسم مختلف. يرجع المسار الفعلي."""
    path = path or LOST_PATH
    stamp = os.path.splitext(path)[0] + time.strftime("_%Y%m%d_%H%M%S") + ".xlsx"
    for p in (path, stamp):
        try:
            with pd.ExcelWriter(p) as w:
                pd.DataFrame(rows, columns=LOST_COLS).to_excel(w, sheet_name="الفاقد", index=False)
                pd.DataFrame(summary, columns=["البند", "القيمة"]).to_excel(w, sheet_name="ملخص", index=False)
            return p
        except PermissionError:
            continue
    raise PermissionError("تعذر كتابة ملف الفاقد (الملف مفتوح؟)")


class BookDataDialog(tk.Toplevel):
    """نافذة إدخال بيانات كتاب غير موجود في GN.xlsx. Enter ينقل للحقل التالي، وفي آخر حقل يحفظ."""
    FIELDS = (("title", "العنوان *"), ("author", "المؤلف"), ("department", "القسم"),
              ("location", "الدولاب / مكان الكتاب (location) *"), ("shelf", "الرف"))

    @_safe_init
    def __init__(self, parent, key, dept):
        super().__init__(parent)
        self.title("بيانات كتاب جديد")
        self.configure(bg=LOGIN_BG)
        self.resizable(False, False)
        self.transient(parent)
        self.result = None
        tk.Label(self, text=f"الرقم العام {gn_label(key)} غير موجود في ملف GN.xlsx", bg=LOGIN_BG, fg="white",
                 font=("Tahoma", 12, "bold")).pack(padx=40, pady=(18, 2))
        tk.Label(self, text="من فضلك ادخل بيانات الكتاب", bg=LOGIN_BG, fg=LOGIN_FG,
                 font=("Tahoma", 11)).pack(pady=(0, 6))
        self.entries = {}
        deps = load_departments()
        for name, label in self.FIELDS:
            tk.Label(self, text=label + " /", bg=LOGIN_BG, fg=LOGIN_FG, font=("Tahoma", 10, "bold"),
                     anchor="e").pack(fill="x", padx=50, pady=(8, 1))
            if name == "department":
                e = ttk.Combobox(self, values=deps, font=("Tahoma", 12), justify="right")
                e.set(dept)
            else:
                e = tk.Entry(self, font=("Tahoma", 13), justify="right")
            e.pack(fill="x", padx=50, ipady=3)
            e.bind("<Return>", lambda _ev, n=name: self._next(n))
            self.entries[name] = e
        tk.Label(self, text="Enter: الحقل التالي — Enter في آخر حقل: حفظ", bg=LOGIN_BG, fg=LOGIN_FG,
                 font=("Tahoma", 9)).pack(pady=(10, 0))
        btns = tk.Frame(self, bg=LOGIN_BG)
        btns.pack(pady=14)
        tk.Button(btns, text="حفــظ", width=14, command=self._save, bg="white", relief="flat",
                  font=("Tahoma", 10, "bold")).pack(side="right", padx=12)
        tk.Button(btns, text="إلغــاء", width=14, command=self.destroy, bg="white", relief="flat",
                  font=("Tahoma", 10, "bold")).pack(side="right", padx=12)
        _center(self, 500, 640)
        _modal(self)
        self.entries["title"].focus_set()

    def _next(self, name):
        order = [n for n, _l in self.FIELDS]
        i = order.index(name)
        if i + 1 < len(order):
            self.entries[order[i + 1]].focus_set()
        else:
            self._save()

    def _save(self):
        data = {n: e.get().strip() for n, e in self.entries.items()}
        if not data["title"] or not data["location"]:
            messagebox.showwarning("بيانات الكتاب", "العنوان والدولاب (location) مطلوبان.", parent=self)
            return
        self.result = data
        self.destroy()


class ManualEntryWindow(tk.Toplevel):
    """الجرد اليدوي: اكتب الرقم واضغط Enter فيظهر العنوان والمؤلف والقسم والرف والحالة ثم السطر التالي."""
    COLS = (("gn", "الرقم العام", 95), ("title", "العنوان", 230), ("author", "المؤلف", 125), ("dept", "القسم", 105),
            ("loc", "الدولاب", 65), ("shelf", "الرف", 55), ("status", "الحالة", 215), ("time", "الوقت", 70))
    MSG_COLORS = {"ok": "#2e7d32", "bad": "#c62828", "unsure": "#e65100", "manual": "#1565c0"}

    @_safe_init
    def __init__(self, inv):
        super().__init__(inv)
        self.inv, self.app = inv, inv.app
        self.title(f"الجرد اليدوي — القسم: {inv.dept} — المستخدم: {inv.user}")
        self.geometry("1200x720")
        self.minsize(900, 560)
        self._build()
        self.place.focus_set()

    def _build(self):
        ttk.Label(self, padding=(12, 10), font=("Tahoma", 11, "bold"),
                  text="اكتب الرقم العام ثم اضغط Enter — تظهر بيانات الكتاب وحالته وتنتقل للسطر التالي"
                  ).pack(fill="x")
        pb = ttk.Frame(self, padding=(12, 0, 12, 6))
        pb.pack(fill="x")
        ttk.Label(pb, text=":المكان الحالي (الدولاب / الرف الذي تجرده)", font=("Tahoma", 10, "bold")).pack(side="right", padx=6)
        self.place = tk.Entry(pb, font=("Tahoma", 13), justify="center", width=16)
        self.place.pack(side="right")
        self.place.bind("<Return>", lambda _e: self.entry.focus_set())
        ttk.Label(pb, text="اكتبه مرة واحدة ليُقارَن به مكان كل كتاب، وغيّره عند الانتقال لدولاب آخر",
                  foreground="#555555").pack(side="right", padx=10)

        card = ttk.LabelFrame(self, text="بيانات الكتاب", padding=10)
        card.pack(fill="x", padx=12, pady=(0, 6))
        self.card = {}
        for k, label in (("gn", "الرقم العام"), ("title", "العنوان"), ("author", "المؤلف"), ("dept", "القسم"),
                         ("loc", "الدولاب / المكان"), ("shelf", "الرف")):
            row = ttk.Frame(card)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text=label + ":", width=16, anchor="e", font=("Tahoma", 10, "bold")).pack(side="right")
            v = ttk.Label(row, text="—", anchor="e", font=("Tahoma", 11))
            v.pack(side="right", fill="x", expand=True, padx=8)
            self.card[k] = v
        self.msg = ttk.Label(card, text="", anchor="e", font=("Tahoma", 12, "bold"))
        self.msg.pack(fill="x", pady=(6, 0))

        mid = ttk.Frame(self)
        mid.pack(fill="both", expand=True, padx=12)
        self.tree = ttk.Treeview(mid, columns=[c[0] for c in self.COLS], show="headings", height=9)
        for cid, title, w in self.COLS:
            self.tree.heading(cid, text=title)
            self.tree.column(cid, width=w, anchor="center")
        sb = ttk.Scrollbar(mid, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        for tag, bg in (("ok", "#d9f2d9"), ("bad", "#f8d7da"), ("unsure", "#fff3cd"), ("manual", "#dbeafe")):
            self.tree.tag_configure(tag, **_tag_style(tag, bg))

        bar = ttk.Frame(self, padding=(12, 8))
        bar.pack(fill="x")
        ttk.Button(bar, text="إضافة", command=self._enter).pack(side="left", padx=6)
        ttk.Label(bar, text=":الرقم العام", font=("Tahoma", 11, "bold")).pack(side="right", padx=6)
        self.entry = tk.Entry(bar, font=("Tahoma", 16), justify="center")
        self.entry.pack(side="right", fill="x", expand=True)
        self.entry.bind("<Return>", lambda _e: self._enter())

    def _message(self, text, tag):
        self.msg.config(text=text, foreground=self.MSG_COLORS.get(tag, "#b71c1c"))

    def _show_card(self, key, info):
        vals = {"gn": gn_label(key), "title": info.get("title"), "author": info.get("author"),
                "dept": info.get("department"), "loc": info.get("location"), "shelf": info.get("shelf")}
        for k, lab in self.card.items():
            lab.config(text=vals.get(k) or "—")

    def _row(self, key, info, status, tag):
        vals = (gn_label(key), info.get("title") or "—", info.get("author") or "—", info.get("department") or "—",
                info.get("location") or "—", info.get("shelf") or "—", status, time.strftime("%H:%M:%S"))
        if self.tree.exists(key):
            self.tree.item(key, values=vals, tags=(tag,))
        else:
            self.tree.insert("", "end", iid=key, values=vals, tags=(tag,))
        self.tree.see(key)

    def _ask_new_book(self, key):
        """يطلب بيانات كتاب غير موجود ويحفظها في GN.xlsx (مع إعادة المحاولة لو الملف مفتوح)."""
        dlg = BookDataDialog(self, key, self.inv.dept)
        self.wait_window(dlg)
        data = dlg.result
        if data is None:
            return None
        while True:
            try:
                save_new_book(self.app, key, data, user=self.inv.user)
                return self.app.book_info[key]
            except PermissionError:
                if not messagebox.askretrycancel(
                        "GN.xlsx", "ملف GN.xlsx مفتوح في برنامج آخر (مثل Excel).\n"
                                   "أغلقه ثم اضغط «إعادة المحاولة».", parent=self):
                    return None
            except Exception as ex:
                log_exception()
                messagebox.showerror("GN.xlsx", f"تعذر حفظ بيانات الكتاب في GN.xlsx:\n{ex}", parent=self)
                return None

    def _enter(self):
        raw = self.entry.get().strip()
        self.entry.delete(0, "end")
        self.entry.focus_set()
        if not raw:
            return
        key = norm_gn(raw)
        if not gn_len_ok(key):
            self._message(f"⚠ الرقم يجب أن يكون من {GN_MIN_DIGITS} إلى {GN_MAX_DIGITS} خانات.", "bad")
            return
        new = False
        info = self.app.book_info.get(key)
        if info is None:
            messagebox.showinfo("بيانات الكتاب", "من فضلك ادخل بيانات الكتاب", parent=self)
            info = self._ask_new_book(key)
            if info is None:
                self._message(f"لم يتم جرد {gn_label(key)} (لم تُحفظ بياناته).", "bad")
                self.entry.focus_set()
                return
            new = True
        cur = self.place.get().strip()
        status, tag = judge_place(cur, info)
        if new:
            status += " (كتاب جديد)"
        prev = self.inv.records.get(key)
        if prev is not None and not cur:                    # لا مكان حالي: نُبقي حالته السابقة
            status, tag = prev["status"], prev["tag"]
        self.inv._record(key, status, tag, "يدوي" if (prev is None or cur) else prev["source"], found_at=cur or None)
        self.inv._changed()
        self._show_card(key, info)
        text = status
        if prev is not None:
            text += f"   ⚠ سبق جرده الساعة {prev['time']}"
        self._message(text, tag)
        self._row(key, info, status, tag)
        self.entry.focus_set()


class GateWindow(tk.Toplevel):
    """نافذة الاختيار: تسجيل الدخول / تسجيل مستخدم جديد."""

    @_safe_init
    def __init__(self, app):
        super().__init__(app)
        self.app = app
        self.title("الجرد")
        self.configure(bg=LOGIN_BG)
        self.resizable(False, False)
        self.transient(app)
        tk.Label(self, text="الجرد", bg=LOGIN_BG, fg="white", font=("Tahoma", 18, "bold")).pack(padx=70, pady=(24, 4))
        tk.Label(self, text="اختر من فضلك", bg=LOGIN_BG, fg=LOGIN_FG, font=("Tahoma", 11)).pack(pady=(0, 16))
        for text, cmd in (("🔑  تسجيل الدخول", self.on_login_click), ("➕  تسجيل مستخدم جديد", self.on_register_click)):
            tk.Button(self, text=text, command=cmd, width=26, bg="white", relief="flat", pady=8,
                      font=("Tahoma", 12, "bold")).pack(padx=60, pady=6)
        tk.Button(self, text="إغلاق", command=self.destroy, width=12, bg=LOGIN_BG, fg="white", relief="flat",
                  font=("Tahoma", 10)).pack(pady=(10, 20))
        _center(self, 380, 310)
        _modal(self)

    def on_register_click(self):
        dlg = RegisterDialog(self)
        self.wait_window(dlg)
        _modal(self)

    def on_login_click(self):
        if not load_users():
            messagebox.showinfo("تسجيل الدخول", "لا يوجد مستخدمون مسجّلون بعد.\nسجّل مستخدمًا جديدًا أولًا.", parent=self)
            return
        dlg = LoginDialog(self)
        self.wait_window(dlg)
        if dlg.result:
            user, dept = dlg.result
            self.destroy()
            try:
                InventoryWindow(self.app, user, dept)
            except Exception as ex:
                log_exception()
                messagebox.showerror("الجرد", f"تعذر فتح صفحة الجرد:\n{ex}\nالتفاصيل في الملف errors.log")
        else:
            _modal(self)


class RegisterDialog(tk.Toplevel):
    """تسجيل مستخدم جديد: الاسم + كلمة المرور + تأكيدها."""

    @_safe_init
    def __init__(self, parent):
        super().__init__(parent)
        self.title("تسجيل مستخدم جديد")
        self.configure(bg=LOGIN_BG)
        self.resizable(False, False)
        self.transient(parent)
        self.saved = False
        tk.Label(self, text="تسجيل مستخدم جديد", bg=LOGIN_BG, fg="white", font=("Tahoma", 16, "bold")).pack(padx=60, pady=(20, 6))
        self.e_user = self._field("اسم المستخدم /", "")
        self.e_pw = self._field("كلمة المرور /", "*")
        self.e_pw2 = self._field("تأكيد كلمة المرور /", "*")
        btns = tk.Frame(self, bg=LOGIN_BG)
        btns.pack(pady=22)
        tk.Button(btns, text="حفــظ", width=14, command=self._save, bg="white", relief="flat",
                  font=("Tahoma", 10, "bold")).pack(side="right", padx=12)
        tk.Button(btns, text="إلغــاء", width=14, command=self.destroy, bg="white", relief="flat",
                  font=("Tahoma", 10, "bold")).pack(side="right", padx=12)
        self.bind("<Return>", lambda _e: self._save())
        _center(self, 440, 430)
        _modal(self)
        self.e_user.focus_set()

    def _field(self, text, show):
        tk.Label(self, text=text, bg=LOGIN_BG, fg=LOGIN_FG, font=("Tahoma", 11, "bold"), anchor="e"
                 ).pack(fill="x", padx=60, pady=(10, 2))
        e = tk.Entry(self, font=("Tahoma", 13), justify="center", show=show)
        e.pack(fill="x", padx=60, ipady=4)
        return e

    def _save(self):
        try:
            add_user(self.e_user.get(), self.e_pw.get(), self.e_pw2.get())
        except ValueError as ex:
            messagebox.showwarning("تسجيل مستخدم", str(ex), parent=self)
            return
        except OSError as ex:
            messagebox.showerror("تسجيل مستخدم", f"تعذر حفظ بيانات المستخدم:\n{ex}", parent=self)
            return
        self.saved = True
        messagebox.showinfo("تم", "تم تسجيل المستخدم بنجاح.\nيمكنك الآن تسجيل الدخول.", parent=self)
        self.destroy()


class UsersFileError(Exception):
    """مشكلة في ملف users.xlsx (رسالتها عربية وجاهزة للعرض)."""


def load_xlsx_users(path=None):
    """يقرأ users.xlsx (عمود للاسم وعمود لكلمة المرور) ويرجع {اسم: كلمة مرور}."""
    path = path or USERS_XLSX_PATH
    if not os.path.exists(path):
        raise UsersFileError(f"لم أجد ملف المستخدمين:\n{path}\nأنشئه بعمودين في الصف الأول: username و password")
    try:
        sheets = pd.read_excel(path, dtype=str, sheet_name=None)
    except Exception as ex:
        raise UsersFileError(f"تعذرت قراءة users.xlsx:\n{ex}")
    seen = []
    for name, df in sheets.items():
        cols = {str(c).strip().lower(): c for c in df.columns}
        seen.append(f"{name}: {[str(c) for c in df.columns]}")
        u_c, p_c = find_col(cols, USER_NAMES), find_col(cols, PASS_NAMES)
        if u_c is None or p_c is None:
            continue
        users = {}
        for _, r in df.iterrows():
            if pd.isna(r[u_c]) or pd.isna(r[p_c]):
                continue
            n, p = str(r[u_c]).strip(), str(r[p_c]).strip()
            m = re.fullmatch(r"(\d+)\.0+", p)                   # كلمة مرور رقمية قرأها Excel كرقم عشري
            p = m.group(1) if m else p
            if n and p and n not in users:
                users[n] = p
        if not users:
            raise UsersFileError("ملف users.xlsx لا يحتوي أي مستخدم (اسم + كلمة مرور).")
        return users
    raise UsersFileError("لم أجد عمودي اسم المستخدم وكلمة المرور في users.xlsx (username و password).\n"
                         "الأعمدة الموجودة: " + " | ".join(seen))


def check_xlsx_login(users, name, password):
    expected = users.get(name)
    if expected is None:
        return False
    return hmac.compare_digest(expected.encode("utf-8"), (password or "").strip().encode("utf-8"))


class LoginDialog(tk.Toplevel):
    """نافذة تسجيل الدخول: قائمة المستخدمين + كلمة المرور (نجوم) + (اختياري) قائمة الأقسام."""

    @_safe_init
    def __init__(self, parent, users=None, check=None, ask_dept=True, title="inventouser",
                 heading="تـسـجـيـل الـدخـول للجرد"):
        super().__init__(parent)
        self.title(title)
        self.configure(bg=LOGIN_BG)
        self.resizable(False, False)
        self.transient(parent)
        self.result = None
        self.fails = 0
        self._check = check or check_login
        users = list(users) if users is not None else sorted(load_users().keys(), key=str.lower)

        head = tk.Frame(self, bg=LOGIN_BG)
        head.pack(pady=(18, 4))
        tk.Label(head, text=heading, bg=LOGIN_BG, fg="white", font=("Tahoma", 16, "bold")).pack(side="right", padx=8)
        tk.Label(head, text="👤", bg=LOGIN_BG, font=("Segoe UI Emoji", 24)).pack(side="right")

        self._label("حدد اسم المستخدم /")
        lf = tk.Frame(self, bd=2, relief="sunken")
        lf.pack(fill="x", padx=70)
        self.listbox = tk.Listbox(lf, height=4, font=("Tahoma", 13, "bold"), exportselection=False, activestyle="none")
        sb = tk.Scrollbar(lf, command=self.listbox.yview)
        self.listbox.configure(yscrollcommand=sb.set)
        self.listbox.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        for u in users:
            self.listbox.insert("end", u)
        if users:
            self.listbox.selection_set(0)

        self._label("أدخل كلمة المرور /")
        self.pw = tk.Entry(self, show="*", font=("Tahoma", 13), justify="center")
        self.pw.pack(fill="x", padx=70, ipady=4)

        self.dept = None
        if ask_dept:
            self._label("اختار قسم /")
            self.dept = ttk.Combobox(self, values=load_departments(), state="readonly", font=("Tahoma", 12))
            self.dept.pack(fill="x", padx=70, ipady=2)

        btns = tk.Frame(self, bg=LOGIN_BG)
        btns.pack(pady=22)
        tk.Button(btns, text="دخــول", width=14, command=self._ok, bg="white", relief="flat",
                  font=("Tahoma", 10, "bold")).pack(side="right", padx=14)
        tk.Button(btns, text="خــروج", width=14, command=self.destroy, bg="white", relief="flat",
                  font=("Tahoma", 10, "bold")).pack(side="right", padx=14)
        self.bind("<Return>", lambda _e: self._ok())
        _center(self, 570, 480 if ask_dept else 390)
        _modal(self)
        self.pw.focus_set()

    def _label(self, text):
        tk.Label(self, text=text, bg=LOGIN_BG, fg=LOGIN_FG, font=("Tahoma", 11, "bold"), anchor="e"
                 ).pack(fill="x", padx=70, pady=(12, 2))

    def _ok(self):
        sel = self.listbox.curselection()
        if not sel:
            messagebox.showwarning("تسجيل الدخول", "اختر اسم المستخدم من القائمة.", parent=self)
            return
        user = self.listbox.get(sel[0])
        password = self.pw.get()
        dept = self.dept.get().strip() if self.dept is not None else ""
        if not password:
            messagebox.showwarning("تسجيل الدخول", "اكتب كلمة المرور.", parent=self)
            return
        if self.dept is not None and not dept:
            messagebox.showwarning("تسجيل الدخول", "اختر القسم الذي ستقوم بجرده.", parent=self)
            return
        if not self._check(user, password):
            self.fails += 1
            self.pw.delete(0, "end")
            if self.fails >= 5:
                messagebox.showerror("تسجيل الدخول", "تم تجاوز عدد المحاولات المسموح بها.", parent=self)
                self.destroy()
            else:
                messagebox.showerror("تسجيل الدخول", "كلمة المرور غير صحيحة.", parent=self)
            return
        self.result = (user, dept)
        self.destroy()


class BookEditDialog(tk.Toplevel):
    """نافذة تعديل كل بيانات كتاب (أو إدخال مقتنى جديد): الرقم العام والعنوان والمؤلف والقسم والدولاب والرف.
    تُحفظ في GN.xlsx مع تاريخ التعديل (date) واسم المستخدم (modified by).
    Enter ينقل للحقل التالي، وEnter في آخر حقل يحفظ."""
    FIELDS = (("gn", "الرقم العام (GN) *"), ("title", "العنوان *"), ("author", "المؤلف"), ("department", "القسم"),
              ("location", "الدولاب / مكان الكتاب (location) *"), ("shelf", "الرف (shelf)"))
    DATA_FIELDS = ("title", "author", "department", "location", "shelf")

    @_safe_init
    def __init__(self, parent, app, user, key="", mode="edit", default_dept="", precheck=None):
        super().__init__(parent)
        self.app, self.user, self.mode, self.precheck = app, user, mode, precheck
        self.orig_key, self.default_dept = key, default_dept
        self.result, self.saved_keys, self._loaded_key = None, [], None
        heading = "إدخال مقتنى جديد" if mode == "new" else "تعديل بيانات الكتاب"
        self.title(heading)
        self.resizable(False, False)
        self.transient(parent)
        ttk.Label(self, text=f"{heading}   —   المستخدم: {user}", font=("Tahoma", 12, "bold"),
                  padding=(16, 12)).pack(fill="x")
        self.info = ttk.Label(self, text="", anchor="e", padding=(16, 0), font=("Tahoma", 10, "bold"))
        self.info.pack(fill="x")
        deps = list(load_departments())
        for v in getattr(app, "dept_map", {}).values():
            if v and v.lower() not in [d.lower() for d in deps]:
                deps.append(v)
        self.entries = {}
        for name, label in self.FIELDS:
            ttk.Label(self, text=label + " /", anchor="e", font=("Tahoma", 10, "bold")).pack(fill="x", padx=24, pady=(6, 1))
            if name == "department":
                e = ttk.Combobox(self, values=deps, font=("Tahoma", 12), justify="right")
            else:
                e = tk.Entry(self, font=("Tahoma", 13), justify="right")
            e.pack(fill="x", padx=24, ipady=2)
            e.bind("<Return>", lambda _ev, n=name: self._next(n))
            self.entries[name] = e
        self.entries["gn"].bind("<FocusOut>", lambda _e: self._load_for_key())
        self.rename_var = tk.BooleanVar(value=False)
        if mode == "edit" and key and key in getattr(app, "book_info", {}):
            ttk.Checkbutton(self, variable=self.rename_var, text="غيّر رقم هذا الكتاب نفسه في GN.xlsx (بدل اعتباره كتابًا آخر)"
                            ).pack(fill="x", padx=24, pady=(8, 0))
        ttk.Label(self, text="Enter: الحقل التالي — Enter في آخر حقل: حفظ", foreground="#555555",
                  padding=(16, 6)).pack(fill="x")
        btns = ttk.Frame(self, padding=(16, 4, 16, 14))
        btns.pack(fill="x")
        ttk.Button(btns, text="إلغاء", command=self.destroy).pack(side="left", padx=4)
        if mode == "new":
            ttk.Button(btns, text="حفظ وإضافة آخر", command=lambda: self._save(add_another=True)).pack(side="right", padx=4)
        ttk.Button(btns, text="حفظ", style="Accent.TButton", command=self._save).pack(side="right", padx=4)
        self._set(self.entries["gn"], key)
        self._load_for_key()
        _center(self, 560, 650)
        _modal(self)
        self.entries["gn" if mode == "new" or not key else "title"].focus_set()

    @staticmethod
    def _set(entry, value):
        if isinstance(entry, ttk.Combobox):
            entry.set(value)
        else:
            entry.delete(0, "end")
            entry.insert(0, value)

    def _load_for_key(self):
        """عند تغيير الرقم: لو موجود في GN.xlsx تُحمَّل بياناته للتعديل، وإلا تُفرَّغ الحقول (مقتنى جديد)."""
        key = norm_gn(self.entries["gn"].get())
        if key == self._loaded_key:
            return
        self._loaded_key = key
        if not gn_len_ok(key):
            self.info.config(text=f"الرقم يجب أن يكون من {GN_MIN_DIGITS} إلى {GN_MAX_DIGITS} خانات.", foreground="#b71c1c")
            return
        cur = self.app.book_info.get(key)
        if cur is not None:
            for f in self.DATA_FIELDS:
                self._set(self.entries[f], cur.get(f, "") or "")
            when = f" — آخر تعديل: {cur['date']} بواسطة {cur.get('modified_by') or '—'}" if cur.get("date") else ""
            self.info.config(text=f"✔ {gn_label(key)} موجود في GN.xlsx — يمكنك تعديل بياناته{when}", foreground="#2e7d32")
        else:
            for f in self.DATA_FIELDS:
                self._set(self.entries[f], self.default_dept if f == "department" else "")
            self.info.config(text=f"➕ {gn_label(key)} غير موجود في GN.xlsx — سيُضاف كمقتنى جديد", foreground="#1565c0")

    def _next(self, name):
        order = [n for n, _l in self.FIELDS]
        i = order.index(name)
        if name == "gn":
            self._load_for_key()
        if i + 1 < len(order):
            self.entries[order[i + 1]].focus_set()
        else:
            self._save()

    def _save(self, add_another=False):
        if not self.entries["title"].get().strip() and not self.entries["location"].get().strip():
            self._load_for_key()                               # لم يُكتب شيء بعد: نحمّل بيانات الرقم (لو موجود) ولا نمسح تعديلات المستخدم
        key = norm_gn(self.entries["gn"].get())
        if not gn_len_ok(key):
            messagebox.showwarning("بيانات الكتاب", f"الرقم العام يجب أن يكون من {GN_MIN_DIGITS} إلى {GN_MAX_DIGITS} خانات.", parent=self)
            return
        data = {f: self.entries[f].get().strip() for f in self.DATA_FIELDS}
        if not data["title"] or not data["location"]:
            messagebox.showwarning("بيانات الكتاب", "العنوان والدولاب (location) مطلوبان.", parent=self)
            return
        orig = self.orig_key
        exists = key in self.app.book_info
        rename = bool(self.rename_var.get()) and bool(orig) and orig in self.app.book_info and key != orig and not exists
        if self.precheck is not None and not self.precheck(key):
            return
        if exists and self.mode == "new":
            if not messagebox.askyesno("رقم موجود", f"{gn_label(key)} موجود بالفعل في GN.xlsx.\nسيتم تعديل بياناته. هل تريد المتابعة؟", parent=self):
                return
        old_key = key if exists else (orig if rename else None)
        changed = rename or not exists or any((self.app.book_info[key].get(f) or "") != data[f] for f in self.DATA_FIELDS)
        action, stamp = "none", ""
        if changed:
            while True:
                try:
                    sheet, _row, action, stamp = write_book_to_excel(
                        key, data, user=self.user, old_key=old_key, sheet_name=getattr(self.app, "excel_sheet", None),
                        hints=getattr(self.app, "excel_columns", None))
                    if not getattr(self.app, "excel_sheet", None):
                        self.app.excel_sheet = sheet
                    apply_book_to_memory(self.app, key, data, self.user, stamp, old_key=orig if rename else None)
                    break
                except PermissionError:
                    if not messagebox.askretrycancel("GN.xlsx", "ملف GN.xlsx مفتوح في برنامج آخر (مثل Excel).\n"
                                                                "أغلقه ثم اضغط «إعادة المحاولة».", parent=self):
                        return
                except Exception as ex:
                    log_exception()
                    messagebox.showerror("GN.xlsx", f"تعذر حفظ بيانات الكتاب في GN.xlsx:\n{ex}", parent=self)
                    return
        self.result = {"key": key, "orig": orig, "action": "rename" if (rename and action == "update") else action,
                       "stamp": stamp}
        self.saved_keys.append(key)
        if add_another:
            for f in ("gn",) + self.DATA_FIELDS:
                self._set(self.entries[f], "")
            self._loaded_key = None
            self.info.config(text=f"✔ تم حفظ {gn_label(key)} — أدخل المقتنى التالي", foreground="#2e7d32")
            self.entries["gn"].focus_set()
        else:
            self.destroy()


class InventoryWindow(tk.Toplevel):
    """صفحة الجرد: قراءة الأرقام العامة (صور / فيديو / ويب كام / يدوي) وتسجيلها لقسم ومستخدم."""

    COLS = (("gn", "الرقم العام GN", 110), ("loc", "الدولاب", 90), ("status", "الحالة", 260),
            ("source", "المصدر", 170), ("times", "مرات", 50), ("time", "الوقت", 70))

    @_safe_init
    def __init__(self, app, user, dept):
        super().__init__(app)
        self.app, self.user, self.dept = app, user, dept
        self.title(f"الجرد — القسم: {dept} — المستخدم: {user}")
        self.geometry("1250x760")
        self.minsize(950, 560)
        self.q = queue.Queue()
        self.scanner = None
        self.busy = False
        self._closed = False
        self._manual = None
        self.tkimg = None
        self.records = {}
        self.session_path = os.path.join(INVENTORY_DIR, f"{_safe(dept)}__{_safe(user)}__{time.strftime('%Y%m%d')}.json")
        self._build()
        self._load_session()
        self._update_summary()
        self._placeholder()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        lst = getattr(self.app, "inventory_windows", None)
        if isinstance(lst, list):
            lst.append(self)
        self.after(150, self._poll)
        self.after(60, self._tick)

    # ---------- الواجهة
    def _build(self):
        head = ttk.Frame(self, padding=(10, 8))
        head.pack(fill="x")
        ttk.Label(head, font=("Tahoma", 12, "bold"),
                  text=f"المستخدم: {self.user}     |     القسم: {self.dept}     |     التاريخ: {time.strftime('%Y-%m-%d')}"
                  ).pack(side="right")
        bar = ttk.Frame(self, padding=(10, 0, 10, 6))
        bar.pack(fill="x")
        ttk.Button(bar, text="🖼️ جرد من صور", style="Accent.TButton", command=self.scan_images).pack(side="right", padx=4)
        self.video_btn = ttk.Button(bar, text="🎥 جرد بالفيديو / الويب كام", command=self.toggle_video)
        self.video_btn.pack(side="right", padx=4)
        ttk.Button(bar, text="✍️ جرد يدوي", command=self.open_manual).pack(side="right", padx=4)
        ttk.Button(bar, text="🗑️ حذف المحدد", command=self.delete_selected).pack(side="right", padx=4)
        ttk.Button(bar, text="✏️ تصحيح الرقم / البيانات", command=self.correct_selected).pack(side="right", padx=4)
        ttk.Button(bar, text="💾 تصدير Excel", command=self.export_excel).pack(side="left", padx=4)
        ttk.Button(bar, text="📉 استخراج الفاقد", command=self.export_lost).pack(side="left", padx=4)
        self.summary = ttk.Label(self, text="", padding=(10, 2), font=("Tahoma", 10, "bold"))
        self.summary.pack(fill="x")

        body = ttk.PanedWindow(self, orient="horizontal")
        body.pack(fill="both", expand=True, padx=8, pady=4)
        left = ttk.Frame(body)
        body.add(left, weight=2)
        self.preview = tk.Canvas(left, bg="#202124", highlightthickness=0, width=520, height=400)
        self.preview.pack(fill="both", expand=True)
        right = ttk.Frame(body)
        body.add(right, weight=3)
        self.tree = ttk.Treeview(right, columns=[c[0] for c in self.COLS], show="headings", selectmode="extended")
        for cid, title, w in self.COLS:
            self.tree.heading(cid, text=title)
            self.tree.column(cid, width=w, anchor="center")
        sb = ttk.Scrollbar(right, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        for tag, bg in (("ok", "#d9f2d9"), ("bad", "#f8d7da"), ("unsure", "#fff3cd"),
                        ("unknown", "#e2e3e5"), ("manual", "#dbeafe")):
            self.tree.tag_configure(tag, **_tag_style(tag, bg))
        self.status = tk.StringVar(value="جاهز. اختر طريقة الجرد من الأزرار بالأعلى.")
        ttk.Label(self, textvariable=self.status, relief="sunken", anchor="w", padding=4).pack(fill="x", side="bottom")

    def _placeholder(self):
        self.preview.delete("all")
        self.preview.create_text(20, 20, anchor="nw", fill="#9aa0a6", font=("Tahoma", 12),
                                 text="هنا تظهر الصورة / الفيديو أثناء الجرد")

    def _show(self, bgr, hud=None):
        self.preview.delete("all")
        cw, ch = max(1, self.preview.winfo_width()), max(1, self.preview.winfo_height())
        h, w = bgr.shape[:2]
        sc = min(cw / w, ch / h)
        small = cv2.resize(bgr, (max(1, int(w * sc)), max(1, int(h * sc))),
                           interpolation=cv2.INTER_AREA if sc < 1 else cv2.INTER_LINEAR)
        self.tkimg = ImageTk.PhotoImage(Image.fromarray(cv2.cvtColor(small, cv2.COLOR_BGR2RGB)))
        self.preview.create_image(cw // 2, ch // 2, image=self.tkimg)
        if hud:
            self.preview.create_text(8, 8, anchor="nw", fill="#ffd54f", font=("Tahoma", 11, "bold"), text=hud)

    # ---------- الدورات الخلفية
    def _poll(self):
        if self._closed:
            return
        try:
            while True:
                kind, data = self.q.get_nowait()
                if kind == "progress":
                    self.status.set(data)
                elif kind == "live":
                    self._sync_scanner()
                elif kind == "scan_end":
                    self._scan_end(data)
                elif kind == "done":
                    done, res, err = data
                    self.busy = False
                    self.config(cursor="")
                    if err:
                        messagebox.showerror("خطأ", f"{err}\nالتفاصيل في الملف errors.log", parent=self)
                    else:
                        done(res)
        except queue.Empty:
            pass
        except Exception:
            log_exception()
        finally:
            if not self._closed:
                self.after(150, self._poll)

    def _tick(self):
        if self._closed:
            return
        try:
            sc = self.scanner
            if sc is not None and sc.preview is not None:
                hud = f"{'فيديو' if sc.mode == 'file' else 'ويب كام'} — أرقام: {len(sc.seen)} — أطر: {sc.n_proc}"
                if sc.last_gn:
                    hud += f" — آخر رقم: GN:{sc.last_gn}"
                self._show(sc.preview, hud)
                if sc.info_text:
                    self.preview.create_text(8, 30, anchor="nw", fill="#ff8a65" if sc.info_warn else "#a5d6a7",
                                             font=("Tahoma", 10, "bold"), text=sc.info_text)
        except Exception:
            log_exception()
        finally:
            if not self._closed:
                self.after(60, self._tick)

    def _run_bg(self, fn, done):
        self.busy = True
        self.config(cursor="watch")

        def worker():
            try:
                res, err = fn(lambda m: self.q.put(("progress", m))), None
            except Exception as ex:
                res, err = None, ex
                log_exception()
            self.q.put(("done", (done, res, err)))
        threading.Thread(target=worker, daemon=True).start()

    # ---------- السجل
    def _record(self, key, status, tag, source, times=None, found_at=None):
        now = time.strftime("%H:%M:%S")
        rec = self.records.get(key)
        if rec is None:
            rec = self.records[key] = {"gn": key, "time": now, "times": 0}
        rec.update(location=self.app.gn_map.get(key, ""), status=status, tag=tag, source=source)
        if found_at is not None:
            rec["found_at"] = found_at
        rec["times"] = times if times is not None else rec["times"] + 1
        self._row(key)

    def _row(self, key):
        r = self.records[key]
        vals = (gn_label(key), r.get("location") or "—", r["status"], r["source"], r["times"], r["time"])
        if self.tree.exists(key):
            self.tree.item(key, values=vals, tags=(r["tag"],))
        else:
            self.tree.insert("", 0, iid=key, values=vals, tags=(r["tag"],))

    def _expected(self):
        dm = getattr(self.app, "dept_map", {}) or {}
        d = self.dept.strip().lower()
        return [k for k, v in dm.items() if v.strip().lower() == d]

    def _update_summary(self):
        c = Counter(r["tag"] for r in self.records.values())
        txt = (f"تم جرد: {len(self.records)}   |   في مكانه: {c['ok']}   |   خارج مكانه: {c['bad']}   |   "
               f"غير مؤكد: {c['unsure'] + c['manual']}   |   غير موجود في الإكسل: {c['unknown']}")
        exp = self._expected()
        if exp:
            done = len(set(exp) & set(self.records))
            txt += f"   ||   المتوقع في القسم: {len(exp)}   تم جرده: {done}   متبقي: {len(exp) - done}"
        self.summary.config(text=txt)

    def _save(self):
        if not self.records and not os.path.exists(self.session_path):
            return                                          # لا نُنشئ ملف جلسة فارغًا
        try:
            tmp = self.session_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump({"user": self.user, "dept": self.dept, "date": time.strftime("%Y-%m-%d"),
                           "records": self.records}, fh, ensure_ascii=False, indent=1)
            os.replace(tmp, self.session_path)
        except Exception:
            log_exception()

    def _load_session(self):
        try:
            with open(self.session_path, encoding="utf-8") as fh:
                data = json.load(fh)
            for k, r in data.get("records", {}).items():
                if all(f in r for f in ("status", "tag", "source", "times", "time")):
                    r["location"] = self.app.gn_map.get(k, r.get("location", ""))
                    self.records[k] = r
                    self._row(k)
            if self.records:
                self.status.set(f"تم استرجاع جرد اليوم المحفوظ: {len(self.records)} كتاب.")
        except (FileNotFoundError, ValueError, OSError, AttributeError):
            pass

    def _changed(self):
        self._save()
        self._update_summary()

    # ---------- الجرد من صور
    def scan_images(self):
        if self.busy:
            messagebox.showinfo("انتظر", "هناك عملية قيد التنفيذ.", parent=self)
            return
        if not self.app._ocr_ok(parent=self):
            return
        paths = filedialog.askopenfilenames(parent=self, title="اختيار صور الأرفف",
                                            filetypes=[("Images", " ".join("*" + e for e in IMG_EXT))])
        if not paths:
            return
        if not self.app.gn_map:
            self.app.load_excel(silent=True)
        gn_map, refs = self.app.gn_map, self.app.refs

        def job(progress):
            out = []
            for i, p in enumerate(paths, 1):
                img = read_image(p)
                books, _phi = analyze_image(img, gn_map, refs, lambda m, i=i, p=p: progress(
                    f"[{i}/{len(paths)}] {os.path.basename(p)}: {m}"))
                out.append((os.path.basename(p), img, books))
            return out
        self._run_bg(job, self._images_done)

    def _images_done(self, res):
        n = 0
        for name, _img, books in res:
            for b in books:
                self._record(b["key"], b["status"], b["tag"], f"صورة: {name}")
                n += 1
        if res:
            self._show(draw_books_simple(res[-1][1], res[-1][2]), res[-1][0])
        self._changed()
        self.status.set(f"تمت إضافة {n} قراءة من {len(res)} صورة.")

    # ---------- الجرد بالفيديو / الويب كام
    def _ask_video_source(self):
        choice = {"v": None}
        win = tk.Toplevel(self)
        win.title("مصدر الفيديو")
        win.transient(self)
        win.resizable(False, False)
        ttk.Label(win, text="قراءة الأرقام العامة من:", font=("Tahoma", 11, "bold")).pack(padx=30, pady=(18, 10))

        def pick(v):
            choice["v"] = v
            win.destroy()
        ttk.Button(win, text="🎞️ ملف فيديو", command=lambda: pick("file")).pack(fill="x", padx=30, pady=4)
        ttk.Button(win, text="🎥 ويب كام الكمبيوتر (مباشر)", command=lambda: pick("camera")).pack(fill="x", padx=30, pady=(4, 18))
        _modal(win)
        self.wait_window(win)
        return choice["v"]

    def toggle_video(self):
        if self.scanner is not None:
            self.scanner.stop()
            self.video_btn.config(state="disabled")
            self.status.set("جاري إيقاف المسح ...")
            return
        if self.busy:
            messagebox.showinfo("انتظر", "هناك عملية قيد التنفيذ.", parent=self)
            return
        if not self.app._ocr_ok(parent=self):
            return
        if not self.app.gn_map:
            self.app.load_excel(silent=True)
        mode = self._ask_video_source()
        path = None
        if mode == "file":
            path = filedialog.askopenfilename(parent=self, title="اختيار ملف فيديو", filetypes=[
                ("Video", "*.mp4 *.avi *.mov *.mkv *.wmv *.webm *.m4v"), ("All files", "*.*")])
            if not path:
                return
        elif mode != "camera":
            return
        self.scanner = VideoScanner(self.app.gn_map, self.q, mode, path, "")
        self.busy = True
        self.video_btn.config(text="⏹ إيقاف المسح")
        self.status.set("بدأ المسح — حرّك الكاميرا ببطء على الأرفف.")
        self.scanner.start()

    def _sync_scanner(self):
        sc = self.scanner
        if sc is None:
            return
        src = "فيديو" if sc.mode == "file" else "ويب كام"
        with sc.lock:
            items = [(k, e["book"], e["count"]) for k, e in sc.seen.items()]
        for key, b, cnt in items:
            self._record(key, b["status"], b["tag"], src, times=cnt)
        self._changed()

    def _scan_end(self, sc):
        if sc is not self.scanner:
            return
        self._sync_scanner()
        self.scanner = None
        self.busy = False
        self.video_btn.config(text="🎥 جرد بالفيديو / الويب كام", state="normal")
        if sc.error:
            messagebox.showerror("الفيديو", f"{sc.error}\nالتفاصيل في الملف errors.log", parent=self)
        try:
            res = sc.finalize() if sc.seen else []
            if res:
                self._show(draw_books_simple(res[-1]["img"], res[-1]["books"]), "آخر إطار")
            else:
                self._placeholder()
        except Exception:
            log_exception()
        self.status.set(f"انتهى المسح: {len(sc.seen)} رقم عام من {sc.n_proc} إطار.")

    # ---------- يدوي / حذف / تصدير
    def open_manual(self):
        """يفتح شاشة الجرد اليدوي (أو يُظهرها لو كانت مفتوحة)."""
        try:
            if self._manual is not None and self._manual.winfo_exists():
                self._manual.lift()
                self._manual.focus_force()
                return
        except Exception:
            pass
        if not self.app.gn_map and not os.path.exists(EXCEL_PATH):
            self.app.load_excel(silent=True)
        self._manual = ManualEntryWindow(self)

    def correct_selected(self):
        """✏️ تصحيح رقم/بيانات كتاب في الجرد: بعد تسجيل الدخول (users.xlsx) تُفتح نافذة بكل بياناته (تُحفظ في GN.xlsx)،
        ويُدمج مع الرقم الصحيح لو كان مسجّلًا بالفعل في الجرد."""
        sel = self.tree.selection()
        if not sel or sel[0] not in self.records:
            messagebox.showinfo("تصحيح الرقم", "حدد صفًا من الجدول أولًا.", parent=self)
            return
        old = sel[0]
        user = self.app.authenticate_editor(self)
        if not user:
            return
        dlg = BookEditDialog(self, self.app, user, key=old, mode="edit", default_dept=self.dept)
        self.wait_window(dlg)
        res = dlg.result
        if not res:
            return
        key = res["key"]
        if key == old:                                         # تعديل بيانات فقط: نحدّث الدولاب لو تغيّر
            rec = self.records[old]
            new_loc = self.app.gn_map.get(old, "")
            if new_loc != rec.get("location", ""):
                rec["location"] = new_loc
                rec["status"], rec["tag"] = f"عُدِّل الدولاب إلى {new_loc}", "manual"
            self._row(old)
            self._changed()
            self.status.set(f"تم تعديل بيانات {gn_label(old)}." if res["action"] != "none" else "لا توجد تغييرات.")
            return
        rec = self.records.pop(old)
        self.tree.delete(old)
        if key in self.records:
            if not messagebox.askyesno("دمج", f"{gn_label(key)} مسجّل بالفعل في الجرد.\nهل تريد دمج القراءتين؟", parent=self):
                self.records[old] = rec
                self._row(old)
                return
            self.records[key]["times"] += rec["times"]
            self._row(key)
        else:
            rec["gn"] = key
            if key in self.app.gn_map:
                rec["status"], rec["tag"] = f"صُحِّح الرقم يدويًا (كان {gn_label(old)})", "manual"
            else:
                rec["status"], rec["tag"] = f"غير موجود في ملف الإكسل (صُحِّح من {gn_label(old)})", "unknown"
            rec["location"] = self.app.gn_map.get(key, "")
            self.records[key] = rec
            self._row(key)
        self.tree.selection_set(key)
        self._changed()
        self.status.set(f"تم تصحيح الرقم من {gn_label(old)} إلى {gn_label(key)}.")

    def delete_selected(self):
        sel = self.tree.selection()
        if not sel:
            messagebox.showinfo("حذف", "حدد صفًا أو أكثر من الجدول أولًا.", parent=self)
            return
        if not messagebox.askyesno("حذف", f"حذف {len(sel)} من سجل الجرد؟", parent=self):
            return
        for iid in sel:
            self.records.pop(iid, None)
            self.tree.delete(iid)
        self._changed()

    def _report_rows(self):
        bi = getattr(self.app, "book_info", {}) or {}
        return [{"GN": k, "العنوان": bi.get(k, {}).get("title", ""), "المؤلف": bi.get(k, {}).get("author", ""),
                 "القسم": bi.get(k, {}).get("department", ""), "الدولاب (location)": r.get("location", ""),
                 "الرف": bi.get(k, {}).get("shelf", ""), "المكان الحالي": r.get("found_at", ""),
                 "الحالة": r["status"], "المصدر": r["source"], "عدد المرات": r["times"], "الوقت": r["time"],
                 "المستخدم": self.user, "قسم الجرد": self.dept}
                for k, r in sorted(self.records.items(), key=lambda kv: int(kv[0]) if kv[0].isdigit() else 0)]

    def _write_report(self, path):
        bi = getattr(self.app, "book_info", {}) or {}
        with pd.ExcelWriter(path) as w:
            pd.DataFrame(self._report_rows()).to_excel(w, sheet_name="تم جرده", index=False)
            exp = self._expected()
            if exp:
                miss = [{"GN": k, "العنوان": bi.get(k, {}).get("title", ""),
                         "الدولاب (location)": self.app.gn_map.get(k, "")} for k in exp if k not in self.records]
                pd.DataFrame(miss or [{"GN": "", "العنوان": "", "الدولاب (location)": ""}]).to_excel(
                    w, sheet_name="غير مجرود", index=False)

    def _auto_export(self):
        """تصدير ما تم جرده إلى ملف Excel في مجلد inventory (ملف واحد لكل مستخدم/قسم/يوم يُحدَّث)."""
        if not self.records:
            return None
        name = f"inventory_{_safe(self.dept)}_{_safe(self.user)}_{time.strftime('%Y%m%d')}.xlsx"
        for path in (os.path.join(INVENTORY_DIR, name),
                     os.path.join(INVENTORY_DIR, name[:-5] + time.strftime("_%H%M%S") + ".xlsx")):
            try:
                self._write_report(path)
                try:
                    self.app.status.set(f"تم تصدير الجرد تلقائيًا إلى: {path}")
                except Exception:
                    pass
                return path
            except PermissionError:
                continue                                  # الملف مفتوح في Excel: نجرب اسمًا آخر
            except Exception:
                log_exception()
                return None
        return None

    def export_excel(self):
        if not self.records:
            messagebox.showinfo("تصدير", "لا توجد بيانات للتصدير بعد.", parent=self)
            return
        path = os.path.join(INVENTORY_DIR, f"inventory_{_safe(self.dept)}_{_safe(self.user)}_{time.strftime('%Y%m%d_%H%M%S')}.xlsx")
        try:
            self._write_report(path)
            self.status.set(f"تم حفظ التقرير: {path}")
            if messagebox.askyesno("تم", f"تم حفظ التقرير:\n{path}\n\nفتحه الآن؟", parent=self):
                open_with_system(path)
        except Exception as ex:
            log_exception()
            messagebox.showerror("تصدير", f"تعذر حفظ التقرير:\n{ex}", parent=self)

    def export_lost(self):
        """استخراج الفاقد: كل مقتنيات GN.xlsx التي لم تظهر في أي ملف جرد داخل مجلد inventory -> lost.xlsx."""
        try:
            self._auto_export()                            # ليدخل في الحساب ما جُرد الآن
            inventoried, inv_depts, read, skipped = collect_inventoried()
            if not read:
                messagebox.showinfo("الفاقد", "لا توجد ملفات جرد (Excel) داخل مجلد inventory بعد.", parent=self)
                return
            self.app.load_excel(silent=True)               # أحدث بيانات من GN.xlsx
            if not self.app.book_info:
                messagebox.showwarning("الفاقد", "لا توجد مقتنيات محمّلة من ملف GN.xlsx.", parent=self)
                return
            dept_filter, scope = None, "كل المقتنيات"
            gn_depts = {(i.get("department") or "").strip().lower() for i in self.app.book_info.values()} - {""}
            matched = {d.strip().lower() for d in inv_depts} & gn_depts
            if matched and (gn_depts - matched):
                names = "، ".join(sorted(d for d in inv_depts if d.strip().lower() in matched))
                ans = messagebox.askyesnocancel(
                    "الفاقد", f"تم جرد الأقسام: {names}\n\nنعم = استخراج فاقد هذه الأقسام فقط\n"
                              "لا = مقارنة كل مقتنيات GN.xlsx (فتظهر كتب الأقسام الأخرى كفاقد)", parent=self)
                if ans is None:
                    return
                if ans:
                    dept_filter, scope = matched, "الأقسام: " + names
            rows = compute_lost(self.app.book_info, inventoried, dept_filter)
            compared = len(self.app.book_info) if dept_filter is None else sum(
                1 for i in self.app.book_info.values() if (i.get("department") or "").strip().lower() in dept_filter)
            cols_known = getattr(self.app, "excel_columns", {})
            cols_known = cols_known if isinstance(cols_known, dict) else {}
            dept_col = cols_known.get("department")
            no_dept = sum(1 for r in rows if not r["القسم"])
            summary = [("تاريخ الاستخراج", time.strftime("%Y-%m-%d %H:%M")), ("نطاق المقارنة", scope),
                       ("عمود القسم في GN.xlsx", str(dept_col) if dept_col is not None else "غير موجود"),
                       ("فاقد بدون قسم", no_dept),
                       ("عدد المقتنيات المقارَنة", compared), ("عدد الأرقام المجرودة (كل الملفات)", len(inventoried)),
                       ("عدد الفاقد", len(rows)), ("ملفات الجرد المقروءة", len(read)),
                       ("ملفات متجاهلة", "، ".join(f"{f} ({why})" for f, why in skipped) or "—")]
            path = write_lost_file(rows, summary)
            self.status.set(f"تم استخراج الفاقد: {len(rows)} كتاب — {path}")
            note = f"\n(تم تجاهل {len(skipped)} ملف ليس ملف جرد)" if skipped else ""
            if dept_col is None:
                heads = getattr(self.app, "excel_headers", [])
                heads = heads if isinstance(heads, list) else []
                note += ("\n\n⚠ لم أجد عمود القسم في GN.xlsx فكُتب القسم فارغًا.\nالأعمدة الموجودة: " + "، ".join(heads))
            elif no_dept:
                note += f"\n\n⚠ {no_dept} كتاب فاقد بدون قسم في GN.xlsx."
            if messagebox.askyesno("الفاقد", f"عدد الفاقد: {len(rows)} من {compared} كتاب\n"
                                             f"ملفات الجرد المقروءة: {len(read)}{note}\n\nتم الحفظ في:\n{path}\n\nفتحه الآن؟",
                                   parent=self):
                open_with_system(path)
        except Exception as ex:
            log_exception()
            messagebox.showerror("الفاقد", f"تعذر استخراج الفاقد:\n{ex}", parent=self)

    def _on_close(self):
        if self._closed:
            return
        if self.scanner is not None:
            try:
                self._sync_scanner()
            except Exception:
                log_exception()
            self.scanner.stop()
        self._closed = True
        self._save()
        try:
            self._auto_export()                            # تصدير تلقائي إلى مجلد inventory
        except Exception:
            log_exception()
        lst = getattr(self.app, "inventory_windows", None)
        if isinstance(lst, list) and self in lst:
            lst.remove(self)
        try:
            self.destroy()
        except Exception:
            pass


if __name__ == "__main__":
    App().mainloop()

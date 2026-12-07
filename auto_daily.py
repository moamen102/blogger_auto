#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
auto_daily.py  —  Pinterest -> Blogger -> Amazon affiliate automation
Backgrounds: Pixabay API only (no Pexels), vetted for luxury beauty backdrops.
Pin spec: 1000x1500 (2:3), RGB JPEG, < 20MB.
"""

import os
import re
import csv
import time
import json
import glob
import html
import zlib
import random
import shutil
import logging
import hashlib
import subprocess
from io import BytesIO
from datetime import datetime, timedelta, timezone

import requests
import pandas as pd
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from PIL import Image, ImageDraw, ImageFont, ImageFilter, ImageOps
from rembg import remove, new_session
from google import genai
from google.genai import types
from google.oauth2.credentials import Credentials
from google.auth.transport.requests import Request
from googleapiclient.discovery import build

# ----------------------------------------------------------------------
# إعدادات عامة
# ----------------------------------------------------------------------
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)-7s | %(message)s",
    datefmt="%H:%M:%S",
)
log = logging.getLogger("auto_daily")

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "")
PIXABAY_API_KEY = os.environ.get("PIXABAY_API_KEY", "")
BLOG_ID = os.environ.get("BLOG_ID", "890712200072433150")
GITHUB_REPO = os.environ.get("GITHUB_REPO", "moamen102/blogger_auto")
GITHUB_BRANCH = os.environ.get("GITHUB_BRANCH", "main")

POSTS_PER_DAY = int(os.environ.get("POSTS_PER_DAY", "3"))
DELAY_MINUTES = int(os.environ.get("DELAY_MINUTES", "10"))
DAYS_BETWEEN_STAGES = int(os.environ.get("DAYS_BETWEEN_STAGES", "10"))

# DRY_RUN=1 : ينتج الصور فقط، بدون git push ولا نشر على Blogger
DRY_RUN = os.environ.get("DRY_RUN", "0") == "1"

# عدد تصاميم البن لكل مقال. 1 = آلي بالكامل عبر RSS.
PIN_VARIANTS = max(1, min(3, int(os.environ.get("PIN_VARIANTS", "1"))))
BULK_FILE = "pinterest_bulk.csv"
PIN_DIR = "pins"
BG_CACHE_DIR = ".bgcache"

PIN_W, PIN_H = 1000, 1500          # 2:3 — مقاس البن القياسي
MAX_PIN_BYTES = 20 * 1024 * 1024   # حد بنترست 20MB
TITLE_LIMIT = 100
DESC_LIMIT = 500

BOARDS = {
    "luxury_skincare": "Luxury Skincare Finds",
    "hair_devices": "Hair Tools I Love",
    "lip_care": "Lip Care Favorites",
    "makeup_tools": "Makeup Tools and Brushes",
}

PRODUCT_COLS = [
    "product_name",
    "amazon_link",
    "image_url",
    "image_url_2",
    "image_url_3",
    "features",
    "stage",
    "last_posted",
]

TEXT_MODELS = ["gemini-3-flash-preview", "gemini-2.5-flash"]
VISION_MODELS = ["gemini-3-flash-preview", "gemini-2.5-flash"]

client = genai.Client(api_key=GEMINI_API_KEY)
os.makedirs(PIN_DIR, exist_ok=True)
os.makedirs(BG_CACHE_DIR, exist_ok=True)


def _scopes():
    """يقرأ SCOPES عند الحاجة فقط."""
    raw = os.environ.get("TOKEN_JSON", "").strip()
    if raw:
        try:
            return json.loads(raw).get(
                "scopes", ["https://www.googleapis.com/auth/blogger"]
            )
        except Exception:
            pass
    return ["https://www.googleapis.com/auth/blogger"]


# ----------------------------------------------------------------------
# جلسة HTTP واحدة بإعادة محاولة ذكية لكل الطلبات الخارجية
# ----------------------------------------------------------------------
def _session():
    s = requests.Session()
    retry = Retry(
        total=4,
        backoff_factor=1.2,
        status_forcelist=(408, 429, 500, 502, 503, 504),
        allowed_methods=frozenset(["GET"]),
        raise_on_status=False,
    )
    s.mount("https://", HTTPAdapter(max_retries=retry, pool_maxsize=10))
    s.mount("http://", HTTPAdapter(max_retries=retry, pool_maxsize=10))
    s.headers.update({"User-Agent": "Mozilla/5.0 (compatible; PinBot/2.0)"})
    return s


HTTP = _session()


# ----------------------------------------------------------------------
# الخطوط
# ----------------------------------------------------------------------
HEAD_PATTERNS = [
    "**/Boldonse*.ttf",
    "**/Poppins-ExtraBold.ttf",
    "**/Poppins-Bold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
]
BODY_PATTERNS = [
    "**/Poppins-SemiBold.ttf",
    "**/Poppins-Bold.ttf",
    "**/Poppins*.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
]
_font_cache = {}
_path_cache = {}


def _find(kind):
    if kind in _path_cache:
        return _path_cache[kind]
    pats = HEAD_PATTERNS if kind == "head" else BODY_PATTERNS
    for pat in pats:
        for p in sorted(glob.glob(pat, recursive=True)):
            if os.path.isfile(p) and os.path.getsize(p) > 20000:
                log.info("Font [%s] -> %s", kind, p)
                _path_cache[kind] = p
                return p
    log.warning("no font found for [%s], using Pillow default", kind)
    _path_cache[kind] = None
    return None


def get_font(size=58, kind="body"):
    key = (kind, int(size))
    if key in _font_cache:
        return _font_cache[key]
    path = _find(kind)
    try:
        font = (
            ImageFont.truetype(path, int(size))
            if path
            else ImageFont.load_default(size=int(size))
        )
    except Exception:
        font = ImageFont.load_default(size=int(size))
    _font_cache[key] = font
    return font


def wrap_fit(draw, text, max_w, max_lines=3, start=90, min_size=40,
             kind="head", max_h=275, line_mult=1.22):
    """يقسم النص لأسطر ويصغّر الخط تلقائياً ليناسب العرض والارتفاع معاً."""
    words = str(text).split()
    if not words:
        f = get_font(min_size, kind)
        return [""], f, int(min_size * line_mult)
    best = None
    for size in range(int(start), int(min_size) - 1, -3):
        font = get_font(size, kind)
        lines, cur = [], ""
        for w in words:
            test = f"{cur} {w}".strip()
            if draw.textlength(test, font=font) <= max_w:
                cur = test
            else:
                if cur:
                    lines.append(cur)
                cur = w
        if cur:
            lines.append(cur)
        bbox = draw.textbbox((0, 0), "AG", font=font)
        line_h = max(int((bbox[3] - bbox[1]) * line_mult), int(size * 1.15))
        total_h = line_h * len(lines)
        best = (lines, font, line_h)
        if (
            len(lines) <= max_lines
            and total_h <= max_h
            and all(draw.textlength(l, font=font) <= max_w for l in lines)
        ):
            return lines, font, line_h
    return best


# ----------------------------------------------------------------------
# Git آمن
# ----------------------------------------------------------------------
def _git(*args, quiet=False):
    r = subprocess.run(
        ["git", *args], capture_output=True, text=True, timeout=300
    )
    if r.returncode != 0 and not quiet:
        log.debug("git %s -> %s", " ".join(args), (r.stderr or "").strip()[:300])
    return r.returncode, (r.stdout or "") + (r.stderr or "")


def git_push(paths, message):
    """add + commit + pull --rebase --autostash + push مع إعادة المحاولة."""
    if DRY_RUN:
        log.info("[DRY_RUN] skipping git push: %s", message)
        return True
    paths = [p for p in paths if os.path.exists(p)]
    if not paths:
        return True
    _git("config", "user.email", "action@github.com")
    _git("config", "user.name", "Bot")
    _git("add", "--", *paths)
    if _git("diff", "--cached", "--quiet", quiet=True)[0] == 0:
        log.info("nothing new to commit (%s)", message)
        return True
    _git("commit", "-m", message)
    for attempt in range(1, 4):
        if _git("pull", "--rebase", "--autostash", "origin", GITHUB_BRANCH)[0] == 0:
            if _git("push", "origin", f"HEAD:{GITHUB_BRANCH}")[0] == 0:
                log.info("pushed: %s", message)
                return True
        log.warning("git push attempt %d failed, retrying...", attempt)
        time.sleep(5 * attempt)
    log.error("git push failed after 3 attempts")
    return False


# ----------------------------------------------------------------------
# ملف المنتجات
# ----------------------------------------------------------------------
def load_products():
    df = None
    for enc in ("utf-8-sig", "cp1252", "cp1256", "latin1"):
        try:
            df = pd.read_csv(
                "products.csv", dtype=str, keep_default_na=False, encoding=enc
            )
            break
        except UnicodeDecodeError:
            continue
    if df is None:
        raise RuntimeError("cannot decode products.csv")
    for c in PRODUCT_COLS:
        if c not in df.columns:
            df[c] = ""
    others = [c for c in df.columns if c not in PRODUCT_COLS]
    return df[PRODUCT_COLS + others]


def _stage(v):
    try:
        return int(float(str(v).strip() or 0))
    except Exception:
        return 0


ASIN_RE = re.compile(r"/(?:dp|gp/product|product)/([A-Z0-9]{10})", re.I)


def product_id(link):
    """معرّف ثابت للمنتج: ASIN إن وُجد، وإلا بصمة من الرابط."""
    s = str(link).strip()
    m = ASIN_RE.search(s)
    if m:
        return m.group(1).upper()
    tail = s.rstrip("/").split("/")[-1].split("?")[0]
    clean = re.sub(r"[^A-Za-z0-9]", "", tail)[:20]
    return clean or ("i" + hashlib.md5(s.encode()).hexdigest()[:8])


def save_progress(link, stage, last_posted):
    """يسحب آخر نسخة، يحدّث صف هذا المنتج فقط بحسب رابطه، ثم يرفع الملف."""
    if DRY_RUN:
        log.info("[DRY_RUN] skipping save_progress")
        return
    _git("pull", "--rebase", "--autostash", "origin", GITHUB_BRANCH)
    df = load_products()
    mask = df["amazon_link"].str.strip() == str(link).strip()
    if not mask.any():
        log.warning("product row not found for %s", link)
        return
    df.loc[mask, "stage"] = str(stage)
    df.loc[mask, "last_posted"] = last_posted
    tmp = "products.csv.tmp"
    df.to_csv(tmp, index=False, encoding="utf-8")
    shutil.move(tmp, "products.csv")
    git_push(["products.csv"], f"Update progress: {product_id(link)} -> stage {stage}")


# ----------------------------------------------------------------------
# Blogger
# ----------------------------------------------------------------------
def get_blogger_service():
    creds = None
    scopes = _scopes()
    token_env = os.environ.get("TOKEN_JSON", "").strip()
    if token_env:
        creds = Credentials.from_authorized_user_info(json.loads(token_env), scopes)
    elif os.path.exists("token.json"):
        creds = Credentials.from_authorized_user_file("token.json", scopes)
    if not creds or not creds.valid:
        if creds and creds.expired and creds.refresh_token:
            creds.refresh(Request())
            if not token_env and os.path.exists("token.json"):
                with open("token.json", "w") as fh:
                    fh.write(creds.to_json())
        else:
            raise RuntimeError("TOKEN_JSON invalid or missing!")
    return build("blogger", "v3", credentials=creds, cache_discovery=False)


# ----------------------------------------------------------------------
# JSON من النموذج: تحليل متسامح
# ----------------------------------------------------------------------
def _parse_json(raw):
    txt = re.sub(r"^```(?:json)?|```$", "", str(raw).strip(), flags=re.M).strip()
    try:
        return json.loads(txt)
    except Exception:
        pass
    depth, start = 0, None
    for i, ch in enumerate(txt):
        if ch == "{":
            if depth == 0:
                start = i
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0 and start is not None:
                try:
                    return json.loads(txt[start : i + 1])
                except Exception:
                    start = None
    raise ValueError("model did not return valid JSON")


def _gen(models, contents, want_json=True, tries=2):
    """استدعاء Gemini مع تبديل الموديل وإعادة المحاولة."""
    cfg = (
        types.GenerateContentConfig(response_mime_type="application/json")
        if want_json
        else None
    )
    last = None
    for attempt in range(tries):
        for model in models:
            try:
                r = client.models.generate_content(
                    model=model, contents=contents, config=cfg
                )
                return _parse_json(r.text) if want_json else r.text
            except Exception as e:
                last = e
                log.warning("model %s failed: %s", model, str(e)[:160])
        time.sleep(3 + attempt * 5)
    raise RuntimeError(f"all models failed: {last}")


def safe_get(d, key, default=""):
    v = d.get(key, default)
    if v is None or (isinstance(v, str) and not v.strip()):
        return default
    return v


# ----------------------------------------------------------------------
# المجلس: محتوى موجّه 100% لمتصفحي بنترست
# ----------------------------------------------------------------------
def run_council_and_generate_content(product_name, stage, features=""):
    stage_focus = {
        1: (
            "STAGE 1 (Day 0): PROBLEM-TO-SOLUTION HOOK. "
            "Hit an urgent beauty/hair/skin frustration and position "
            "this product as the effortless at-home fix."
        ),
        2: (
            "STAGE 2 (Day 10): HONEST RESEARCH-BASED BREAKDOWN. "
            "Pros, cons, who it suits, and 'Is it worth the price?' "
            "Written as a research summary, NOT as a first-hand test."
        ),
        3: (
            "STAGE 3 (Day 20): SMART BUYER COMPARISON. "
            "Compare against salon visits or cheaper alternatives "
            "with a scannable HTML comparison table."
        ),
    }
    facts = features.strip() if features and features.strip() else "NONE"
    prompt = (
        "Simulate a closed-door war room council of 8 Pinterest-to-Amazon "
        "Direct-Response Sales Experts. 100% of traffic comes from Pinterest "
        "feeds and Pinterest search. Every word must be engineered to stop "
        "the Pinterest scroll, trigger visual desire, and earn the click to "
        "Amazon.\n"
        f"Product: {product_name}\nPhase: {stage_focus[stage]}\n"
        f"VERIFIED PRODUCT FACTS: {facts}\n"
        "ABSOLUTE TRUTH RULES (violations get the account banned): use ONLY "
        "the verified facts above plus widely known general knowledge of the "
        "product category. NEVER invent specs, ingredients, percentages, "
        "prices, clinical results or awards. NEVER write 'tested', 'I tried', "
        "'we tested', 'my results' or any first-hand experience. NEVER use "
        "star ratings, review counts, 'best seller' or 'rated' claims. "
        "NEVER use medical, anti-aging or before/after claims. If facts are "
        "NONE, keep claims general and benefit-led.\n"
        "Council Roles & Strict Rules:\n"
        "- [Sam - Pinterest Search]: Extracts 1 core 3-5 word phrase that "
        "Pinterest users type into Pinterest search, for alt text and for "
        "the start of the title.\n"
        "- [Devil's Advocate - Trust]: Enforces the truth rules above and "
        "adds 1 honest minor con to build buyer trust.\n"
        "- [Lazy US Pinterest Shopper]: Writes a scroll-stopping title "
        "(max 85 chars: search phrase + curiosity/benefit hook).\n"
        "- [Art Director]: Selects a 2-4 word Pixabay texture/studio query "
        "(e.g. 'cream silk texture', 'beige marble surface', 'soft blush "
        "gradient', 'champagne bokeh'). NEVER query rooms, food, tables, "
        "breakfast, flowers, watches, desks, people or objects.\n"
        "- [Pin Strategist]: Creates exactly "
        f"{PIN_VARIANTS} DIFFERENT pin variants for the same product, each "
        "with a different angle (e.g. problem, desire, smart-buy). Each "
        "variant has: overlay_text (2-4 SHORT punchy words UPPERCASE, max 24 "
        "chars, no punctuation, e.g. 'NO MORE DRY LIPS' or 'GLASS SKIN GLOW'), "
        "micro_benefit (2-4 words UPPERCASE, max 24 chars, concrete benefit, "
        "e.g. '10-HOUR MOISTURE'), "
        "pin_title (max 95 chars, starts with the search phrase), "
        "pin_description (max 450 chars, natural sentences using words "
        "Pinterest users search, NO hashtags, ends with a soft call to "
        "action), bg_query (2-4 words texture/studio query, different per variant).\n"
        "- [Emma & David - Direct-Response Copywriters]: Write a punchy "
        "blog intro (max 300 chars, NO hashtags, strong curiosity gap), "
        "Quick Verdict box, and a 1-line value_anchor (why checking the "
        "Amazon price now is a smart move).\n"
        "- [Lucas - Amazon Conversion Closer]: Writes ultra-scannable, "
        "mobile-first HTML blocks (part1_html: 3 benefit bullets + who needs "
        "it; part2_html: comparison table or 2 quick buyer objection Q&As). "
        "Zero fluff. Inline CSS only, no <script>, no external images.\n"
        "Return ONLY valid JSON with keys: council_summary, bg_query, "
        "pinterest_keyword, pinterest_viral_title, pinterest_hook_description, "
        "value_anchor, quick_verdict_who, quick_verdict_pro, quick_verdict_con, "
        "part1_html, part2_html, overlay_text, micro_benefit, "
        "pin_variants (list), category "
        "(one of: luxury_skincare, hair_devices, lip_care, makeup_tools)."
    )
    data = _gen(TEXT_MODELS, prompt)

    data.setdefault("council_summary", "")
    data["pinterest_keyword"] = safe_get(data, "pinterest_keyword", product_name)
    data["pinterest_viral_title"] = safe_get(
        data, "pinterest_viral_title", product_name
    )
    data["pinterest_hook_description"] = safe_get(
        data,
        "pinterest_hook_description",
        f"A closer look at the {product_name} and who it really suits.",
    )
    data["bg_query"] = safe_get(data, "bg_query", "cream silk texture")
    data["overlay_text"] = safe_get(data, "overlay_text", "WORTH A LOOK")
    data["micro_benefit"] = safe_get(data, "micro_benefit", "")
    data["part1_html"] = safe_get(data, "part1_html", "")
    data["part2_html"] = safe_get(data, "part2_html", "")
    for k in ("value_anchor", "quick_verdict_who", "quick_verdict_pro",
              "quick_verdict_con"):
        data[k] = safe_get(data, k, "")
    cat = str(safe_get(data, "category", "luxury_skincare")).lower().strip()
    data["category"] = cat if cat in BOARDS else "luxury_skincare"
    return data


def _cut(text, limit):
    text = re.sub(r"\s+", " ", str(text)).strip()
    if len(text) <= limit:
        return text
    return text[:limit].rsplit(" ", 1)[0].rstrip(",;:- ")


def build_variants(data, default_query):
    """يجهّز تصاميم البن: نص الصورة + فائدة قصيرة + عنوان + وصف + خلفية."""
    out = []
    for v in (data.get("pin_variants") or [])[:PIN_VARIANTS]:
        if isinstance(v, dict) and v.get("overlay_text"):
            out.append(
                {
                    "overlay": _cut(v["overlay_text"], 28).upper(),
                    "micro": _cut(
                        v.get("micro_benefit") or data.get("micro_benefit", ""), 26
                    ).upper(),
                    "title": _cut(
                        v.get("pin_title") or data["pinterest_viral_title"],
                        TITLE_LIMIT,
                    ),
                    "desc": _cut(
                        v.get("pin_description")
                        or data["pinterest_hook_description"],
                        DESC_LIMIT,
                    ),
                    "query": str(v.get("bg_query") or default_query).strip(),
                }
            )
    if not out:
        out.append(
            {
                "overlay": _cut(data["overlay_text"], 28).upper(),
                "micro": _cut(data.get("micro_benefit", ""), 26).upper(),
                "title": _cut(data["pinterest_viral_title"], TITLE_LIMIT),
                "desc": _cut(data["pinterest_hook_description"], DESC_LIMIT),
                "query": default_query,
            }
        )
    while len(out) < PIN_VARIANTS:
        base = dict(out[0])
        base["query"] = f"{base['query']} texture"
        out.append(base)
    return out[:PIN_VARIANTS]


# ----------------------------------------------------------------------
# صور المنتج
# ----------------------------------------------------------------------
def load_image(url, timeout=25):
    try:
        res = HTTP.get(url, timeout=timeout)
        res.raise_for_status()
        img = Image.open(BytesIO(res.content))
        img.load()
        return img.convert("RGBA")
    except Exception as e:
        log.warning("cannot load image %s: %s", str(url)[:70], str(e)[:120])
        return None


def _jpeg_bytes(img, max_side=768):
    im = img.convert("RGB")
    im.thumbnail((max_side, max_side))
    buf = BytesIO()
    im.save(buf, "JPEG", quality=85)
    return buf.getvalue()


def judge_extra_image(main_img, cand_img):
    """Gemini يقارن الصورة الإضافية بالرئيسية ويقرر صلاحيتها."""
    prompt = (
        "You are a strict e-commerce photo editor. IMAGE 1 is the reference "
        "main photo of a product. IMAGE 2 is a candidate extra photo. "
        "Return ONLY JSON with keys: "
        "same_product (bool: exactly the same product as image 1), "
        "clean_shot (bool: product clearly visible, not heavily cropped, on "
        "a plain or simple background; FALSE for infographics, collages, "
        "text-heavy banners, size charts, lifestyle photos with a person, "
        "hands or face, or multi-product bundles), "
        "different_angle (bool: shows a visibly different angle, side or "
        "view than image 1), "
        "quality (number 0-10: sharpness, lighting, usable for a premium "
        "Pinterest pin), reason (short string)."
    )
    parts = [
        prompt,
        "IMAGE 1 (reference):",
        types.Part.from_bytes(data=_jpeg_bytes(main_img), mime_type="image/jpeg"),
        "IMAGE 2 (candidate):",
        types.Part.from_bytes(data=_jpeg_bytes(cand_img), mime_type="image/jpeg"),
    ]
    try:
        return _gen(VISION_MODELS, parts, tries=1)
    except Exception as e:
        log.warning("vision judging failed: %s", str(e)[:140])
        return None


def select_product_images(row):
    """يرجع (الصورة الرئيسية، [الصور الإضافية المقبولة مرتبة بالجودة])."""
    main_raw = load_image(str(row["image_url"]).strip())
    if main_raw is None:
        raise RuntimeError("main image could not be loaded")
    accepted = []
    for col in ("image_url_2", "image_url_3"):
        url = str(row.get(col, "")).strip()
        if not url.startswith("http"):
            continue
        img = load_image(url)
        if img is None:
            continue
        if min(img.size) < 400:
            log.info("  %s rejected: too small %s", col, img.size)
            continue
        verdict = judge_extra_image(main_raw, img)
        if not verdict:
            continue
        try:
            q = float(verdict.get("quality", 0))
        except Exception:
            q = 0.0
        ok = (
            bool(verdict.get("same_product"))
            and bool(verdict.get("clean_shot"))
            and bool(verdict.get("different_angle"))
            and q >= 6
        )
        log.info(
            "  %s -> %s (quality %.1f): %s",
            col, "ACCEPTED" if ok else "ignored", q,
            str(verdict.get("reason", ""))[:90],
        )
        if ok:
            accepted.append((q, img))
    accepted.sort(key=lambda x: x[0], reverse=True)
    return main_raw, [im for _, im in accepted]


_REMBG = None


def _rembg_session():
    global _REMBG
    if _REMBG is None:
        try:
            _REMBG = new_session(os.environ.get("REMBG_MODEL", "u2net"))
        except Exception as e:
            log.warning("rembg session init failed: %s", str(e)[:120])
            _REMBG = False
    return _REMBG or None


def _alpha_fill_ratio(img):
    hist = img.split()[3].histogram()
    total = sum(hist) or 1
    return sum(hist[21:]) / total


def make_cutout(img, check_fill=False):
    """تفريغ الخلفية وتنعيم الحواف وقصها."""
    try:
        out = remove(img, session=_rembg_session())
    except Exception as e:
        log.warning("rembg failed: %s", str(e)[:120])
        if check_fill:
            return None
        out = img
    out = out.convert("RGBA")
    if check_fill and _alpha_fill_ratio(out) < 0.04:
        log.info("  cutout rejected: almost empty")
        return None
    r, g, b, a = out.split()
    a = a.point(lambda p: 0 if p < 28 else p).filter(ImageFilter.GaussianBlur(0.6))
    out = Image.merge("RGBA", (r, g, b, a))
    bbox = out.getbbox()
    return out.crop(bbox) if bbox else out


def build_cutouts(main_raw, extras_raw):
    main_cut = make_cutout(main_raw)
    cutouts = [main_cut if main_cut is not None else main_raw]
    for e in extras_raw:
        c = make_cutout(e, check_fill=True)
        if c is not None:
            cutouts.append(c)
    return cutouts


def pick_mode(n_extras, stage, variant):
    """single | duo | trio | alt"""
    mode = ["single", "duo", "trio"][(stage - 1 + variant) % 3]
    if mode == "duo" and n_extras < 1:
        mode = "single"
    if mode == "trio":
        mode = "trio" if n_extras >= 2 else ("alt" if n_extras == 1 else "single")
    return mode


def compose_product(cutouts, mode):
    main, extras = cutouts[0], cutouts[1:]
    if mode == "single" or not extras:
        return main
    if mode == "alt":
        return extras[0]
    W, H = 900, 760
    layer = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    lz = Image.Resampling.LANCZOS
    if mode == "duo" or len(extras) == 1:
        sec = ImageOps.contain(extras[0], (400, 520), lz)
        m = ImageOps.contain(main, (560, 740), lz)
        layer.paste(sec, (W - sec.width, H - sec.height), sec)
        layer.paste(m, (0, H - m.height), m)
    else:
        s1 = ImageOps.contain(extras[0], (340, 460), lz)
        s2 = ImageOps.contain(extras[1], (340, 460), lz)
        m = ImageOps.contain(main, (480, 740), lz)
        layer.paste(s1, (0, H - s1.height), s1)
        layer.paste(s2, (W - s2.width, H - s2.height), s2)
        layer.paste(m, ((W - m.width) // 2, H - m.height), m)
    bbox = layer.getbbox()
    return layer.crop(bbox) if bbox else layer


# ======================================================================
# PIXABAY: خلفيات استوديو نظيفة ومفحوصة بصرياً
# ======================================================================
class PixabayClient:
    """بحث Pixabay في فئة الخلفيات فقط مع كاش على القرص واحترام حد المعدل."""

    ENDPOINT = "https://pixabay.com/api/"
    MIN_INTERVAL = 0.7

    def __init__(self, api_key):
        self.key = api_key or ""
        self._last_call = 0.0
        self._results = {}

    @staticmethod
    def _cache_path(url):
        return os.path.join(
            BG_CACHE_DIR, hashlib.md5(url.encode()).hexdigest() + ".jpg"
        )

    def _throttle(self):
        delta = time.time() - self._last_call
        if delta < self.MIN_INTERVAL:
            time.sleep(self.MIN_INTERVAL - delta)
        self._last_call = time.time()

    def search(self, query, per_page=24):
        q = re.sub(r"[^A-Za-z0-9 +-]", " ", str(query)).strip()[:100]
        if not q or not self.key:
            return []
        if q in self._results:
            return self._results[q]
        self._throttle()
        try:
            res = HTTP.get(
                self.ENDPOINT,
                params={
                    "key": self.key,
                    "q": q,
                    "category": "backgrounds",
                    "image_type": "photo",
                    "orientation": "vertical",
                    "min_width": 900,
                    "min_height": 1300,
                    "safesearch": "true",
                    "order": "popular",
                    "per_page": per_page,
                },
                timeout=20,
            )
            if res.status_code == 429:
                log.warning("Pixabay rate limited, cooling down 20s")
                time.sleep(20)
                return []
            res.raise_for_status()
            hits = res.json().get("hits", []) or []
        except Exception as e:
            log.warning("Pixabay search failed (%s): %s", q, str(e)[:140])
            hits = []
        self._results[q] = hits
        return hits

    def download(self, url):
        path = self._cache_path(url)
        if os.path.exists(path) and os.path.getsize(path) > 10000:
            try:
                return Image.open(path).convert("RGB")
            except Exception:
                pass
        try:
            data = HTTP.get(url, timeout=30).content
            img = Image.open(BytesIO(data))
            img.load()
            img = img.convert("RGB")
            img.save(path, "JPEG", quality=88)
            return img
        except Exception as e:
            log.warning("Pixabay download failed: %s", str(e)[:120])
            return None


PIXABAY = PixabayClient(PIXABAY_API_KEY)


def _dominant_color(img, default=(42, 34, 38)):
    """اللون الغالب في المنتج — يُستخدم لتوليد خلفية استوديو متناغمة عند الحاجة."""
    try:
        small = img.convert("RGBA").resize((48, 48))
        getter = getattr(small, "get_flattened_data", small.getdata)
        px = [p for p in getter() if p[3] > 70]
        if not px:
            return default
        r = sum(p[0] for p in px) // len(px)
        g = sum(p[1] for p in px) // len(px)
        b = sum(p[2] for p in px) // len(px)
        return (r, g, b)
    except Exception:
        return default


def _shade(rgb, factor):
    return tuple(max(0, min(255, int(c * factor))) for c in rgb)


def gradient_bg(base_rgb, seed=0):
    """خلفية استوديو متدرجة + هالة ضوئية دافئة متناغمة مع المنتج."""
    top = _shade(base_rgb, 0.42)
    bottom = _shade(base_rgb, 0.16)
    bg = Image.new("RGB", (PIN_W, PIN_H), top)
    d = ImageDraw.Draw(bg)
    for y in range(PIN_H):
        t = y / PIN_H
        d.line(
            [(0, y), (PIN_W, y)],
            fill=tuple(int(top[i] + (bottom[i] - top[i]) * t) for i in range(3)),
        )
    glow = Image.new("L", (PIN_W, PIN_H), 0)
    gd = ImageDraw.Draw(glow)
    cx = 360 + (seed % 3) * 140
    gd.ellipse([cx - 420, 540, cx + 420, 1180], fill=95)
    glow = glow.filter(ImageFilter.GaussianBlur(180))
    light = Image.new("RGB", (PIN_W, PIN_H), _shade(base_rgb, 1.45))
    return Image.composite(light, bg, glow).convert("RGBA")


def _is_clean_backdrop(img):
    """يتأكد بصرياً أن الخلفية خامة نظيفة وليست طعاماً أو ساعات أو أدوات."""
    prompt = (
        "Inspect this candidate background for a luxury beauty Pinterest pin. "
        "Return ONLY JSON: {\"clean\": bool}. "
        "TRUE ONLY if it is a clean minimalist texture, silk/satin fabric, "
        "marble/stone surface, soft light gradient, subtle studio wall, or "
        "abstract bokeh. FALSE if it shows ANY food, drinks, cookies, waffles, "
        "cups, watches, pens, notebooks, bags, people, faces, hands, holiday "
        "items, text, or cluttered objects."
    )
    try:
        res = _gen(
            VISION_MODELS,
            [prompt, types.Part.from_bytes(data=_jpeg_bytes(img, 384), mime_type="image/jpeg")],
            tries=1,
        )
        return bool(res.get("clean"))
    except Exception:
        return False


def fetch_background(query, offset, fallback_rgb, seed=0):
    """يجلب خلفية نظيفة ومفحوصة بصرياً من Pixabay، وإلا يولد خلفية استوديو فاخرة."""
    words = str(query).split()
    attempts = [
        str(query),
        " ".join(words[:2]) if len(words) > 1 else "",
        random.Random(seed).choice([
            "silk fabric texture", "marble stone texture",
            "soft beige gradient", "minimalist pastel bokeh",
        ]),
    ]
    for q in [a for a in attempts if a.strip()]:
        hits = PIXABAY.search(q)
        if not hits:
            continue
        pool = hits[: min(len(hits), 12)]
        picks = [pool[(offset + i) % len(pool)] for i in range(min(4, len(pool)))]
        for h in picks:
            thumb_url = h.get("webformatURL") or h.get("largeImageURL")
            if not thumb_url:
                continue
            th = PIXABAY.download(thumb_url)
            if th is None or not _is_clean_backdrop(th):
                continue
            full = PIXABAY.download(h.get("largeImageURL") or thumb_url)
            if full is None:
                continue
            bg = ImageOps.fit(full, (PIN_W, PIN_H), Image.Resampling.LANCZOS)
            bg = bg.filter(ImageFilter.GaussianBlur(radius=7.0))
            log.info("  background: clean pixabay '%s'", q)
            return bg.convert("RGBA")
    log.info("  background: luxury studio gradient (no clean pixabay hit)")
    return gradient_bg(fallback_rgb, seed)


# ======================================================================
# تصميم البن: 3 قوالب Luxury Beauty تحريرية بلا تداخل
# ======================================================================
THEMES = {
    1: {
        "accent": (228, 188, 120),
        "ink": (255, 255, 255),
        "dark": (24, 20, 22),
        "base": (42, 34, 38),
        "badge": "LUXURY BEAUTY PICK",
        "cta": "SEE WHY IT WORKS",
    },
    2: {
        "accent": (235, 198, 132),
        "ink": (255, 255, 255),
        "dark": (22, 20, 22),
        "base": (48, 38, 42),
        "badge": "HONEST BREAKDOWN",
        "cta": "IS IT WORTH IT",
    },
    3: {
        "accent": (232, 192, 128),
        "ink": (255, 255, 255),
        "dark": (30, 14, 20),
        "base": (68, 24, 40),
        "badge": "SMART BUYER GUIDE",
        "cta": "COMPARE AND SAVE",
    },
}

SITE_TAG = os.environ.get("SITE_TAG", "").strip().upper()


def _scrim(canvas, box, strength):
    x0, y0, x1, y1 = box
    h = y1 - y0
    mask = Image.new("L", (x1 - x0, h), 0)
    md = ImageDraw.Draw(mask)
    for y in range(h):
        t = y / max(h - 1, 1)
        md.line([(0, y), (x1 - x0, y)], fill=int(strength * (1 - t) ** 1.25))
    layer = Image.new("RGBA", (x1 - x0, h), (14, 12, 14, 255))
    layer.putalpha(mask)
    canvas.alpha_composite(layer, (x0, y0))


def _bottom_fade(canvas, start_y, strength=195):
    h = PIN_H - start_y
    mask = Image.new("L", (PIN_W, h), 0)
    md = ImageDraw.Draw(mask)
    for y in range(h):
        md.line([(0, y), (PIN_W, y)], fill=int(strength * (y / max(h - 1, 1)) ** 1.15))
    layer = Image.new("RGBA", (PIN_W, h), (14, 12, 14, 255))
    layer.putalpha(mask)
    canvas.alpha_composite(layer, (0, start_y))


def _pill(draw, cx, cy, text, font, bg, fg, pad=36, h=50, outline=None):
    w = int(draw.textlength(text, font=font)) + pad * 2
    draw.rounded_rectangle(
        [cx - w // 2, cy - h // 2, cx + w // 2, cy + h // 2],
        radius=h // 2, fill=bg, outline=outline, width=2 if outline else 0,
    )
    draw.text((cx, cy), text, font=font, fill=fg, anchor="mm")
    return w


def _draw_headline_box(draw, text, top_y, bottom_y, max_w, color_main,
                       color_last, shadow=False):
    lines, hf, line_h = wrap_fit(
        draw, text, max_w, max_lines=3, start=92, min_size=40,
        max_h=bottom_y - top_y,
    )
    total_h = line_h * len(lines)
    y = top_y + (bottom_y - top_y - total_h) // 2 + line_h // 2
    for i, line in enumerate(lines):
        fill = color_last if (i == len(lines) - 1 and len(lines) > 1) else color_main
        if shadow:
            draw.text((PIN_W // 2 + 2, y + 3), line, font=hf,
                      fill=(0, 0, 0), anchor="mm")
        draw.text((PIN_W // 2, y), line, font=hf, fill=fill, anchor="mm")
        y += line_h


def _ground_shadow(canvas, prod_img, px, py):
    soft = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    silhouette = Image.new("RGBA", prod_img.size, (0, 0, 0, 115))
    soft.paste(silhouette, (px + 8, py + 18), mask=prod_img.split()[3])
    soft = soft.filter(ImageFilter.GaussianBlur(24))

    ellipse = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    ed = ImageDraw.Draw(ellipse)
    cx = px + prod_img.width // 2
    cy = py + prod_img.height - 4
    rw = int(prod_img.width * 0.40)
    ed.ellipse([cx - rw, cy - 26, cx + rw, cy + 26], fill=(0, 0, 0, 100))
    ellipse = ellipse.filter(ImageFilter.GaussianBlur(22))

    canvas.alpha_composite(ellipse)
    canvas.alpha_composite(soft)


def _product_glow(canvas, prod_img, px, py, accent):
    glow = Image.new("L", (PIN_W, PIN_H), 0)
    gd = ImageDraw.Draw(glow)
    cx, cy = px + prod_img.width // 2, py + prod_img.height // 2
    gd.ellipse(
        [cx - prod_img.width // 2 - 50, cy - prod_img.height // 2 - 50,
         cx + prod_img.width // 2 + 50, cy + prod_img.height // 2 + 50],
        fill=75,
    )
    glow = glow.filter(ImageFilter.GaussianBlur(90))
    layer = Image.new("RGBA", (PIN_W, PIN_H), (*accent, 255))
    layer.putalpha(glow)
    canvas.alpha_composite(layer)


def _finalize(canvas, output_path):
    rgb = canvas.convert("RGB")
    for q in (94, 88, 82, 74):
        rgb.save(output_path, "JPEG", quality=q, optimize=True, subsampling=1)
        if os.path.getsize(output_path) <= MAX_PIN_BYTES:
            break
    log.info(
        "  pin saved: %s (%.0f KB)", output_path, os.path.getsize(output_path) / 1024
    )


# ---------------------- القوالب الثلاثة ----------------------
def _tpl_luxe_card(canvas, t, overlay, micro, prod_layer):
    _scrim(canvas, (0, 0, PIN_W, 500), 210)
    _bottom_fade(canvas, 1180, 210)
    draw = ImageDraw.Draw(canvas)

    _pill(draw, PIN_W // 2, 82, t["badge"], get_font(26, "body"),
          t["accent"], t["dark"], h=48)
    _draw_headline_box(draw, overlay, 126, 408, 840, t["ink"], t["accent"], shadow=True)

    # ظل داكن تحت البطاقة العاجية ثم البطاقة نفسها
    card_shadow = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    sd = ImageDraw.Draw(card_shadow)
    sd.rounded_rectangle([84, 438, 916, 1253], radius=44, fill=(0, 0, 0, 95))
    canvas.alpha_composite(card_shadow.filter(ImageFilter.GaussianBlur(22)))

    card = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    cd = ImageDraw.Draw(card)
    cd.rounded_rectangle([84, 430, 916, 1245], radius=44, fill=(252, 249, 244, 248))
    cd.rounded_rectangle([84, 430, 916, 1245], radius=44,
                         outline=(*t["accent"], 220), width=3)
    canvas.alpha_composite(card)

    prod = ImageOps.contain(prod_layer, (680, 620), Image.Resampling.LANCZOS)
    px = (PIN_W - prod.width) // 2
    py = 465 + (645 - prod.height) // 2
    _ground_shadow(canvas, prod, px, py)
    canvas.alpha_composite(prod, (px, py))

    draw = ImageDraw.Draw(canvas)
    if micro:
        draw.line([(260, 1138), (740, 1138)], fill=(225, 215, 200), width=2)
        draw.text((PIN_W // 2, 1188), micro, fill=(48, 38, 34),
                  font=get_font(32, "body"), anchor="mm")

    draw.rounded_rectangle([140, 1295, 860, 1398], radius=52, fill=t["accent"])
    draw.text((PIN_W // 2, 1346), t["cta"], fill=t["dark"],
              font=get_font(38, "body"), anchor="mm")


def _tpl_editorial_split(canvas, t, overlay, micro, prod_layer):
    ivory = (248, 244, 238)
    top = Image.new("RGBA", (PIN_W, 560), (*ivory, 255))
    canvas.alpha_composite(top, (0, 0))
    fade = Image.new("RGBA", (PIN_W, 110), (*ivory, 255))
    fmask = Image.new("L", (PIN_W, 110), 0)
    fd = ImageDraw.Draw(fmask)
    for y in range(110):
        fd.line([(0, y), (PIN_W, y)], fill=int(255 * (1 - y / 109)))
    fade.putalpha(fmask)
    canvas.alpha_composite(fade, (0, 560))
    _bottom_fade(canvas, 1180, 195)

    draw = ImageDraw.Draw(canvas)
    draw.rectangle([0, 0, PIN_W, 12], fill=t["accent"])
    _pill(draw, PIN_W // 2, 74, t["badge"], get_font(25, "body"),
          (234, 224, 210), (54, 42, 36), h=46)
    _draw_headline_box(draw, overlay, 116, 400, 850,
                       (28, 24, 22), (165, 108, 62), shadow=False)

    if micro:
        _pill(draw, PIN_W // 2, 456, micro, get_font(28, "body"),
              (238, 228, 214), (48, 38, 34), pad=34, h=50)

    prod = ImageOps.contain(prod_layer, (740, 640), Image.Resampling.LANCZOS)
    px = (PIN_W - prod.width) // 2
    py = 590 + (660 - prod.height) // 2
    _product_glow(canvas, prod, px, py, t["accent"])
    _ground_shadow(canvas, prod, px, py)
    canvas.alpha_composite(prod, (px, py))

    draw = ImageDraw.Draw(canvas)
    draw.rounded_rectangle([140, 1295, 860, 1398], radius=52, fill=(28, 24, 22))
    draw.text((PIN_W // 2, 1346), t["cta"], fill=ivory,
              font=get_font(38, "body"), anchor="mm")


def _tpl_dark_glam(canvas, t, overlay, micro, prod_layer):
    tint = Image.new("RGBA", (PIN_W, PIN_H), (*t["base"], 135))
    canvas.alpha_composite(tint)
    _scrim(canvas, (0, 0, PIN_W, 520), 195)
    _bottom_fade(canvas, 1150, 215)
    draw = ImageDraw.Draw(canvas)

    _pill(draw, PIN_W // 2, 82, t["badge"], get_font(26, "body"),
          t["accent"], t["dark"], h=48)
    _draw_headline_box(draw, overlay, 124, 404, 840, t["ink"], t["accent"], shadow=True)

    if micro:
        _pill(draw, PIN_W // 2, 460, micro, get_font(28, "body"),
              (20, 18, 20, 215), t["ink"], pad=34, h=50, outline=(*t["accent"], 255))

    prod = ImageOps.contain(prod_layer, (760, 690), Image.Resampling.LANCZOS)
    px = (PIN_W - prod.width) // 2
    py = 540 + (700 - prod.height) // 2
    _product_glow(canvas, prod, px, py, t["accent"])
    _ground_shadow(canvas, prod, px, py)
    canvas.alpha_composite(prod, (px, py))

    draw = ImageDraw.Draw(canvas)
    draw.rounded_rectangle([140, 1295, 860, 1398], radius=52, fill=t["accent"])
    draw.text((PIN_W // 2, 1346), t["cta"], fill=t["dark"],
              font=get_font(38, "body"), anchor="mm")


TEMPLATES = [_tpl_luxe_card, _tpl_editorial_split, _tpl_dark_glam]


def create_pin_image(
    prod_layer, overlay_text, bg_query, output_path,
    stage, variant=0, seed=0, micro_text="",
):
    """ينتج بن 1000x1500 بمظهر تحريري فاخر وتنوع تلقائي بين القوالب."""
    t = THEMES.get(stage, THEMES[1])
    base_rgb = _dominant_color(prod_layer, t["base"])
    canvas = fetch_background(
        bg_query, seed + (stage - 1) + variant, base_rgb, seed
    ).convert("RGBA")

    tpl = TEMPLATES[(seed + stage - 1 + variant) % len(TEMPLATES)]
    tpl(canvas, t, str(overlay_text).upper(), str(micro_text).upper(), prod_layer)

    if SITE_TAG:
        d = ImageDraw.Draw(canvas)
        d.text((PIN_W // 2, 1452), SITE_TAG, fill=(245, 240, 232),
               font=get_font(24, "body"), anchor="mm")

    _finalize(canvas, output_path)
    return output_path


# ----------------------------------------------------------------------
# النشر على Blogger
# ----------------------------------------------------------------------
LABELS = {
    "luxury_skincare": "Luxury-Skincare",
    "hair_devices": "Hair-Tools",
    "lip_care": "Lip-Care",
    "makeup_tools": "Makeup-Tools",
}


def _cta(link, text, bg="#FF9900", fg="#000"):
    return (
        f'<p style="text-align:center;margin:24px 0">'
        f'<a href="{link}" rel="nofollow sponsored noopener" target="_blank" '
        f'style="background:{bg};color:{fg};padding:14px 30px;'
        f'text-decoration:none;font-weight:700;border-radius:8px;'
        f'display:inline-block;font-size:17px">{text}</a></p>'
    )


def publish_to_blogger(service, data, hero, pin_title, pin_desc, link,
                       second_pin=None, product_name=""):
    kw = html.escape(str(data.get("pinterest_keyword", "")), quote=True)
    pin_d = html.escape(pin_desc, quote=True)
    pin_t = html.escape(pin_title, quote=True)
    intro = data["pinterest_hook_description"]
    anchor = data.get("value_anchor") or data.get("quick_verdict_pro", "")
    who = data.get("quick_verdict_who", "")
    pro = data.get("quick_verdict_pro", "")
    con = data.get("quick_verdict_con", "")
    disclosure = "As an Amazon Associate I earn from qualifying purchases."

    hero_block = (
        f'<p style="text-align:center">'
        f'<a href="{link}" rel="nofollow sponsored noopener" target="_blank">'
        f'<img src="{hero}" alt="{kw}" title="{pin_t}" '
        f'width="500" height="750" loading="eager" '
        f'data-pin-media="{hero}" data-pin-title="{pin_t}" '
        f'data-pin-description="{pin_d}" '
        f'style="width:100%;max-width:500px;height:auto;border-radius:12px"/>'
        f'</a></p>'
    )

    save_block = ""
    if second_pin:
        save_block = (
            f'<div style="text-align:center;margin:28px 0">'
            f'<p style="font-weight:700;font-size:16px;margin-bottom:8px">'
            f'Save this for later</p>'
            f'<img src="{second_pin}" alt="{kw}" title="{pin_t}" '
            f'width="420" height="630" loading="lazy" '
            f'data-pin-media="{second_pin}" data-pin-title="{pin_t}" '
            f'data-pin-description="{pin_d}" '
            f'style="width:100%;max-width:420px;height:auto;border-radius:12px"/>'
            f'</div>'
        )

    content = (
        f'<div style="background:#faf7f2;border:1px solid #e6dcc8;'
        f'padding:14px;margin-bottom:16px;border-radius:10px;text-align:center">'
        f'<p style="margin:0 0 10px 0;font-size:15px;color:#222">'
        f'<b>Smart Upgrade:</b> {anchor}</p>'
        f'<a href="{link}" rel="nofollow sponsored noopener" target="_blank" '
        f'style="background:#FF9900;color:#000;padding:12px 28px;'
        f'text-decoration:none;font-weight:bold;border-radius:8px;'
        f'display:inline-block;font-size:16px">'
        f'Check Latest Price on Amazon &rarr;</a>'
        f'<p style="margin:8px 0 0 0;font-size:12px;color:#666">{disclosure}</p>'
        f'</div>'
        f'{hero_block}'
        f'<p style="font-size:17px;line-height:1.7">{intro}</p>'
        f'<div style="background:#faf7f2;border-left:5px solid #c59b27;'
        f'padding:18px;margin:20px 0;border-radius:8px">'
        f'<h3 style="margin-top:0">Quick Verdict</h3>'
        f'<p><b>Best For:</b> {who}</p>'
        f'<p style="color:#1b5e20"><b>Standout Benefit:</b> {pro}</p>'
        f'<p style="color:#8e2424"><b>Worth Knowing (Con):</b> {con}</p></div>'
        f'{data["part1_html"]}'
        f'{_cta(link, "See Availability &amp; Options on Amazon &rarr;")}'
        f'{data["part2_html"]}'
        f'{save_block}'
        f'{_cta(link, "See It on Amazon", bg="#111", fg="#fff")}'
        f'<p style="font-size:11px;color:#777"><i>Affiliate Disclosure: '
        f'As an Amazon Associate, I earn from qualifying purchases '
        f'at no extra cost to you.</i></p>'
    )

    body = {
        "kind": "blogger#post",
        "title": pin_title,
        "content": content,
        "labels": [
            LABELS.get(data["category"], "Luxury-Skincare"),
            "Luxury Beauty",
            "Amazon Finds",
        ],
    }
    last = None
    for attempt in range(3):
        try:
            return (
                service.posts()
                .insert(blogId=BLOG_ID, body=body, isDraft=False)
                .execute()["url"]
            )
        except Exception as e:
            last = e
            log.warning("blogger insert failed (%d/3): %s", attempt + 1, str(e)[:160])
            time.sleep(8 * (attempt + 1))
    raise RuntimeError(f"blogger publish failed: {last}")


def append_bulk_rows(rows):
    """ملف جاهز للرفع الجماعي في بنترست (Settings > Bulk create Pins)."""
    if not rows:
        return
    new_file = not os.path.exists(BULK_FILE)
    with open(BULK_FILE, "a", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        if new_file:
            w.writerow(
                ["Title", "Media URL", "Pinterest board", "Description",
                 "Link", "Publish date", "Keywords"]
            )
        w.writerows(rows)


# ----------------------------------------------------------------------
# التشغيل اليومي
# ----------------------------------------------------------------------
def process_row(service, row, today):
    stage = _stage(row["stage"])
    nxt = stage + 1
    pname = str(row["product_name"]).strip()
    link = str(row["amazon_link"]).strip()
    pid = product_id(link)

    data = run_council_and_generate_content(pname, nxt, row.get("features", ""))
    log.info("Council: %s", str(data.get("council_summary", ""))[:160])
    variants = build_variants(data, data["bg_query"])

    main_raw, extras_raw = select_product_images(row)
    cutouts = build_cutouts(main_raw, extras_raw)
    n_extras = len(cutouts) - 1
    log.info("Usable extra angles: %d | pin variants: %d", n_extras, len(variants))

    seed = zlib.crc32(pid.encode()) % 97
    domain = ".".join(["raw", "githubusercontent", "com"])
    stamp = datetime.now(timezone.utc).strftime("%m%d%H%M")
    files, urls = [], []
    for k, v in enumerate(variants):
        mode = pick_mode(n_extras, nxt, k)
        layer = compose_product(cutouts, mode)
        fname = f"{PIN_DIR}/{pid}_s{nxt}_v{k+1}_{stamp}.jpg"
        log.info("  variant %d: layout=%s | bg='%s'", k + 1, mode, v["query"])
        create_pin_image(
            layer, v["overlay"], v["query"], fname, nxt, k, seed, v.get("micro", "")
        )
        files.append(fname)
        urls.append(f"https://{domain}/{GITHUB_REPO}/{GITHUB_BRANCH}/{fname}")

    if DRY_RUN:
        log.info("[DRY_RUN] generated %s and stopped", files)
        return None

    if not git_push(files, f"Add pin images {pid} s{nxt}"):
        raise RuntimeError("could not push pin images, skipping post")
    time.sleep(4)

    post_url = publish_to_blogger(
        service, data, urls[0], variants[0]["title"], variants[0]["desc"],
        link, second_pin=urls[1] if len(urls) > 1 else None, product_name=pname,
    )
    log.info("Published: %s", post_url)

    board = BOARDS.get(data["category"], BOARDS["luxury_skincare"])
    rows = []
    for k in range(1, len(variants)):
        when = (today + timedelta(days=k)).strftime("%Y-%m-%dT15:00:00")
        rows.append([
            variants[k]["title"], urls[k], board, variants[k]["desc"],
            post_url, when, data.get("pinterest_keyword", ""),
        ])
    append_bulk_rows(rows)
    if rows:
        git_push([BULK_FILE], "Update pinterest bulk file")

    save_progress(link, nxt, today.strftime("%Y-%m-%d"))
    return post_url


def run_daily_schedule():
    service = None if DRY_RUN else get_blogger_service()
    df = load_products()
    today = datetime.now()
    count = 0

    for _, row in df.iterrows():
        if count >= POSTS_PER_DAY:
            break
        stage = _stage(row["stage"])
        if stage >= 3:
            continue
        if not str(row.get("amazon_link", "")).strip():
            continue
        if stage > 0:
            try:
                lp = datetime.strptime(str(row["last_posted"]).strip(), "%Y-%m-%d")
                if (today - lp).days < DAYS_BETWEEN_STAGES:
                    continue
            except Exception:
                pass

        log.info(
            "=== [%d/%d] %s (stage %d -> %d) ===",
            count + 1, POSTS_PER_DAY, row["product_name"], stage, stage + 1,
        )
        try:
            process_row(service, row, today)
            count += 1
            if count < POSTS_PER_DAY and not DRY_RUN:
                wait = DELAY_MINUTES * 60 + random.randint(0, 120)
                log.info("waiting %d s before next post", wait)
                time.sleep(wait)
        except Exception as e:
            log.error("product failed (%s): %s", row["product_name"], str(e)[:220])

    log.info("done. published %d post(s)", count)


if __name__ == "__main__":
    run_daily_schedule()
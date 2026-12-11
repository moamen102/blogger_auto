#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
auto_daily.py  —  Pinterest -> Blogger -> Amazon affiliate automation
Editorial Beauty Pin Engine: Cloudflare Workers AI (Flux) + Pixabay fallback.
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
import base64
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
from PIL import Image, ImageDraw, ImageFont, ImageFilter, ImageOps, ImageEnhance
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
CF_ACCOUNT_ID = os.environ.get("CF_ACCOUNT_ID", "").strip()
CF_API_TOKEN = os.environ.get("CF_API_TOKEN", "").strip()
CF_FLUX_MODEL = os.environ.get(
    "CF_FLUX_MODEL", "@cf/black-forest-labs/flux-2-dev"
).strip()

BLOG_ID = os.environ.get("BLOG_ID", "890712200072433150")
GITHUB_REPO = os.environ.get("GITHUB_REPO", "moamen102/blogger_auto")
GITHUB_BRANCH = os.environ.get("GITHUB_BRANCH", "main")

POSTS_PER_DAY = int(os.environ.get("POSTS_PER_DAY", "3"))
DELAY_MINUTES = int(os.environ.get("DELAY_MINUTES", "10"))
DAYS_BETWEEN_STAGES = int(os.environ.get("DAYS_BETWEEN_STAGES", "10"))

DRY_RUN = os.environ.get("DRY_RUN", "0") == "1"
PIN_VARIANTS = max(1, min(3, int(os.environ.get("PIN_VARIANTS", "1"))))
BULK_FILE = "pinterest_bulk.csv"
PIN_DIR = "pins"
BG_CACHE_DIR = ".bgcache"

PIN_W, PIN_H = 1000, 1500
MAX_PIN_BYTES = 20 * 1024 * 1024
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
# جلسة HTTP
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
# الخطوط (أولوية Poppins التحريري النظيف)
# ----------------------------------------------------------------------
HEAD_PATTERNS = [
    "**/Poppins-Bold.ttf",
    "**/Poppins-SemiBold.ttf",
    "**/Poppins-ExtraBold.ttf",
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


def wrap_fit(draw, text, max_w, max_lines=3, start=66, min_size=26,
             kind="head", max_h=185, line_mult=1.28):
    """يقسم النص لأسطر متوازنة ويصغّر الخط تلقائياً ليناسب العرض والارتفاع."""
    words = str(text).split()
    if not words:
        f = get_font(min_size, kind)
        return [""], f, int(min_size * line_mult)
    best = None
    for size in range(int(start), int(min_size) - 1, -2):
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
        bbox = draw.textbbox((0, 0), "Ag", font=font)
        line_h = max(int((bbox[3] - bbox[1]) * line_mult), int(size * 1.18))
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
    s = str(link).strip()
    m = ASIN_RE.search(s)
    if m:
        return m.group(1).upper()
    tail = s.rstrip("/").split("/")[-1].split("?")[0]
    clean = re.sub(r"[^A-Za-z0-9]", "", tail)[:20]
    return clean or ("i" + hashlib.md5(s.encode()).hexdigest()[:8])


def save_progress(link, stage, last_posted):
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
# JSON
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
# المجلس: توليد نصوص تحريرية مخصصة ومقنعة لكل منتج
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
        "Luxury Beauty Editors & Conversion Copywriters. 100% of traffic comes "
        "from Pinterest feeds and Pinterest search. Every visual headline must "
        "read like a polished Allure/Sephora/Byrdie editorial pin — NEVER like "
        "a generic spam template.\n"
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
        "Pinterest users type into Pinterest search.\n"
        "- [Devil's Advocate - Trust]: Enforces the truth rules above and "
        "adds 1 honest minor con to build buyer trust.\n"
        "- [Lazy US Pinterest Shopper]: Writes a scroll-stopping title "
        "(max 85 chars: search phrase + curiosity/benefit hook).\n"
        "- [Art Director]: Selects a 2-4 word neutral studio scene/texture "
        "query (e.g. 'white marble podium', 'cream linen texture', "
        "'travertine stone surface'). NEVER query bright neon, food, "
        "watches, flowers, people or objects.\n"
        "- [Pin Strategist]: Creates exactly "
        f"{PIN_VARIANTS} DIFFERENT pin variants for the same product. Each "
        "variant has:\n"
        "  * eyebrow (2-3 words UPPERCASE specific to THIS product, e.g. "
        "'SPF 50+ SKINCARE' or 'SHEER LIP CARE', NEVER 'LUXURY BEAUTY PICK'),\n"
        "  * overlay_text (4-6 words in Title Case that naturally wrap into "
        "2 balanced editorial lines, 24-40 chars, specific to THIS product's "
        "unique benefit or intrigue — e.g. '10-Hour Moisture With SPF 50+' or "
        "'Is This Sheer Lip Balm Worth It?'. NEVER write generic clichés like "
        "'Dry Lips Fix' or 'Stop Dry Skin'),\n"
        "  * pin_bullets (list of exactly 3 short concrete highlights from "
        "verified facts, 2-4 words each, max 24 chars, Title Case, e.g. "
        "['Broad-Spectrum SPF 25', 'Deep Moisture Lock', 'Smooth Satin Finish']),\n"
        "  * micro_benefit (2-4 words UPPERCASE, max 24 chars),\n"
        "  * cta_text (3-4 words UPPERCASE varied CTA, e.g. 'READ FULL "
        "BREAKDOWN', 'CHECK PROS AND CONS', 'SEE SHADES AND PRICE'),\n"
        "  * pin_title (max 95 chars, starts with the search phrase),\n"
        "  * pin_description (max 450 chars, natural sentences, NO hashtags),\n"
        "  * bg_query (2-4 words neutral studio surface/texture query).\n"
        "- [Emma & David - Direct-Response Copywriters]: Write a punchy "
        "blog intro (max 300 chars, NO hashtags), Quick Verdict box, and a "
        "1-line value_anchor.\n"
        "- [Lucas - Amazon Conversion Closer]: Writes scannable mobile-first "
        "HTML blocks (part1_html: 3 benefit bullets + who needs it; part2_html: "
        "comparison table or 2 buyer Q&As). Inline CSS only, no <script>.\n"
        "Return ONLY valid JSON with keys: council_summary, bg_query, "
        "pinterest_keyword, pinterest_viral_title, pinterest_hook_description, "
        "value_anchor, quick_verdict_who, quick_verdict_pro, quick_verdict_con, "
        "part1_html, part2_html, eyebrow, overlay_text, micro_benefit, "
        "pin_bullets (list of 3 strings), cta_text, pin_variants (list), "
        "category (one of: luxury_skincare, hair_devices, lip_care, makeup_tools)."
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
    data["bg_query"] = safe_get(data, "bg_query", "cream linen texture")
    data["eyebrow"] = safe_get(data, "eyebrow", "BEAUTY EDIT")
    data["overlay_text"] = safe_get(
        data, "overlay_text", f"A Closer Look at {product_name[:22]}"
    )
    data["micro_benefit"] = safe_get(data, "micro_benefit", "")
    data["cta_text"] = safe_get(data, "cta_text", "READ FULL BREAKDOWN")
    data["pin_bullets"] = data.get("pin_bullets") or []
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


def _clean_bullets(raw_list, fallback_micro=""):
    out = []
    if isinstance(raw_list, list):
        for item in raw_list[:3]:
            s = _cut(str(item), 26)
            if s:
                out.append(s)
    defaults = [
        fallback_micro.title() if fallback_micro else "Daily Beauty Essential",
        "Clean Elevated Formula",
        "Worth Checking Before Buying",
    ]
    while len(out) < 3:
        out.append(_cut(defaults[len(out)], 26))
    return out[:3]


def build_variants(data, default_query):
    out = []
    for v in (data.get("pin_variants") or [])[:PIN_VARIANTS]:
        if isinstance(v, dict) and v.get("overlay_text"):
            micro = _cut(
                v.get("micro_benefit") or data.get("micro_benefit", ""), 26
            ).upper()
            out.append(
                {
                    "eyebrow": _cut(
                        v.get("eyebrow") or data.get("eyebrow", "BEAUTY EDIT"), 24
                    ).upper(),
                    "overlay": _cut(v["overlay_text"], 46),
                    "micro": micro,
                    "bullets": _clean_bullets(
                        v.get("pin_bullets") or data.get("pin_bullets"), micro
                    ),
                    "cta": _cut(
                        v.get("cta_text") or data.get("cta_text", "READ FULL BREAKDOWN"),
                        24,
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
        micro = _cut(data.get("micro_benefit", ""), 26).upper()
        out.append(
            {
                "eyebrow": _cut(data.get("eyebrow", "BEAUTY EDIT"), 24).upper(),
                "overlay": _cut(data["overlay_text"], 46),
                "micro": micro,
                "bullets": _clean_bullets(data.get("pin_bullets"), micro),
                "cta": _cut(data.get("cta_text", "READ FULL BREAKDOWN"), 24).upper(),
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
    """تفريغ الخلفية وتنظيف الشوائب وتنعيم الحواف."""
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
    a = a.point(lambda p: 0 if p < 46 else p).filter(ImageFilter.GaussianBlur(0.5))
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
# 1) CLOUDFLARE WORKERS AI (FLUX) - المحرك الأساسي لخلفيات الاستوديو
# 2) PIXABAY - البديل الاحتياطي التلقائي عند تعذر Flux
# ======================================================================
def _is_clean_backdrop(img):
    """يتحقق من خلو الخلفية من المنتجات الجاهزة أو الأشخاص أو النصوص أو الفوضى."""
    prompt = (
        "Inspect this candidate background for a luxury beauty Pinterest pin. "
        "Return ONLY JSON: {\"clean\": bool}. "
        "TRUE if it is an empty studio backdrop, marble/travertine/linen/plaster "
        "surface, minimal pedestal/podium with soft natural shadows, or calm "
        "architectural light/shadow without clutter. "
        "FALSE if it shows ANY cosmetics bottles, tubes, brushes, watches, food, "
        "drinks, people, faces, hands, text, watermarks, neon colors, or clutter."
    )
    try:
        res = _gen(
            VISION_MODELS,
            [prompt, types.Part.from_bytes(data=_jpeg_bytes(img, 384), mime_type="image/jpeg")],
            tries=1,
        )
        return bool(res.get("clean"))
    except Exception:
        return True  # لا نرفض الصورة إذا تعثّر Vision مؤقتاً


class FluxClient:
    BASE = "https://api.cloudflare.com/client/v4/accounts"

    def __init__(self, account_id, api_token, primary_model):
        self.account_id = account_id or ""
        self.api_token = api_token or ""
        self.primary_model = primary_model or "@cf/black-forest-labs/flux-2-dev"
        self.disabled = False  # يتفعّل فقط إذا انتهت الكوتا أو بيانات الدخول غير صالحة

    def available(self):
        return bool(self.account_id and self.api_token and not self.disabled)

    @staticmethod
    def _build_prompt(query, category, dark_mode=False):
        q = re.sub(r"[^A-Za-z0-9 ,\-]", " ", str(query)).strip() or "warm travertine stone"
        cat_hint = {
            "luxury_skincare": "serene spa marble vanity ambiance",
            "hair_devices": "sleek modern architectural dressing studio ambiance",
            "lip_care": "soft silk and warm stone editorial cosmetic backdrop",
            "makeup_tools": "minimalist atelier dressing table studio backdrop",
        }.get(category, "luxury beauty editorial studio backdrop")

        if dark_mode:
            palette = (
                "moody dark espresso charcoal and warm bronze studio lighting, "
                "subtle champagne rim glow, calm uncluttered dark background"
            )
        else:
            palette = (
                "soft warm ivory cream and beige neutral palette, delicate morning "
                "window sunlight shadow across clean upper wall"
            )

        return (
            f"Photorealistic editorial {cat_hint}, {q}, {palette}, "
            "subtle empty studio surface in lower middle for product placement, "
            "clean open negative space at top for typography, soft depth of field, "
            "8k commercial photography background, strictly empty, no bottles, "
            "no cosmetic containers, no objects, no hands, no people, no text, no logos."
        )

    @staticmethod
    def _cache_path(key_str):
        return os.path.join(
            BG_CACHE_DIR,
            "flux_" + hashlib.md5(key_str.encode()).hexdigest() + ".jpg",
        )

    def _call_model(self, model, prompt, seed):
        url = f"{self.BASE}/{self.account_id}/ai/run/{model}"
        headers = {"Authorization": f"Bearer {self.api_token}"}

        try:
            if "flux-2" in model:
                # FLUX.2 على Cloudflare يتطلب multipart/form-data (بدون تحديد Content-Type يدوياً)
                form_fields = {
                    "prompt": (None, prompt),
                    "steps": (None, "20"),
                    "width": (None, "768"),
                    "height": (None, "1152"),
                    "seed": (None, str((seed % 99991) + 1)),
                }
                res = requests.post(url, headers=headers, files=form_fields, timeout=120)
            elif "lucid-origin" in model:
                res = requests.post(
                    url,
                    headers=headers,
                    json={
                        "prompt": prompt,
                        "width": 768,
                        "height": 1152,
                        "num_steps": 20,
                        "seed": (seed % 99991) + 1,
                    },
                    timeout=90,
                )
            else:
                # FLUX.1 Schnell يقبل JSON فقط ولا يقبل width/height
                res = requests.post(
                    url,
                    headers=headers,
                    json={
                        "prompt": prompt,
                        "steps": 6,
                        "seed": (seed % 99991) + 1,
                    },
                    timeout=75,
                )
        except Exception as e:
            log.warning("Cloudflare request error (%s): %s", model, str(e)[:140])
            return None

        if res.status_code in (401, 403):
            log.error("Cloudflare auth failed (%d) — disabling Flux for this run", res.status_code)
            self.disabled = True
            return None
        if res.status_code == 429:
            log.warning("Cloudflare rate/neuron limit reached (%d) — falling back", res.status_code)
            self.disabled = True
            return None
        if res.status_code >= 400:
            log.warning(
                "Cloudflare %s HTTP %d: %s",
                model, res.status_code, (res.text or "")[:180],
            )
            return None

        ctype = (res.headers.get("content-type") or "").lower()
        try:
            if ctype.startswith("image/"):
                img_bytes = res.content
            else:
                payload = res.json()
                result = payload.get("result") or {}
                b64 = result.get("image") or payload.get("image")
                if not b64:
                    log.warning("Cloudflare %s returned no image field", model)
                    return None
                if "," in b64 and b64.startswith("data:"):
                    b64 = b64.split(",", 1)[1]
                img_bytes = base64.b64decode(b64)

            img = Image.open(BytesIO(img_bytes))
            img.load()
            return img.convert("RGB")
        except Exception as e:
            log.warning("Cloudflare decode failed (%s): %s", model, str(e)[:140])
            return None

    def generate(self, query, category, seed=0, dark_mode=False):
        if not self.available():
            return None

        prompt = self._build_prompt(query, category, dark_mode=dark_mode)
        cache_key = f"{self.primary_model}|{dark_mode}|{seed}|{prompt}"
        cpath = self._cache_path(cache_key)
        if os.path.exists(cpath) and os.path.getsize(cpath) > 15000:
            try:
                cached = Image.open(cpath).convert("RGB")
                log.info("  backdrop: Flux cache hit (%s)", "dark" if dark_mode else "light")
                return ImageOps.fit(cached, (PIN_W, PIN_H), Image.Resampling.LANCZOS).convert("RGBA")
            except Exception:
                pass

        models_to_try = []
        for m in (self.primary_model, "@cf/black-forest-labs/flux-1-schnell"):
            if m and m not in models_to_try:
                models_to_try.append(m)

        for model in models_to_try:
            if self.disabled:
                break
            img = self._call_model(model, prompt, seed)
            if img is None:
                continue
            if not _is_clean_backdrop(img):
                log.info("  Flux %s output had clutter/objects, retrying next model", model)
                continue
            fitted = ImageOps.fit(img, (PIN_W, PIN_H), Image.Resampling.LANCZOS)
            try:
                fitted.save(cpath, "JPEG", quality=92)
            except Exception:
                pass
            log.info("  backdrop: Flux (%s | %s)", model.split("/")[-1], "dark" if dark_mode else "light")
            return fitted.convert("RGBA")

        return None


class PixabayClient:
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


FLUX = FluxClient(CF_ACCOUNT_ID, CF_API_TOKEN, CF_FLUX_MODEL)
PIXABAY = PixabayClient(PIXABAY_API_KEY)


def fetch_pixabay_texture(query, offset, seed=0):
    """البديل الاحتياطي: يجلب ملمساً ناعماً من Pixabay بألوان حية متزنة وطمس لطيف."""
    attempts = [
        str(query),
        random.Random(seed).choice([
            "white marble texture", "cream linen texture",
            "beige plaster background", "soft white stone",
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
            # تعديل تشبع الألوان والطمس ليكون أكثر حيوية وأناقة بدلاً من البهتان (0.18 / 4.5)
            bg = ImageEnhance.Color(bg).enhance(0.55)
            bg = bg.filter(ImageFilter.GaussianBlur(radius=1.5))
            log.info("  backdrop: Pixabay fallback '%s'", q)
            return bg.convert("RGBA")
    log.info("  backdrop: pure studio palette (no Flux/Pixabay hit)")
    return None


def fetch_background(query, offset, seed=0, category="luxury_skincare", dark_mode=False):
    """يحاول توليد خلفية بـ Flux أولاً، وإذا تعطل أو لم يتوفر يرجع تلقائياً لـ Pixabay."""
    flux_img = FLUX.generate(
        query=query, category=category, seed=seed + offset, dark_mode=dark_mode
    )
    if flux_img is not None:
        return ("flux", flux_img)

    if FLUX.available():
        log.info("  Flux failed for query '%s' -> falling back to Pixabay", query)
    else:
        log.info("  Flux unavailable/exhausted -> using Pixabay fallback")

    pix_img = fetch_pixabay_texture(query, offset, seed)
    if pix_img is not None:
        return ("pixabay", pix_img)
    return (None, None)


def _apply_readability_scrim(canvas, color_rgb, top_h=340, bottom_h=430, max_alpha=185):
    """تدرج ناعم في الأعلى والأسفل لضمان وضوح الخط على خلفيات Flux الواقعية."""
    grad = Image.new("L", (1, PIN_H), 0)
    px = grad.load()
    for y in range(top_h):
        ratio = 1.0 - (y / max(top_h, 1))
        px[0, y] = int(max_alpha * (ratio ** 1.35))
    start_bot = PIN_H - bottom_h
    for y in range(start_bot, PIN_H):
        ratio = (y - start_bot) / max(bottom_h, 1)
        px[0, y] = int((max_alpha + 25) * (ratio ** 1.25))

    alpha_mask = grad.resize((PIN_W, PIN_H))
    scrim = Image.new("RGBA", (PIN_W, PIN_H), (*color_rgb, 255))
    scrim.putalpha(alpha_mask)
    canvas.alpha_composite(scrim)


def make_studio_canvas(base_rgb, bg_pack, texture_alpha=115, flux_alpha=245,
                       light_rgb=None, scrim_rgb=None):
    """يبني خلفية الاستوديو: Flux بكامل جماليته + Scrim قراءة، أو Pixabay المحسّنة."""
    source, bg_img = bg_pack if bg_pack else (None, None)
    canvas = Image.new("RGBA", (PIN_W, PIN_H), (*base_rgb, 255))

    if bg_img is not None:
        tex = bg_img.copy()
        if source == "flux":
            # الحفاظ على وضوح وألوان خلفية Flux دون قتلها بالطمس أو سحب اللون
            tex_rgb = ImageEnhance.Color(tex.convert("RGB")).enhance(0.92)
            tex_rgb = ImageEnhance.Contrast(tex_rgb).enhance(0.96)
            tex = tex_rgb.filter(ImageFilter.GaussianBlur(radius=0.4)).convert("RGBA")
            tex.putalpha(flux_alpha)
            canvas.alpha_composite(tex)
            _apply_readability_scrim(canvas, scrim_rgb or base_rgb)
        else:
            tex.putalpha(texture_alpha)
            canvas.alpha_composite(tex)

    if light_rgb and source != "flux":
        glow = Image.new("L", (PIN_W, PIN_H), 0)
        gd = ImageDraw.Draw(glow)
        gd.ellipse([120, 260, 880, 1080], fill=135)
        glow = glow.filter(ImageFilter.GaussianBlur(190))
        spot = Image.new("RGBA", (PIN_W, PIN_H), (*light_rgb, 255))
        spot.putalpha(glow)
        canvas.alpha_composite(spot)
    return canvas


# ======================================================================
# تصميم البن: 3 قوالب تحريرية فاخرة (Editorial Beauty)
# ======================================================================
SITE_TAG = os.environ.get("SITE_TAG", "").strip().upper()


def _draw_tracked(draw, cx, cy, text, font, fill, spacing=5):
    """رسم نص متباعد الأحرف على خط أفقي مضبوط (أسلوب العلامات الفاخرة)."""
    s = str(text)
    if not s:
        return
    widths = [draw.textlength(ch, font=font) for ch in s]
    total_w = sum(widths) + spacing * max(len(s) - 1, 0)
    bbox = draw.textbbox((0, 0), "AG", font=font)
    y = cy - (bbox[1] + bbox[3]) // 2
    x = cx - total_w / 2
    for ch, w in zip(s, widths):
        draw.text((x, y), ch, font=font, fill=fill)
        x += w + spacing


def _draw_headline(draw, text, top_y, bottom_y, max_w, color,
                   max_lines=2, start=62, min_size=34):
    lines, hf, line_h = wrap_fit(
        draw, text, max_w, max_lines=max_lines, start=start, min_size=min_size,
        kind="head", max_h=bottom_y - top_y, line_mult=1.28,
    )
    total_h = line_h * len(lines)
    y = top_y + (bottom_y - top_y - total_h) // 2 + line_h // 2
    for line in lines:
        draw.text((PIN_W // 2, y), line, font=hf, fill=color, anchor="mm")
        y += line_h


def _draw_check_badge(draw, cx, cy, r, bg_color, check_color=(255, 255, 255)):
    draw.ellipse([cx - r, cy - r, cx + r, cy + r], fill=bg_color)
    draw.line(
        [(cx - 7, cy + 1), (cx - 2, cy + 6), (cx + 8, cy - 6)],
        fill=check_color, width=3, joint="curve",
    )


def _ground_shadow(canvas, prod_img, px, py):
    """ظل محيطي ناعم + ظل تلامس واقعي (Contact Shadow) تحت قاعدة المنتج."""
    soft = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    silhouette = Image.new("RGBA", prod_img.size, (0, 0, 0, 78))
    soft.paste(silhouette, (px + 8, py + 16), mask=prod_img.split()[3])
    soft = soft.filter(ImageFilter.GaussianBlur(24))

    ambient = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    ad = ImageDraw.Draw(ambient)
    cx = px + prod_img.width // 2
    cy = py + prod_img.height - 2
    rw = int(prod_img.width * 0.42)
    ad.ellipse([cx - rw, cy - 18, cx + rw, cy + 18], fill=(0, 0, 0, 72))
    ambient = ambient.filter(ImageFilter.GaussianBlur(18))

    contact = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    cd = ImageDraw.Draw(contact)
    cw = max(24, int(prod_img.width * 0.28))
    cd.ellipse([cx - cw, cy - 6, cx + cw, cy + 7], fill=(0, 0, 0, 125))
    contact = contact.filter(ImageFilter.GaussianBlur(6))

    canvas.alpha_composite(ambient)
    canvas.alpha_composite(soft)
    canvas.alpha_composite(contact)


def _fit_inline_strip(draw, items, max_w, start_size=24, min_size=17):
    txt = "   |   ".join([str(i).strip() for i in items if str(i).strip()])
    for sz in range(start_size, min_size - 1, -1):
        f = get_font(sz, "body")
        if draw.textlength(txt, font=f) <= max_w:
            return txt, f
    return _cut(txt, 58), get_font(min_size, "body")


def _finalize(canvas, output_path):
    rgb = canvas.convert("RGB")
    for q in (94, 88, 82, 74):
        rgb.save(output_path, "JPEG", quality=q, optimize=True, subsampling=1)
        if os.path.getsize(output_path) <= MAX_PIN_BYTES:
            break
    log.info(
        "  pin saved: %s (%.0f KB)", output_path, os.path.getsize(output_path) / 1024
    )


# ---------------------- القالب 1: القوس المعماري الفاخر ----------------------
def _tpl_arch_editorial(bg_pack, v, prod_layer):
    ivory = (246, 241, 234)
    arch_fill = (236, 227, 214)
    espresso = (32, 26, 24)
    bronze = (154, 114, 76)
    gold_line = (208, 184, 152)
    source = bg_pack[0] if bg_pack else None

    canvas = make_studio_canvas(
        ivory, bg_pack, texture_alpha=110, flux_alpha=245,
        light_rgb=(255, 252, 248), scrim_rgb=ivory,
    )
    draw = ImageDraw.Draw(canvas)

    draw.rectangle([0, 0, PIN_W, 8], fill=bronze)
    _draw_tracked(draw, PIN_W // 2, 70, v["eyebrow"], get_font(22, "body"), bronze, spacing=5)
    _draw_headline(draw, v["overlay"], 108, 292, 840, espresso, max_lines=2, start=60, min_size=34)

    # مع خلفية Flux الواقعية نجعل القوس إطاراً معمارياً شفافاً لا يحجب المنصة
    if source == "flux":
        draw.arc([110, 325, 890, 1105], 180, 360, fill=gold_line, width=3)
        draw.line([(110, 715), (110, 1170), (890, 1170), (890, 715)], fill=gold_line, width=3)
    else:
        draw.pieslice([110, 325, 890, 1105], 180, 360, fill=arch_fill)
        draw.rectangle([110, 715, 890, 1170], fill=arch_fill)
        draw.arc([110, 325, 890, 1105], 180, 360, fill=gold_line, width=2)
        draw.line([(110, 715), (110, 1170), (890, 1170), (890, 715)], fill=gold_line, width=2)

    prod = ImageOps.contain(prod_layer, (600, 610), Image.Resampling.LANCZOS)
    px = (PIN_W - prod.width) // 2
    py = 395 + (640 - prod.height) // 2
    _ground_shadow(canvas, prod, px, py)
    canvas.alpha_composite(prod, (px, py))

    draw = ImageDraw.Draw(canvas)
    draw.line([(230, 1068), (770, 1068)], fill=(212, 194, 170), width=2)
    strip_txt, strip_f = _fit_inline_strip(draw, v["bullets"], 720, start_size=23, min_size=17)
    draw.text((PIN_W // 2, 1118), strip_txt, font=strip_f, fill=(52, 40, 34), anchor="mm")

    draw.rounded_rectangle([200, 1242, 800, 1340], radius=10, fill=espresso)
    _draw_tracked(draw, PIN_W // 2, 1291, v["cta"], get_font(24, "body"), ivory, spacing=4)
    return canvas


# ---------------------- القالب 2: قائمة المزايا الجانبية ----------------------
def _tpl_feature_checklist(bg_pack, v, prod_layer):
    blush = (247, 242, 238)
    charcoal = (30, 24, 24)
    rose_bronze = (158, 106, 88)
    divider = (224, 212, 202)
    source = bg_pack[0] if bg_pack else None

    canvas = make_studio_canvas(
        blush, bg_pack, texture_alpha=105, flux_alpha=240,
        light_rgb=(255, 250, 248), scrim_rgb=blush,
    )
    draw = ImageDraw.Draw(canvas)

    draw.rectangle([0, 0, PIN_W, 8], fill=rose_bronze)
    _draw_tracked(draw, PIN_W // 2, 70, v["eyebrow"], get_font(22, "body"), rose_bronze, spacing=5)
    _draw_headline(draw, v["overlay"], 108, 290, 860, charcoal, max_lines=2, start=60, min_size=34)
    draw.line([(72, 316), (928, 316)], fill=divider, width=2)

    # اليسار: بطاقة المنتج النظيفة (شفافة جزئياً مع Flux لتندمج مع الجو العام)
    sh = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    sd = ImageDraw.Draw(sh)
    sd.rounded_rectangle([64, 366, 512, 1146], radius=22, fill=(0, 0, 0, 42))
    canvas.alpha_composite(sh.filter(ImageFilter.GaussianBlur(18)))

    card_bg = (255, 255, 255, 215) if source == "flux" else (255, 255, 255, 255)
    card_layer = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
    cd = ImageDraw.Draw(card_layer)
    cd.rounded_rectangle([64, 358, 512, 1138], radius=22,
                         fill=card_bg, outline=divider, width=2)
    canvas.alpha_composite(card_layer)

    # لوحة ناعمة خلف عمود النصوص عند استخدام خلفية Flux لضمان التباين
    if source == "flux":
        panel = Image.new("RGBA", (PIN_W, PIN_H), (0, 0, 0, 0))
        pd_draw = ImageDraw.Draw(panel)
        pd_draw.rounded_rectangle([534, 358, 944, 1138], radius=22, fill=(250, 246, 242, 215))
        canvas.alpha_composite(panel)

    prod = ImageOps.contain(prod_layer, (370, 660), Image.Resampling.LANCZOS)
    px = 64 + (448 - prod.width) // 2
    py = 390 + (710 - prod.height) // 2
    _ground_shadow(canvas, prod, px, py)
    canvas.alpha_composite(prod, (px, py))

    # اليمين: 3 نقاط فائدة بعلامات صح أنيقة
    draw = ImageDraw.Draw(canvas)
    draw.text((556, 412), "KEY HIGHLIGHTS", font=get_font(21, "body"),
              fill=rose_bronze, anchor="lm")
    draw.line([(556, 440), (744, 440)], fill=rose_bronze, width=2)

    row_ys = [530, 745, 960]
    for idx, bullet in enumerate(v["bullets"][:3]):
        ry = row_ys[idx]
        _draw_check_badge(draw, 578, ry, 18, rose_bronze)
        b_lines, bf, blh = wrap_fit(
            draw, bullet, max_w=318, max_lines=2, start=28, min_size=20,
            kind="body", max_h=88, line_mult=1.22,
        )
        start_y = ry - (blh * (len(b_lines) - 1)) // 2
        for li, line in enumerate(b_lines):
            draw.text((614, start_y + li * blh), line, font=bf, fill=charcoal, anchor="lm")
        if idx < 2:
            draw.line([(556, ry + 105), (924, ry + 105)], fill=divider, width=1)

    draw.rounded_rectangle([72, 1242, 928, 1340], radius=10, fill=charcoal)
    _draw_tracked(draw, PIN_W // 2, 1291, v["cta"], get_font(25, "body"), blush, spacing=4)
    return canvas


# ---------------------- القالب 3: الاستوديو الداكن الفاخر ----------------------
def _tpl_studio_luxury(bg_pack, v, prod_layer):
    espresso = (28, 22, 22)
    champagne = (224, 188, 128)
    cream = (248, 243, 236)

    canvas = make_studio_canvas(
        espresso, bg_pack, texture_alpha=68, flux_alpha=235,
        light_rgb=(88, 66, 52), scrim_rgb=espresso,
    )
    draw = ImageDraw.Draw(canvas)

    draw.rectangle([34, 34, PIN_W - 34, PIN_H - 34], outline=(165, 136, 92), width=2)
    _draw_tracked(draw, PIN_W // 2, 86, v["eyebrow"], get_font(22, "body"), champagne, spacing=5)
    _draw_headline(draw, v["overlay"], 124, 308, 830, cream, max_lines=2, start=60, min_size=34)

    prod = ImageOps.contain(prod_layer, (660, 620), Image.Resampling.LANCZOS)
    px = (PIN_W - prod.width) // 2
    py = 355 + (650 - prod.height) // 2
    _ground_shadow(canvas, prod, px, py)
    canvas.alpha_composite(prod, (px, py))

    draw = ImageDraw.Draw(canvas)
    draw.line([(200, 1068), (800, 1068)], fill=(126, 102, 74), width=2)
    strip_txt, strip_f = _fit_inline_strip(draw, v["bullets"], 820, start_size=24, min_size=18)
    draw.text((PIN_W // 2, 1118), strip_txt, font=strip_f, fill=(238, 228, 214), anchor="mm")

    draw.rounded_rectangle([200, 1242, 800, 1340], radius=10, fill=champagne)
    _draw_tracked(draw, PIN_W // 2, 1291, v["cta"], get_font(24, "body"), espresso, spacing=4)
    return canvas


TEMPLATES = [_tpl_arch_editorial, _tpl_feature_checklist, _tpl_studio_luxury]


def create_pin_image(
    prod_layer, overlay_text, bg_query, output_path,
    stage, variant=0, seed=0, micro_text="",
    eyebrow="BEAUTY EDIT", bullets=None, cta_text="READ FULL BREAKDOWN",
    category="luxury_skincare",
):
    """ينتج بن 1000x1500 تحريرياً متناسقاً بخلفية Flux أو Pixabay احتياطياً."""
    idx = (seed + stage - 1 + variant) % len(TEMPLATES)
    dark_mode = idx == 2  # القالب الثالث داكن فينتج له Flux خلفية استوديو داكنة
    bg_pack = fetch_background(
        bg_query,
        seed + (stage - 1) + variant,
        seed=seed,
        category=category,
        dark_mode=dark_mode,
    )
    v = {
        "eyebrow": eyebrow,
        "overlay": overlay_text,
        "bullets": _clean_bullets(bullets, micro_text),
        "cta": cta_text,
    }
    canvas = TEMPLATES[idx](bg_pack, v, prod_layer)

    if SITE_TAG:
        d = ImageDraw.Draw(canvas)
        tag_color = (188, 162, 126) if dark_mode else (118, 98, 86)
        _draw_tracked(d, PIN_W // 2, 1412, SITE_TAG, get_font(19, "body"), tag_color, spacing=4)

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
            layer,
            v["overlay"],
            v["query"],
            fname,
            nxt,
            k,
            seed,
            micro_text=v.get("micro", ""),
            eyebrow=v.get("eyebrow", "BEAUTY EDIT"),
            bullets=v.get("bullets", []),
            cta_text=v.get("cta", "READ FULL BREAKDOWN"),
            category=data["category"],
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
    if PIN_VARIANTS == 1:
        log.info("PIN_VARIANTS=1: no extra variants queued in %s", BULK_FILE)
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
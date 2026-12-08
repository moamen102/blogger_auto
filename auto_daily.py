#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
auto_daily.py — Pinterest -> Blogger -> Amazon affiliate automation

Key behaviour:
- Generates clean 1000x1500 Pinterest images.
- Uses a generated product-matched studio background by default.
- Pixabay is optional and is used only as a subtle vetted texture.
- Prevents unsupported numerical and medical claims.
- Publishes articles to Blogger.
- Stores generated pins and product progress in GitHub.

Required environment variables:
- GEMINI_API_KEY
- TOKEN_JSON
- PIXABAY_API_KEY       Optional when USE_PIXABAY_TEXTURES=0
- BLOG_ID               Optional if the default below is correct

Optional environment variables:
- USE_PIXABAY_TEXTURES=0
- PIN_VARIANTS=1
- POSTS_PER_DAY=3
- DELAY_MINUTES=10
- DAYS_BETWEEN_STAGES=10
- DRY_RUN=0
- SITE_TAG=
- REMBG_MODEL=u2net
"""

import os
import re
import csv
import time
import json
import glob
import html
import zlib
import math
import random
import shutil
import logging
import hashlib
import colorsys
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

# ======================================================================
# General configuration
# ======================================================================

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)-7s | %(message)s",
    datefmt="%H:%M:%S",
)
log = logging.getLogger("auto_daily")

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
PIXABAY_API_KEY = os.environ.get("PIXABAY_API_KEY", "").strip()
BLOG_ID = os.environ.get("BLOG_ID", "890712200072433150").strip()
GITHUB_REPO = os.environ.get(
    "GITHUB_REPO", "moamen102/blogger_auto"
).strip()
GITHUB_BRANCH = os.environ.get("GITHUB_BRANCH", "main").strip()

POSTS_PER_DAY = max(1, int(os.environ.get("POSTS_PER_DAY", "3")))
DELAY_MINUTES = max(0, int(os.environ.get("DELAY_MINUTES", "10")))
DAYS_BETWEEN_STAGES = max(
    1, int(os.environ.get("DAYS_BETWEEN_STAGES", "10"))
)

DRY_RUN = os.environ.get("DRY_RUN", "0").strip() == "1"

# Pixabay is disabled by default. If enabled, its image is only blended
# as a subtle texture and never used as the complete background.
USE_PIXABAY_TEXTURES = (
    os.environ.get("USE_PIXABAY_TEXTURES", "0").strip() == "1"
)

PIN_VARIANTS = max(
    1,
    min(3, int(os.environ.get("PIN_VARIANTS", "1"))),
)

BULK_FILE = "pinterest_bulk.csv"
PIN_DIR = "pins"
BG_CACHE_DIR = ".bgcache"

PIN_W = 1000
PIN_H = 1500
MAX_PIN_BYTES = 20 * 1024 * 1024
TITLE_LIMIT = 100
DESC_LIMIT = 500

SITE_TAG = os.environ.get("SITE_TAG", "").strip().upper()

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

TEXT_MODELS = [
    "gemini-3-flash-preview",
    "gemini-2.5-flash",
]

VISION_MODELS = [
    "gemini-3-flash-preview",
    "gemini-2.5-flash",
]

if not GEMINI_API_KEY:
    log.warning("GEMINI_API_KEY is empty")

client = genai.Client(api_key=GEMINI_API_KEY)

os.makedirs(PIN_DIR, exist_ok=True)
os.makedirs(BG_CACHE_DIR, exist_ok=True)

# ======================================================================
# Credentials and HTTP
# ======================================================================

def _scopes():
    """Read Blogger OAuth scopes only when required."""
    raw = os.environ.get("TOKEN_JSON", "").strip()

    if raw:
        try:
            parsed = json.loads(raw)
            return parsed.get(
                "scopes",
                ["https://www.googleapis.com/auth/blogger"],
            )
        except Exception:
            pass

    return ["https://www.googleapis.com/auth/blogger"]

def _session():
    """Create one retry-enabled HTTP session."""
    session = requests.Session()

    retry = Retry(
        total=4,
        connect=4,
        read=4,
        status=4,
        backoff_factor=1.2,
        status_forcelist=(408, 429, 500, 502, 503, 504),
        allowed_methods=frozenset(["GET"]),
        raise_on_status=False,
    )

    adapter = HTTPAdapter(
        max_retries=retry,
        pool_connections=10,
        pool_maxsize=10,
    )

    session.mount("https://", adapter)
    session.mount("http://", adapter)

    session.headers.update(
        {
            "User-Agent": (
                "Mozilla/5.0 "
                "(compatible; PinterestBeautyPublisher/3.0)"
            )
        }
    )

    return session

HTTP = _session()

# ======================================================================
# Fonts
# ======================================================================

HEAD_PATTERNS = [
    "fonts/Boldonse*.ttf",
    "fonts/Poppins-ExtraBold.ttf",
    "fonts/Poppins-Bold.ttf",
    "**/Boldonse*.ttf",
    "**/Poppins-ExtraBold.ttf",
    "**/Poppins-Bold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
]

BODY_PATTERNS = [
    "fonts/Poppins-SemiBold.ttf",
    "fonts/Poppins-Bold.ttf",
    "fonts/Poppins*.ttf",
    "**/Poppins-SemiBold.ttf",
    "**/Poppins-Bold.ttf",
    "**/Poppins*.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
]

_font_cache = {}
_path_cache = {}

def _find_font(kind):
    if kind in _path_cache:
        return _path_cache[kind]

    patterns = HEAD_PATTERNS if kind == "head" else BODY_PATTERNS

    for pattern in patterns:
        for path in sorted(glob.glob(pattern, recursive=True)):
            if (
                os.path.isfile(path)
                and os.path.getsize(path) > 20000
            ):
                log.info("Font [%s] -> %s", kind, path)
                _path_cache[kind] = path
                return path

    log.warning(
        "No custom font found for [%s]; using Pillow fallback",
        kind,
    )
    _path_cache[kind] = None
    return None

def get_font(size=58, kind="body"):
    size = int(size)
    key = (kind, size)

    if key in _font_cache:
        return _font_cache[key]

    path = _find_font(kind)

    try:
        if path:
            font = ImageFont.truetype(path, size)
        else:
            font = ImageFont.load_default(size=size)
    except Exception:
        font = ImageFont.load_default(size=size)

    _font_cache[key] = font
    return font

def wrap_fit(
    draw,
    text,
    max_w,
    max_lines=2,
    start=88,
    min_size=42,
    kind="head",
    max_h=230,
    line_mult=1.20,
):
    """
    Wrap text and shrink the font until it fits the reserved area.
    Returns: lines, font, line height.
    """
    words = str(text).strip().split()

    if not words:
        font = get_font(min_size, kind)
        return [""], font, int(min_size * line_mult)

    best = None

    for size in range(int(start), int(min_size) - 1, -3):
        font = get_font(size, kind)
        lines = []
        current = ""

        for word in words:
            candidate = f"{current} {word}".strip()

            if draw.textlength(candidate, font=font) <= max_w:
                current = candidate
            else:
                if current:
                    lines.append(current)
                current = word

        if current:
            lines.append(current)

        bbox = draw.textbbox((0, 0), "AG", font=font)
        glyph_h = max(1, bbox[3] - bbox[1])
        line_h = max(
            int(glyph_h * line_mult),
            int(size * 1.14),
        )
        total_h = line_h * len(lines)

        best = (lines, font, line_h)

        if (
            len(lines) <= max_lines
            and total_h <= max_h
            and all(
                draw.textlength(line, font=font) <= max_w
                for line in lines
            )
        ):
            return lines, font, line_h

    if best:
        lines, font, line_h = best
        return lines[:max_lines], font, line_h

    font = get_font(min_size, kind)
    return [" ".join(words[:4])], font, int(min_size * line_mult)

# ======================================================================
# Git
# ======================================================================

def _git(*args, quiet=False):
    try:
        result = subprocess.run(
            ["git", *args],
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
    except Exception as exc:
        log.error("git command failed to start: %s", exc)
        return 1, str(exc)

    output = (result.stdout or "") + (result.stderr or "")

    if result.returncode != 0 and not quiet:
        log.debug(
            "git %s -> %s",
            " ".join(args),
            output.strip()[:400],
        )

    return result.returncode, output

def git_push(paths, message):
    """
    Commit selected paths, pull with rebase and push.

    Returns True if there was nothing to commit or if the push succeeded.
    """
    if DRY_RUN:
        log.info("[DRY_RUN] skipping git push: %s", message)
        return True

    paths = [path for path in paths if os.path.exists(path)]

    if not paths:
        log.info("No existing paths to push")
        return True

    _git("config", "user.email", "action@github.com")
    _git("config", "user.name", "Bot")
    _git("add", "--", *paths)

    if _git("diff", "--cached", "--quiet", quiet=True)[0] == 0:
        log.info("Nothing new to commit: %s", message)
        return True

    commit_code, _ = _git("commit", "-m", message)

    if commit_code != 0:
        log.error("Could not create git commit: %s", message)
        return False

    for attempt in range(1, 4):
        pull_code, _ = _git(
            "pull",
            "--rebase",
            "--autostash",
            "origin",
            GITHUB_BRANCH,
        )

        if pull_code == 0:
            push_code, _ = _git(
                "push",
                "origin",
                f"HEAD:{GITHUB_BRANCH}",
            )

            if push_code == 0:
                log.info("Pushed: %s", message)
                return True

        log.warning(
            "git push attempt %d failed; retrying",
            attempt,
        )
        time.sleep(5 * attempt)

    log.error("git push failed after 3 attempts")
    return False

# ======================================================================
# Product CSV
# ======================================================================

def load_products():
    dataframe = None

    for encoding in (
        "utf-8-sig",
        "utf-8",
        "cp1252",
        "cp1256",
        "latin1",
    ):
        try:
            dataframe = pd.read_csv(
                "products.csv",
                dtype=str,
                keep_default_na=False,
                encoding=encoding,
            )
            break
        except UnicodeDecodeError:
            continue

    if dataframe is None:
        raise RuntimeError("Cannot decode products.csv")

    for column in PRODUCT_COLS:
        if column not in dataframe.columns:
            dataframe[column] = ""

    other_columns = [
        column
        for column in dataframe.columns
        if column not in PRODUCT_COLS
    ]

    return dataframe[PRODUCT_COLS + other_columns]

def _stage(value):
    try:
        return int(float(str(value).strip() or 0))
    except Exception:
        return 0

ASIN_RE = re.compile(
    r"/(?:dp|gp/product|product)/([A-Z0-9]{10})",
    re.I,
)

def product_id(link):
    """Return the Amazon ASIN or a stable link-based identifier."""
    value = str(link).strip()
    match = ASIN_RE.search(value)

    if match:
        return match.group(1).upper()

    tail = value.rstrip("/").split("/")[-1].split("?")[0]
    cleaned = re.sub(r"[^A-Za-z0-9]", "", tail)[:20]

    if cleaned:
        return cleaned

    return "i" + hashlib.md5(value.encode("utf-8")).hexdigest()[:8]

def save_progress(link, stage, last_posted):
    """Update only the matching product row."""
    if DRY_RUN:
        log.info("[DRY_RUN] skipping save_progress")
        return

    _git(
        "pull",
        "--rebase",
        "--autostash",
        "origin",
        GITHUB_BRANCH,
    )

    dataframe = load_products()
    link_value = str(link).strip()

    mask = dataframe["amazon_link"].str.strip() == link_value

    if not mask.any():
        log.warning("Product row not found for %s", link_value)
        return

    dataframe.loc[mask, "stage"] = str(stage)
    dataframe.loc[mask, "last_posted"] = last_posted

    temporary_path = "products.csv.tmp"

    dataframe.to_csv(
        temporary_path,
        index=False,
        encoding="utf-8",
    )

    shutil.move(temporary_path, "products.csv")

    git_push(
        ["products.csv"],
        f"Update progress: {product_id(link)} -> stage {stage}",
    )

# ======================================================================
# Blogger
# ======================================================================

def get_blogger_service():
    credentials = None
    scopes = _scopes()
    token_json = os.environ.get("TOKEN_JSON", "").strip()

    if token_json:
        credentials = Credentials.from_authorized_user_info(
            json.loads(token_json),
            scopes,
        )
    elif os.path.exists("token.json"):
        credentials = Credentials.from_authorized_user_file(
            "token.json",
            scopes,
        )

    if not credentials or not credentials.valid:
        if (
            credentials
            and credentials.expired
            and credentials.refresh_token
        ):
            credentials.refresh(Request())

            if not token_json and os.path.exists("token.json"):
                with open(
                    "token.json",
                    "w",
                    encoding="utf-8",
                ) as token_file:
                    token_file.write(credentials.to_json())
        else:
            raise RuntimeError("TOKEN_JSON is invalid or missing")

    return build(
        "blogger",
        "v3",
        credentials=credentials,
        cache_discovery=False,
    )

# ======================================================================
# Model calls and JSON handling
# ======================================================================

def _parse_json(raw):
    text = re.sub(
        r"^```(?:json)?|```$",
        "",
        str(raw).strip(),
        flags=re.M,
    ).strip()

    try:
        return json.loads(text)
    except Exception:
        pass

    depth = 0
    start = None
    inside_string = False
    escaped = False

    for index, character in enumerate(text):
        if escaped:
            escaped = False
            continue

        if character == "\\" and inside_string:
            escaped = True
            continue

        if character == '"':
            inside_string = not inside_string
            continue

        if inside_string:
            continue

        if character == "{":
            if depth == 0:
                start = index
            depth += 1

        elif character == "}":
            depth -= 1

            if depth == 0 and start is not None:
                candidate = text[start:index + 1]

                try:
                    return json.loads(candidate)
                except Exception:
                    start = None

    raise ValueError("Model did not return valid JSON")

def _gen(models, contents, want_json=True, tries=2):
    config = None

    if want_json:
        config = types.GenerateContentConfig(
            response_mime_type="application/json"
        )

    last_error = None

    for attempt in range(tries):
        for model in models:
            try:
                response = client.models.generate_content(
                    model=model,
                    contents=contents,
                    config=config,
                )

                if want_json:
                    return _parse_json(response.text)

                return response.text

            except Exception as exc:
                last_error = exc
                log.warning(
                    "Model %s failed: %s",
                    model,
                    str(exc)[:180],
                )

        time.sleep(3 + attempt * 5)

    raise RuntimeError(f"All models failed: {last_error}")

def safe_get(mapping, key, default=""):
    value = mapping.get(key, default)

    if value is None:
        return default

    if isinstance(value, str) and not value.strip():
        return default

    return value

# ======================================================================
# Copy safety
# ======================================================================

UNSAFE_CLAIM_PATTERNS = [
    r"\bcure[sd]?\b",
    r"\bheal(?:s|ed|ing)?\b",
    r"\btreat(?:s|ed|ment|ing)?\b",
    r"\brepair(?:s|ed|ing)?\b",
    r"\breverse(?:s|d)?\b",
    r"\banti[\s-]?aging\b",
    r"\bclinically proven\b",
    r"\bdermatologist approved\b",
    r"\bdoctor approved\b",
    r"\bguaranteed\b",
    r"\binstant results?\b",
    r"\bpermanent results?\b",
    r"\bmiracle\b",
    r"\beliminate[sd]?\b",
    r"\bmedical grade\b",
    r"\bbefore and after\b",
]

GENERIC_OVERLAYS = {
    "YOU NEED THIS",
    "MUST HAVE",
    "GAME CHANGER",
    "BUY THIS NOW",
    "YOU NEED TO SEE THIS",
    "WORTH A LOOK",
    "SEE WHY IT WORKS",
}

SAFE_OVERLAY_FALLBACKS = {
    1: "A CLOSER LOOK",
    2: "IS IT WORTH IT",
    3: "SMART BUYER GUIDE",
}

def _normalise_claim_text(text):
    value = str(text or "").upper()
    value = value.replace("–", "-").replace("—", "-")
    value = re.sub(r"\s+", " ", value).strip()
    return value

def _extract_numeric_tokens(text):
    """
    Extract numbers, percentages, durations and SPF-style tokens.

    Examples:
    10
    10-HOUR
    24H
    SPF 50
    30%
    """
    value = _normalise_claim_text(text)

    return re.findall(
        r"\b(?:SPF\s*)?\d+(?:\.\d+)?(?:\s*%|[-\s]?(?:H|HR|HOUR|HOURS|X))?\b",
        value,
        flags=re.I,
    )

def _claim_is_supported(text, verified_features):
    """
    Reject medical language and reject numerical claims unless the same
    number appears in verified product features.
    """
    value = str(text or "")
    facts = str(verified_features or "")

    for pattern in UNSAFE_CLAIM_PATTERNS:
        if re.search(pattern, value, flags=re.I):
            return False

    claim_numbers = _extract_numeric_tokens(value)

    if claim_numbers:
        normalised_facts = re.sub(
            r"[^A-Z0-9%]+",
            "",
            _normalise_claim_text(facts),
        )

        for token in claim_numbers:
            normalised_token = re.sub(
                r"[^A-Z0-9%]+",
                "",
                _normalise_claim_text(token),
            )

            digits = "".join(re.findall(r"\d+", normalised_token))

            if normalised_token in normalised_facts:
                continue

            if digits and digits in normalised_facts:
                continue

            return False

    return True

def clean_overlay_text(text, stage, verified_features=""):
    """
    Create a safe overlay with no punctuation and no more than four words.
    """
    value = _normalise_claim_text(text)
    value = re.sub(r"[^A-Z0-9 &'/-]", "", value)
    value = re.sub(r"\s+", " ", value).strip(" -/")

    if (
        not value
        or value in GENERIC_OVERLAYS
        or not _claim_is_supported(value, verified_features)
    ):
        return SAFE_OVERLAY_FALLBACKS.get(
            stage,
            "A CLOSER LOOK",
        )

    words = value.split()[:4]
    value = " ".join(words)

    if len(value) > 26:
        while len(value) > 26 and len(words) > 2:
            words.pop()
            value = " ".join(words)

    if len(value) > 26:
        value = value[:26].rsplit(" ", 1)[0].strip()

    return value or SAFE_OVERLAY_FALLBACKS.get(
        stage,
        "A CLOSER LOOK",
    )

def clean_micro_text(text, verified_features=""):
    """
    Keep the secondary benefit only when it is concise and claim-safe.

    An empty result is intentional. It is better to omit a secondary line
    than publish an unsupported promise.
    """
    value = _normalise_claim_text(text)
    value = re.sub(r"[^A-Z0-9 &'/-]", "", value)
    value = re.sub(r"\s+", " ", value).strip(" -/")

    if not value:
        return ""

    if not _claim_is_supported(value, verified_features):
        return ""

    words = value.split()[:4]
    value = " ".join(words)

    if len(value) > 24:
        while len(value) > 24 and len(words) > 2:
            words.pop()
            value = " ".join(words)

    if len(value) > 24:
        return ""

    return value

def _cut(text, limit):
    value = re.sub(r"\s+", " ", str(text or "")).strip()

    if len(value) <= limit:
        return value

    shortened = value[:limit].rsplit(" ", 1)[0]
    return shortened.rstrip(",;:- ")

# ======================================================================
# Pinterest and blog copy
# ======================================================================

def run_council_and_generate_content(
    product_name,
    stage,
    features="",
):
    stage_focus = {
        1: (
            "STAGE 1: PROBLEM-TO-SOLUTION DISCOVERY. "
            "Address a common category frustration without promising "
            "a guaranteed result."
        ),
        2: (
            "STAGE 2: HONEST RESEARCH-BASED BREAKDOWN. "
            "Explain who the product may suit, one reasonable benefit, "
            "one minor drawback and whether it deserves consideration."
        ),
        3: (
            "STAGE 3: SMART BUYER COMPARISON. "
            "Compare the buying approach with common alternatives "
            "without inventing prices or specifications."
        ),
    }

    verified_facts = (
        str(features).strip()
        if str(features).strip()
        else "NONE"
    )

    prompt = (
        "Act as a Pinterest search strategist, direct-response editor, "
        "affiliate compliance reviewer and mobile content designer.\n\n"

        f"PRODUCT: {product_name}\n"
        f"PHASE: {stage_focus[stage]}\n"
        f"VERIFIED PRODUCT FACTS: {verified_facts}\n\n"

        "TRUTH AND COMPLIANCE RULES:\n"
        "1. Use only VERIFIED PRODUCT FACTS plus safe general knowledge "
        "about the broad product category.\n"
        "2. Never invent specifications, ingredients, prices, awards, "
        "percentages, durations, SPF values, review counts or ratings.\n"
        "3. Never use first-hand claims such as I tried, we tested, "
        "my results or our results.\n"
        "4. Never write medical, healing, treatment, anti-aging, "
        "clinical or before-and-after claims.\n"
        "5. A numerical statement may appear only when it is written "
        "verbatim in VERIFIED PRODUCT FACTS.\n"
        "6. Do not call the product a best seller, top rated or "
        "dermatologist approved.\n"
        "7. If facts are NONE, use neutral discovery language.\n\n"

        "PINTEREST COPY RULES:\n"
        "- pinterest_keyword: one natural 3-5 word search phrase.\n"
        "- pinterest_viral_title: max 85 characters. Start naturally "
        "with the search phrase. Do not use clickbait.\n"
        "- pinterest_hook_description: max 420 characters. Explain what "
        "the reader will learn and finish with a soft invitation.\n"
        "- overlay_text: 2-4 short words, uppercase, max 26 characters. "
        "It must be readable on two lines or fewer. Avoid YOU NEED THIS, "
        "MUST HAVE, GAME CHANGER and BUY NOW.\n"
        "- micro_benefit: optional, 2-4 words, uppercase, max 24 "
        "characters. Return an empty string unless it is directly "
        "supported by VERIFIED PRODUCT FACTS.\n"
        "- bg_query: 2-4 words describing only a neutral luxury texture, "
        "such as cream satin texture, beige stone texture, rose gradient "
        "or champagne bokeh. Never request food, rooms, desks, stationery, "
        "people, hands, flowers, watches, cups or other products.\n\n"

        f"Create exactly {PIN_VARIANTS} pin_variants. Each variant must "
        "use a different editorial angle: discovery, honest evaluation "
        "or smart buyer guidance. Each item requires overlay_text, "
        "micro_benefit, pin_title, pin_description and bg_query.\n\n"

        "BLOG RULES:\n"
        "- value_anchor: one factual reason to check current Amazon "
        "availability or options. Do not imply a discount.\n"
        "- quick_verdict_who: who may find the product relevant.\n"
        "- quick_verdict_pro: one fact-supported positive point.\n"
        "- quick_verdict_con: one honest minor limitation.\n"
        "- part1_html: mobile-first inline HTML containing three concise "
        "considerations and who it may suit.\n"
        "- part2_html: mobile-first inline HTML containing either two "
        "buyer questions or a comparison table. No scripts or images.\n\n"

        "Return only valid JSON with these keys:\n"
        "council_summary, bg_query, pinterest_keyword, "
        "pinterest_viral_title, pinterest_hook_description, "
        "value_anchor, quick_verdict_who, quick_verdict_pro, "
        "quick_verdict_con, part1_html, part2_html, overlay_text, "
        "micro_benefit, pin_variants, category.\n\n"

        "category must be exactly one of: luxury_skincare, hair_devices, "
        "lip_care, makeup_tools."
    )

    data = _gen(TEXT_MODELS, prompt)

    data.setdefault("council_summary", "")

    data["pinterest_keyword"] = safe_get(
        data,
        "pinterest_keyword",
        product_name,
    )

    data["pinterest_viral_title"] = safe_get(
        data,
        "pinterest_viral_title",
        f"{product_name}: A closer look",
    )

    data["pinterest_hook_description"] = safe_get(
        data,
        "pinterest_hook_description",
        (
            f"A practical look at {product_name}, what to consider "
            "and who it may suit. See the details before deciding."
        ),
    )

    data["bg_query"] = safe_get(
        data,
        "bg_query",
        "cream satin texture",
    )

    data["overlay_text"] = safe_get(
        data,
        "overlay_text",
        SAFE_OVERLAY_FALLBACKS.get(stage, "A CLOSER LOOK"),
    )

    data["micro_benefit"] = safe_get(
        data,
        "micro_benefit",
        "",
    )

    data["part1_html"] = safe_get(
        data,
        "part1_html",
        "",
    )

    data["part2_html"] = safe_get(
        data,
        "part2_html",
        "",
    )

    for key in (
        "value_anchor",
        "quick_verdict_who",
        "quick_verdict_pro",
        "quick_verdict_con",
    ):
        data[key] = safe_get(data, key, "")

    category = str(
        safe_get(data, "category", "luxury_skincare")
    ).lower().strip()

    if category not in BOARDS:
        category = "luxury_skincare"

    data["category"] = category
    data["_verified_features"] = verified_facts
    data["_stage"] = stage

    return data

def build_variants(data, default_query):
    """Validate and prepare all pin variants."""
    output = []
    verified_features = data.get("_verified_features", "")
    stage = int(data.get("_stage", 1))

    raw_variants = data.get("pin_variants") or []

    for variant in raw_variants[:PIN_VARIANTS]:
        if not isinstance(variant, dict):
            continue

        overlay = clean_overlay_text(
            variant.get("overlay_text")
            or data.get("overlay_text"),
            stage,
            verified_features,
        )

        micro = clean_micro_text(
            variant.get("micro_benefit")
            or data.get("micro_benefit", ""),
            verified_features,
        )

        title = _cut(
            variant.get("pin_title")
            or data["pinterest_viral_title"],
            TITLE_LIMIT,
        )

        description = _cut(
            variant.get("pin_description")
            or data["pinterest_hook_description"],
            DESC_LIMIT,
        )

        query = str(
            variant.get("bg_query")
            or default_query
            or "cream satin texture"
        ).strip()

        output.append(
            {
                "overlay": overlay,
                "micro": micro,
                "title": title,
                "desc": description,
                "query": query,
            }
        )

    if not output:
        output.append(
            {
                "overlay": clean_overlay_text(
                    data.get("overlay_text"),
                    stage,
                    verified_features,
                ),
                "micro": clean_micro_text(
                    data.get("micro_benefit", ""),
                    verified_features,
                ),
                "title": _cut(
                    data["pinterest_viral_title"],
                    TITLE_LIMIT,
                ),
                "desc": _cut(
                    data["pinterest_hook_description"],
                    DESC_LIMIT,
                ),
                "query": str(
                    default_query or "cream satin texture"
                ).strip(),
            }
        )

    safe_queries = [
        "cream satin texture",
        "beige stone texture",
        "soft rose gradient",
    ]

    while len(output) < PIN_VARIANTS:
        duplicate = dict(output[0])
        duplicate["query"] = safe_queries[len(output) % len(safe_queries)]
        output.append(duplicate)

    return output[:PIN_VARIANTS]

# ======================================================================
# Product image processing
# ======================================================================

def load_image(url, timeout=25):
    value = str(url or "").strip()

    if not value.startswith(("http://", "https://")):
        return None

    try:
        response = HTTP.get(value, timeout=timeout)
        response.raise_for_status()

        image = Image.open(BytesIO(response.content))
        image.load()

        return image.convert("RGBA")

    except Exception as exc:
        log.warning(
            "Cannot load image %s: %s",
            value[:80],
            str(exc)[:150],
        )
        return None

def _jpeg_bytes(image, max_side=768):
    converted = image.convert("RGB")
    converted.thumbnail((max_side, max_side))

    buffer = BytesIO()
    converted.save(buffer, "JPEG", quality=85)

    return buffer.getvalue()

def judge_extra_image(main_image, candidate_image):
    prompt = (
        "You are a strict e-commerce photo editor. IMAGE 1 is the "
        "reference product. IMAGE 2 is a candidate additional image. "
        "Return only JSON with these keys: same_product, clean_shot, "
        "different_angle, quality, reason. same_product, clean_shot and "
        "different_angle must be booleans. quality must be 0-10. Reject "
        "infographics, text-heavy banners, collages, hands, faces, people, "
        "size charts, bundles and heavily cropped images."
    )

    parts = [
        prompt,
        "IMAGE 1:",
        types.Part.from_bytes(
            data=_jpeg_bytes(main_image),
            mime_type="image/jpeg",
        ),
        "IMAGE 2:",
        types.Part.from_bytes(
            data=_jpeg_bytes(candidate_image),
            mime_type="image/jpeg",
        ),
    ]

    try:
        return _gen(
            VISION_MODELS,
            parts,
            tries=1,
        )
    except Exception as exc:
        log.warning(
            "Vision judging failed: %s",
            str(exc)[:160],
        )
        return None

def select_product_images(row):
    """
    Return the main image and acceptable additional product angles.
    """
    main_image = load_image(str(row["image_url"]).strip())

    if main_image is None:
        raise RuntimeError("Main product image could not be loaded")

    accepted = []

    for column in ("image_url_2", "image_url_3"):
        url = str(row.get(column, "")).strip()

        if not url.startswith(("http://", "https://")):
            continue

        candidate = load_image(url)

        if candidate is None:
            continue

        if min(candidate.size) < 400:
            log.info(
                "%s rejected because it is too small: %s",
                column,
                candidate.size,
            )
            continue

        verdict = judge_extra_image(
            main_image,
            candidate,
        )

        if not verdict:
            continue

        try:
            quality = float(verdict.get("quality", 0))
        except Exception:
            quality = 0.0

        accepted_image = (
            bool(verdict.get("same_product"))
            and bool(verdict.get("clean_shot"))
            and bool(verdict.get("different_angle"))
            and quality >= 6.5
        )

        log.info(
            "%s -> %s (quality %.1f): %s",
            column,
            "accepted" if accepted_image else "ignored",
            quality,
            str(verdict.get("reason", ""))[:100],
        )

        if accepted_image:
            accepted.append((quality, candidate))

    accepted.sort(
        key=lambda item: item[0],
        reverse=True,
    )

    return main_image, [image for _, image in accepted]

_REMBG_SESSION = None

def _rembg_session():
    global _REMBG_SESSION

    if _REMBG_SESSION is None:
        try:
            model_name = os.environ.get(
                "REMBG_MODEL",
                "u2net",
            ).strip()

            _REMBG_SESSION = new_session(model_name)
        except Exception as exc:
            log.warning(
                "rembg session initialisation failed: %s",
                str(exc)[:150],
            )
            _REMBG_SESSION = False

    return _REMBG_SESSION or None

def _alpha_fill_ratio(image):
    histogram = image.split()[3].histogram()
    total = sum(histogram) or 1
    return sum(histogram[21:]) / total

def make_cutout(image, check_fill=False):
    """Remove the background and soften the alpha edge."""
    try:
        session = _rembg_session()

        if session:
            output = remove(image, session=session)
        else:
            output = remove(image)

    except Exception as exc:
        log.warning(
            "rembg failed: %s",
            str(exc)[:150],
        )

        if check_fill:
            return None

        output = image

    output = output.convert("RGBA")

    if check_fill and _alpha_fill_ratio(output) < 0.04:
        log.info("Cutout rejected because it is nearly empty")
        return None

    red, green, blue, alpha = output.split()

    alpha = alpha.point(
        lambda value: 0 if value < 24 else value
    )
    alpha = alpha.filter(
        ImageFilter.GaussianBlur(0.55)
    )

    output = Image.merge(
        "RGBA",
        (red, green, blue, alpha),
    )

    bounding_box = output.getbbox()

    if bounding_box:
        output = output.crop(bounding_box)

    return output

def build_cutouts(main_image, extra_images):
    main_cutout = make_cutout(main_image)

    cutouts = [
        main_cutout if main_cutout is not None else main_image
    ]

    for image in extra_images:
        cutout = make_cutout(
            image,
            check_fill=True,
        )

        if cutout is not None:
            cutouts.append(cutout)

    return cutouts

def pick_mode(extra_count, stage, variant):
    """
    Choose product composition.

    Multiple product angles are used conservatively. A single hero image
    remains the default because it is easier to understand in the feed.
    """
    if extra_count <= 0:
        return "single"

    options = ["single", "duo", "alt"]
    mode = options[(stage + variant - 1) % len(options)]

    if mode == "alt" and extra_count < 1:
        return "single"

    return mode

def compose_product(cutouts, mode):
    main_image = cutouts[0]
    extra_images = cutouts[1:]

    if mode == "single" or not extra_images:
        return main_image

    if mode == "alt":
        return extra_images[0]

    width = 900
    height = 760

    layer = Image.new(
        "RGBA",
        (width, height),
        (0, 0, 0, 0),
    )

    resampling = Image.Resampling.LANCZOS

    secondary = ImageOps.contain(
        extra_images[0],
        (390, 520),
        resampling,
    )

    primary = ImageOps.contain(
        main_image,
        (570, 720),
        resampling,
    )

    secondary_x = width - secondary.width
    secondary_y = height - secondary.height

    primary_x = 0
    primary_y = height - primary.height

    layer.alpha_composite(
        secondary,
        (secondary_x, secondary_y),
    )

    layer.alpha_composite(
        primary,
        (primary_x, primary_y),
    )

    bounding_box = layer.getbbox()

    if bounding_box:
        return layer.crop(bounding_box)

    return layer

# ======================================================================
# Colour handling
# ======================================================================

def _clamp(value):
    return max(0, min(255, int(value)))

def _mix_colour(colour_a, colour_b, amount):
    amount = max(0.0, min(1.0, float(amount)))

    return tuple(
        _clamp(
            colour_a[index] * (1.0 - amount)
            + colour_b[index] * amount
        )
        for index in range(3)
    )

def _adjust_lightness(rgb, lightness):
    red, green, blue = [
        component / 255.0
        for component in rgb
    ]

    hue, current_lightness, saturation = colorsys.rgb_to_hls(
        red,
        green,
        blue,
    )

    new_red, new_green, new_blue = colorsys.hls_to_rgb(
        hue,
        max(0.0, min(1.0, lightness)),
        saturation,
    )

    return (
        _clamp(new_red * 255),
        _clamp(new_green * 255),
        _clamp(new_blue * 255),
    )

def _normalise_product_colour(rgb):
    """
    Prevent extremely dark, grey or neon product colours from producing
    unattractive backgrounds.
    """
    red, green, blue = [
        component / 255.0
        for component in rgb
    ]

    hue, lightness, saturation = colorsys.rgb_to_hls(
        red,
        green,
        blue,
    )

    saturation = max(0.16, min(0.55, saturation))
    lightness = max(0.32, min(0.62, lightness))

    red, green, blue = colorsys.hls_to_rgb(
        hue,
        lightness,
        saturation,
    )

    return (
        _clamp(red * 255),
        _clamp(green * 255),
        _clamp(blue * 255),
    )

def _dominant_colour(image, default=(166, 126, 112)):
    """
    Estimate a useful product colour while ignoring transparent, nearly
    white and nearly black pixels.
    """
    try:
        small = image.convert("RGBA")
        small.thumbnail((72, 72))

        candidates = []

        for red, green, blue, alpha in small.getdata():
            if alpha < 80:
                continue

            brightness = (red + green + blue) / 3

            if brightness > 242 or brightness < 18:
                continue

            spread = max(red, green, blue) - min(red, green, blue)
            weight = 1 + spread / 80

            candidates.append(
                (
                    red,
                    green,
                    blue,
                    weight,
                )
            )

        if not candidates:
            return default

        total_weight = sum(
            item[3]
            for item in candidates
        )

        red = sum(
            item[0] * item[3]
            for item in candidates
        ) / total_weight

        green = sum(
            item[1] * item[3]
            for item in candidates
        ) / total_weight

        blue = sum(
            item[2] * item[3]
            for item in candidates
        ) / total_weight

        return _normalise_product_colour(
            (
                int(red),
                int(green),
                int(blue),
            )
        )

    except Exception:
        return default

# ======================================================================
# Generated studio backgrounds
# ======================================================================

def _vertical_gradient(size, top_colour, bottom_colour):
    width, height = size
    image = Image.new("RGB", size, top_colour)
    draw = ImageDraw.Draw(image)

    for y in range(height):
        amount = y / max(height - 1, 1)
        colour = _mix_colour(
            top_colour,
            bottom_colour,
            amount,
        )
        draw.line(
            [(0, y), (width, y)],
            fill=colour,
        )

    return image.convert("RGBA")

def _add_radial_glow(
    canvas,
    centre,
    radius,
    colour,
    opacity=100,
):
    mask = Image.new(
        "L",
        canvas.size,
        0,
    )

    draw = ImageDraw.Draw(mask)
    centre_x, centre_y = centre
    radius_x, radius_y = radius

    draw.ellipse(
        [
            centre_x - radius_x,
            centre_y - radius_y,
            centre_x + radius_x,
            centre_y + radius_y,
        ],
        fill=int(opacity),
    )

    mask = mask.filter(
        ImageFilter.GaussianBlur(
            max(radius_x, radius_y) // 3
        )
    )

    layer = Image.new(
        "RGBA",
        canvas.size,
        (*colour, 255),
    )
    layer.putalpha(mask)

    canvas.alpha_composite(layer)

def _add_subtle_grain(canvas, opacity=9):
    """
    Add light grain to prevent flat colour banding without making the
    image look noisy.
    """
    noise = Image.effect_noise(
        canvas.size,
        5.0,
    ).convert("L")

    alpha = noise.point(
        lambda value: int(opacity * value / 255)
    )

    grain = Image.new(
        "RGBA",
        canvas.size,
        (255, 255, 255, 0),
    )
    grain.putalpha(alpha)

    canvas.alpha_composite(grain)

def _add_pedestal(
    canvas,
    product_colour,
    variant,
):
    layer = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )
    draw = ImageDraw.Draw(layer)

    pedestal_light = _mix_colour(
        product_colour,
        (255, 255, 255),
        0.80,
    )

    pedestal_edge = _mix_colour(
        product_colour,
        (95, 75, 72),
        0.25,
    )

    if variant % 3 == 0:
        draw.rounded_rectangle(
            [205, 1110, 795, 1285],
            radius=72,
            fill=(*pedestal_light, 225),
            outline=(*pedestal_edge, 95),
            width=3,
        )

        draw.ellipse(
            [205, 1065, 795, 1195],
            fill=(*_mix_colour(
                pedestal_light,
                (255, 255, 255),
                0.35,
            ), 245),
            outline=(*pedestal_edge, 85),
            width=3,
        )

    elif variant % 3 == 1:
        draw.rounded_rectangle(
            [165, 1140, 835, 1295],
            radius=28,
            fill=(*pedestal_light, 220),
            outline=(*pedestal_edge, 85),
            width=3,
        )

    else:
        draw.ellipse(
            [150, 1105, 850, 1300],
            fill=(*pedestal_light, 225),
            outline=(*pedestal_edge, 90),
            width=3,
        )

    shadow = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )
    shadow_draw = ImageDraw.Draw(shadow)

    shadow_draw.ellipse(
        [220, 1238, 780, 1335],
        fill=(20, 15, 18, 70),
    )

    shadow = shadow.filter(
        ImageFilter.GaussianBlur(34)
    )

    canvas.alpha_composite(shadow)
    canvas.alpha_composite(layer)

def _add_arch(
    canvas,
    product_colour,
    variant,
):
    if variant % 3 != 1:
        return

    layer = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )
    draw = ImageDraw.Draw(layer)

    arch_colour = _mix_colour(
        product_colour,
        (255, 255, 255),
        0.76,
    )

    draw.rounded_rectangle(
        [155, 465, 845, 1235],
        radius=330,
        fill=(*arch_colour, 66),
        outline=(*arch_colour, 92),
        width=3,
    )

    layer = layer.filter(
        ImageFilter.GaussianBlur(1.2)
    )

    canvas.alpha_composite(layer)

def _add_satin_waves(
    canvas,
    product_colour,
    variant,
):
    if variant % 3 != 2:
        return

    layer = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )
    draw = ImageDraw.Draw(layer)

    wave_colour = _mix_colour(
        product_colour,
        (255, 255, 255),
        0.70,
    )

    for offset, alpha in (
        (0, 46),
        (75, 32),
        (145, 22),
    ):
        points = []

        for x in range(-100, PIN_W + 101, 40):
            y = (
                845
                + offset
                + int(
                    58 * math.sin(
                        (x + variant * 55) / 155
                    )
                )
            )
            points.append((x, y))

        points += [
            (PIN_W + 100, PIN_H),
            (-100, PIN_H),
        ]

        draw.polygon(
            points,
            fill=(*wave_colour, alpha),
        )

    layer = layer.filter(
        ImageFilter.GaussianBlur(28)
    )

    canvas.alpha_composite(layer)

def create_studio_background(
    product_colour,
    stage,
    variant,
):
    """
    Create a clean product-matched studio background.

    No food, rooms, stationery, people or unrelated props are introduced.
    """
    product_colour = _normalise_product_colour(
        product_colour
    )

    stage_tints = {
        1: (247, 235, 226),
        2: (242, 236, 229),
        3: (239, 228, 232),
    }

    neutral = stage_tints.get(
        stage,
        (245, 236, 230),
    )

    top_colour = _mix_colour(
        product_colour,
        neutral,
        0.86,
    )

    bottom_colour = _mix_colour(
        product_colour,
        (222, 204, 197),
        0.72,
    )

    canvas = _vertical_gradient(
        (PIN_W, PIN_H),
        top_colour,
        bottom_colour,
    )

    _add_radial_glow(
        canvas,
        centre=(500, 820),
        radius=(390, 500),
        colour=(255, 250, 243),
        opacity=155,
    )

    _add_radial_glow(
        canvas,
        centre=(
            180 if variant % 2 == 0 else 820,
            300,
        ),
        radius=(250, 300),
        colour=_mix_colour(
            product_colour,
            (255, 255, 255),
            0.65,
        ),
        opacity=58,
    )

    _add_arch(
        canvas,
        product_colour,
        variant,
    )

    _add_satin_waves(
        canvas,
        product_colour,
        variant,
    )

    _add_pedestal(
        canvas,
        product_colour,
        variant,
    )

    _add_subtle_grain(
        canvas,
        opacity=7,
    )

    return canvas

# ======================================================================
# Optional Pixabay texture
# ======================================================================

SAFE_TEXTURE_QUERIES = [
    "cream satin texture",
    "beige stone texture",
    "soft rose gradient",
    "champagne bokeh background",
]

FORBIDDEN_QUERY_WORDS = {
    "food",
    "breakfast",
    "waffle",
    "cookie",
    "coffee",
    "drink",
    "cup",
    "desk",
    "office",
    "pen",
    "notebook",
    "book",
    "watch",
    "flower",
    "flowers",
    "person",
    "people",
    "face",
    "hand",
    "hands",
    "room",
    "kitchen",
    "bathroom",
    "holiday",
    "christmas",
    "bag",
    "jewelry",
}

def _safe_texture_query(query, variant=0):
    value = re.sub(
        r"[^A-Za-z0-9 +_-]",
        " ",
        str(query or ""),
    )

    value = re.sub(r"\s+", " ", value).strip().lower()
    words = set(value.split())

    if (
        not value
        or words.intersection(FORBIDDEN_QUERY_WORDS)
    ):
        return SAFE_TEXTURE_QUERIES[
            variant % len(SAFE_TEXTURE_QUERIES)
        ]

    allowed_context = {
        "texture",
        "gradient",
        "bokeh",
        "satin",
        "silk",
        "stone",
        "marble",
        "background",
        "abstract",
        "cream",
        "beige",
        "rose",
        "pink",
        "champagne",
        "soft",
        "minimal",
        "pastel",
    }

    if not words.intersection(allowed_context):
        return SAFE_TEXTURE_QUERIES[
            variant % len(SAFE_TEXTURE_QUERIES)
        ]

    return value[:100]

class PixabayClient:
    ENDPOINT = "https://pixabay.com/api/"
    MIN_INTERVAL = 0.75

    def __init__(self, api_key):
        self.api_key = str(api_key or "").strip()
        self.last_call = 0.0
        self.results = {}

    @staticmethod
    def cache_path(url):
        digest = hashlib.md5(
            url.encode("utf-8")
        ).hexdigest()

        return os.path.join(
            BG_CACHE_DIR,
            f"{digest}.jpg",
        )

    def throttle(self):
        elapsed = time.time() - self.last_call

        if elapsed < self.MIN_INTERVAL:
            time.sleep(self.MIN_INTERVAL - elapsed)

        self.last_call = time.time()

    def search(self, query, per_page=20):
        if not self.api_key:
            return []

        cleaned_query = _safe_texture_query(query)

        if cleaned_query in self.results:
            return self.results[cleaned_query]

        self.throttle()

        try:
            response = HTTP.get(
                self.ENDPOINT,
                params={
                    "key": self.api_key,
                    "q": cleaned_query,
                    "category": "backgrounds",
                    "image_type": "photo",
                    "safesearch": "true",
                    "order": "popular",
                    "per_page": per_page,
                    "min_width": 900,
                    "min_height": 900,
                },
                timeout=25,
            )

            if response.status_code == 429:
                log.warning("Pixabay rate limited")
                return []

            response.raise_for_status()
            hits = response.json().get("hits", []) or []

        except Exception as exc:
            log.warning(
                "Pixabay search failed for '%s': %s",
                cleaned_query,
                str(exc)[:160],
            )
            hits = []

        self.results[cleaned_query] = hits
        return hits

    def download(self, url):
        if not url:
            return None

        path = self.cache_path(url)

        if (
            os.path.exists(path)
            and os.path.getsize(path) > 10000
        ):
            try:
                image = Image.open(path)
                image.load()
                return image.convert("RGB")
            except Exception:
                try:
                    os.remove(path)
                except OSError:
                    pass

        try:
            response = HTTP.get(url, timeout=30)
            response.raise_for_status()

            image = Image.open(
                BytesIO(response.content)
            )
            image.load()
            image = image.convert("RGB")

            image.save(
                path,
                "JPEG",
                quality=88,
                optimize=True,
            )

            return image

        except Exception as exc:
            log.warning(
                "Pixabay download failed: %s",
                str(exc)[:150],
            )
            return None

PIXABAY = PixabayClient(PIXABAY_API_KEY)

def _is_clean_texture(image):
    """
    Visual safety check. Pixabay is rejected if the image contains
    recognisable objects or scenes.
    """
    prompt = (
        "Inspect this image as a candidate subtle texture for a luxury "
        "beauty product graphic. Return only JSON with keys clean and "
        "reason. clean must be TRUE only for an abstract gradient, plain "
        "studio wall, satin or silk texture, subtle stone or marble texture, "
        "or abstract bokeh. Return FALSE if there is any food, drink, cup, "
        "desk, stationery, watch, jewellery, room, person, face, hand, "
        "flower, holiday object, text, logo, product or recognisable prop."
    )

    try:
        result = _gen(
            VISION_MODELS,
            [
                prompt,
                types.Part.from_bytes(
                    data=_jpeg_bytes(image, 420),
                    mime_type="image/jpeg",
                ),
            ],
            tries=1,
        )

        return bool(result.get("clean"))

    except Exception:
        return False

def _blend_texture(
    studio_background,
    texture,
    opacity=0.16,
):
    fitted = ImageOps.fit(
        texture.convert("RGB"),
        studio_background.size,
        Image.Resampling.LANCZOS,
    )

    fitted = fitted.filter(
        ImageFilter.GaussianBlur(8)
    )

    # Convert the texture to a low-contrast luminosity layer.
    grey = fitted.convert("L")
    grey = ImageOps.autocontrast(
        grey,
        cutoff=4,
    )

    neutral_texture = Image.merge(
        "RGB",
        (grey, grey, grey),
    ).convert("RGBA")

    return Image.blend(
        studio_background.convert("RGBA"),
        neutral_texture,
        max(0.0, min(0.22, opacity)),
    )

def fetch_background(
    query,
    product_colour,
    stage,
    variant,
):
    """
    Always create the studio background first.

    When Pixabay is enabled, use a validated Pixabay image only as a
    low-opacity texture. It never determines the scene or product context.
    """
    studio = create_studio_background(
        product_colour,
        stage,
        variant,
    )

    if not USE_PIXABAY_TEXTURES:
        log.info("Background: generated studio")
        return studio

    if not PIXABAY_API_KEY:
        log.warning(
            "USE_PIXABAY_TEXTURES=1 but PIXABAY_API_KEY is empty"
        )
        return studio

    safe_query = _safe_texture_query(
        query,
        variant,
    )

    hits = PIXABAY.search(safe_query)

    if not hits:
        log.info(
            "Background: generated studio; no Pixabay texture found"
        )
        return studio

    pool = hits[:10]
    start = variant % len(pool)

    candidates = (
        pool[start:]
        + pool[:start]
    )[:4]

    for hit in candidates:
        preview_url = (
            hit.get("webformatURL")
            or hit.get("largeImageURL")
        )

        preview = PIXABAY.download(preview_url)

        if preview is None:
            continue

        if not _is_clean_texture(preview):
            continue

        large_url = (
            hit.get("largeImageURL")
            or preview_url
        )

        full_image = PIXABAY.download(large_url)

        if full_image is None:
            continue

        log.info(
            "Background: studio plus vetted Pixabay texture '%s'",
            safe_query,
        )

        return _blend_texture(
            studio,
            full_image,
            opacity=0.13,
        )

    log.info(
        "Background: generated studio; all Pixabay candidates rejected"
    )

    return studio

# ======================================================================
# Pin templates
# ======================================================================

THEMES = {
    1: {
        "accent": (157, 101, 75),
        "accent_light": (232, 207, 187),
        "text": (38, 29, 27),
        "light_text": (255, 252, 248),
        "badge": "BEAUTY DISCOVERY",
        "cta": "SEE THE DETAILS",
    },
    2: {
        "accent": (128, 91, 72),
        "accent_light": (229, 211, 196),
        "text": (36, 31, 29),
        "light_text": (255, 252, 248),
        "badge": "HONEST BREAKDOWN",
        "cta": "IS IT WORTH IT",
    },
    3: {
        "accent": (126, 72, 83),
        "accent_light": (229, 201, 207),
        "text": (39, 27, 31),
        "light_text": (255, 250, 247),
        "badge": "SMART BUYER GUIDE",
        "cta": "CHECK THE OPTIONS",
    },
}

def _pill(
    draw,
    centre_x,
    centre_y,
    text,
    font,
    background,
    foreground,
    horizontal_padding=32,
    height=50,
    outline=None,
):
    text_width = int(
        draw.textlength(text, font=font)
    )

    width = text_width + horizontal_padding * 2

    box = [
        centre_x - width // 2,
        centre_y - height // 2,
        centre_x + width // 2,
        centre_y + height // 2,
    ]

    draw.rounded_rectangle(
        box,
        radius=height // 2,
        fill=background,
        outline=outline,
        width=2 if outline else 0,
    )

    draw.text(
        (centre_x, centre_y),
        text,
        font=font,
        fill=foreground,
        anchor="mm",
    )

    return width

def _draw_headline(
    draw,
    text,
    top,
    bottom,
    colour,
    accent_colour,
    max_width=820,
):
    lines, font, line_height = wrap_fit(
        draw,
        text,
        max_width,
        max_lines=2,
        start=86,
        min_size=45,
        max_h=bottom - top,
        line_mult=1.18,
    )

    total_height = line_height * len(lines)
    current_y = (
        top
        + (bottom - top - total_height) // 2
        + line_height // 2
    )

    for index, line in enumerate(lines):
        line_colour = (
            accent_colour
            if index == len(lines) - 1 and len(lines) > 1
            else colour
        )

        draw.text(
            (PIN_W // 2, current_y),
            line,
            font=font,
            fill=line_colour,
            anchor="mm",
        )

        current_y += line_height

def _product_shadow(
    canvas,
    product,
    x,
    y,
):
    alpha = product.split()[3]

    shadow = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )

    silhouette = Image.new(
        "RGBA",
        product.size,
        (18, 12, 15, 92),
    )

    shadow.paste(
        silhouette,
        (x + 12, y + 20),
        alpha,
    )

    shadow = shadow.filter(
        ImageFilter.GaussianBlur(24)
    )

    floor_shadow = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )

    draw = ImageDraw.Draw(floor_shadow)

    centre_x = x + product.width // 2
    bottom_y = y + product.height - 3
    radius_x = max(90, int(product.width * 0.38))

    draw.ellipse(
        [
            centre_x - radius_x,
            bottom_y - 28,
            centre_x + radius_x,
            bottom_y + 28,
        ],
        fill=(20, 12, 15, 72),
    )

    floor_shadow = floor_shadow.filter(
        ImageFilter.GaussianBlur(24)
    )

    canvas.alpha_composite(floor_shadow)
    canvas.alpha_composite(shadow)

def _product_glow(
    canvas,
    product,
    x,
    y,
    colour,
):
    mask = Image.new(
        "L",
        canvas.size,
        0,
    )

    draw = ImageDraw.Draw(mask)

    centre_x = x + product.width // 2
    centre_y = y + product.height // 2

    draw.ellipse(
        [
            centre_x - product.width // 2 - 70,
            centre_y - product.height // 2 - 70,
            centre_x + product.width // 2 + 70,
            centre_y + product.height // 2 + 70,
        ],
        fill=62,
    )

    mask = mask.filter(
        ImageFilter.GaussianBlur(95)
    )

    layer = Image.new(
        "RGBA",
        canvas.size,
        (*colour, 255),
    )
    layer.putalpha(mask)

    canvas.alpha_composite(layer)

def _draw_micro(
    draw,
    text,
    y,
    foreground,
    background,
):
    if not text:
        return

    _pill(
        draw,
        PIN_W // 2,
        y,
        text,
        get_font(27, "body"),
        background,
        foreground,
        horizontal_padding=30,
        height=48,
    )

def _draw_cta(
    draw,
    text,
    fill,
    foreground,
    outline=None,
):
    box = [220, 1320, 780, 1400]

    draw.rounded_rectangle(
        box,
        radius=40,
        fill=fill,
        outline=outline,
        width=2 if outline else 0,
    )

    draw.text(
        (PIN_W // 2, 1360),
        text,
        font=get_font(32, "body"),
        fill=foreground,
        anchor="mm",
    )

def _template_clean_editorial(
    canvas,
    theme,
    overlay,
    micro,
    product_layer,
):
    """
    Primary conversion template:
    headline at top, one large product, small CTA at bottom.
    """
    draw = ImageDraw.Draw(canvas)

    draw.rounded_rectangle(
        [42, 42, 958, 1428],
        radius=42,
        outline=(*theme["accent"], 105),
        width=3,
    )

    _pill(
        draw,
        PIN_W // 2,
        82,
        theme["badge"],
        get_font(24, "body"),
        (*theme["accent_light"], 238),
        theme["text"],
        height=46,
    )

    _draw_headline(
        draw,
        overlay,
        top=122,
        bottom=350,
        colour=theme["text"],
        accent_colour=theme["accent"],
        max_width=820,
    )

    _draw_micro(
        draw,
        micro,
        y=388,
        foreground=theme["text"],
        background=(*theme["accent_light"], 210),
    )

    max_product_height = 760 if micro else 800

    product = ImageOps.contain(
        product_layer,
        (760, max_product_height),
        Image.Resampling.LANCZOS,
    )

    x = (PIN_W - product.width) // 2
    y = 455 + (770 - product.height) // 2

    _product_glow(
        canvas,
        product,
        x,
        y,
        theme["accent_light"],
    )

    _product_shadow(
        canvas,
        product,
        x,
        y,
    )

    canvas.alpha_composite(
        product,
        (x, y),
    )

    draw = ImageDraw.Draw(canvas)

    _draw_cta(
        draw,
        theme["cta"],
        fill=theme["text"],
        foreground=theme["light_text"],
    )

def _template_ivory_card(
    canvas,
    theme,
    overlay,
    micro,
    product_layer,
):
    """Light editorial card with strong separation and no overlap."""
    card_shadow = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )

    shadow_draw = ImageDraw.Draw(card_shadow)

    shadow_draw.rounded_rectangle(
        [80, 394, 920, 1260],
        radius=52,
        fill=(30, 20, 22, 50),
    )

    card_shadow = card_shadow.filter(
        ImageFilter.GaussianBlur(24)
    )

    canvas.alpha_composite(card_shadow)

    card = Image.new(
        "RGBA",
        canvas.size,
        (0, 0, 0, 0),
    )

    card_draw = ImageDraw.Draw(card)

    card_draw.rounded_rectangle(
        [80, 384, 920, 1250],
        radius=52,
        fill=(255, 252, 247, 238),
        outline=(*theme["accent"], 100),
        width=3,
    )

    canvas.alpha_composite(card)

    draw = ImageDraw.Draw(canvas)

    _pill(
        draw,
        PIN_W // 2,
        76,
        theme["badge"],
        get_font(24, "body"),
        (*theme["accent_light"], 240),
        theme["text"],
        height=46,
    )

    _draw_headline(
        draw,
        overlay,
        top=115,
        bottom=340,
        colour=theme["text"],
        accent_colour=theme["accent"],
        max_width=820,
    )

    product = ImageOps.contain(
        product_layer,
        (700, 690),
        Image.Resampling.LANCZOS,
    )

    x = (PIN_W - product.width) // 2
    y = 430 + (700 - product.height) // 2

    _product_shadow(
        canvas,
        product,
        x,
        y,
    )

    canvas.alpha_composite(
        product,
        (x, y),
    )

    draw = ImageDraw.Draw(canvas)

    if micro:
        draw.line(
            [(260, 1165), (740, 1165)],
            fill=(221, 207, 196),
            width=2,
        )

        draw.text(
            (PIN_W // 2, 1205),
            micro,
            font=get_font(29, "body"),
            fill=theme["text"],
            anchor="mm",
        )

    _draw_cta(
        draw,
        theme["cta"],
        fill=theme["accent"],
        foreground=(255, 252, 248),
    )

def _template_magazine(
    canvas,
    theme,
    overlay,
    micro,
    product_layer,
):
    """
    Magazine-style layout with an ivory header and clean product stage.
    """
    header = Image.new(
        "RGBA",
        (PIN_W, 390),
        (255, 252, 247, 242),
    )

    canvas.alpha_composite(
        header,
        (0, 0),
    )

    draw = ImageDraw.Draw(canvas)

    draw.rectangle(
        [0, 0, PIN_W, 10],
        fill=theme["accent"],
    )

    _pill(
        draw,
        PIN_W // 2,
        68,
        theme["badge"],
        get_font(23, "body"),
        (*theme["accent_light"], 240),
        theme["text"],
        height=44,
    )

    _draw_headline(
        draw,
        overlay,
        top=105,
        bottom=315,
        colour=theme["text"],
        accent_colour=theme["accent"],
        max_width=820,
    )

    _draw_micro(
        draw,
        micro,
        y=344,
        foreground=theme["text"],
        background=(*theme["accent_light"], 210),
    )

    product = ImageOps.contain(
        product_layer,
        (770, 760),
        Image.Resampling.LANCZOS,
    )

    x = (PIN_W - product.width) // 2
    y = 430 + (790 - product.height) // 2

    _product_glow(
        canvas,
        product,
        x,
        y,
        theme["accent_light"],
    )

    _product_shadow(
        canvas,
        product,
        x,
        y,
    )

    canvas.alpha_composite(
        product,
        (x, y),
    )

    draw = ImageDraw.Draw(canvas)

    _draw_cta(
        draw,
        theme["cta"],
        fill=(255, 252, 247),
        foreground=theme["text"],
        outline=theme["accent"],
    )

TEMPLATES = [
    _template_clean_editorial,
    _template_ivory_card,
    _template_magazine,
]

def _finalize(canvas, output_path):
    os.makedirs(
        os.path.dirname(output_path) or ".",
        exist_ok=True,
    )

    rgb = canvas.convert("RGB")

    for quality in (94, 90, 86, 80, 74):
        rgb.save(
            output_path,
            "JPEG",
            quality=quality,
            optimize=True,
            subsampling=1,
        )

        if os.path.getsize(output_path) <= MAX_PIN_BYTES:
            break

    file_size_kb = os.path.getsize(output_path) / 1024

    log.info(
        "Pin saved: %s (%.0f KB)",
        output_path,
        file_size_kb,
    )

def create_pin_image(
    product_layer,
    overlay_text,
    background_query,
    output_path,
    stage,
    variant=0,
    seed=0,
    micro_text="",
):
    """Generate one Pinterest-ready 1000x1500 image."""
    theme = THEMES.get(stage, THEMES[1])

    product_colour = _dominant_colour(
        product_layer,
        default=theme["accent"],
    )

    canvas = fetch_background(
        background_query,
        product_colour,
        stage,
        variant + seed,
    ).convert("RGBA")

    template_index = (
        seed + stage + variant
    ) % len(TEMPLATES)

    template = TEMPLATES[template_index]

    template(
        canvas,
        theme,
        str(overlay_text).upper(),
        str(micro_text).upper(),
        product_layer,
    )

    if SITE_TAG:
        draw = ImageDraw.Draw(canvas)

        tag_font = get_font(22, "body")
        tag_width = int(
            draw.textlength(
                SITE_TAG,
                font=tag_font,
            )
        )

        draw.rounded_rectangle(
            [
                PIN_W // 2 - tag_width // 2 - 24,
                1440,
                PIN_W // 2 + tag_width // 2 + 24,
                1482,
            ],
            radius=20,
            fill=(30, 24, 25, 138),
        )

        draw.text(
            (PIN_W // 2, 1461),
            SITE_TAG,
            font=tag_font,
            fill=(255, 252, 247),
            anchor="mm",
        )

    _finalize(
        canvas,
        output_path,
    )

    return output_path

# ======================================================================
# Blogger content
# ======================================================================

LABELS = {
    "luxury_skincare": "Luxury-Skincare",
    "hair_devices": "Hair-Tools",
    "lip_care": "Lip-Care",
    "makeup_tools": "Makeup-Tools",
}

def _escape_url(url):
    return html.escape(
        str(url or "").strip(),
        quote=True,
    )

def _cta(link, text, background="#FF9900", foreground="#000"):
    safe_link = _escape_url(link)

    return (
        '<p style="text-align:center;margin:24px 0">'
        f'<a href="{safe_link}" '
        'rel="nofollow sponsored noopener" '
        'target="_blank" '
        f'style="background:{background};color:{foreground};'
        'padding:14px 30px;text-decoration:none;font-weight:700;'
        'border-radius:8px;display:inline-block;font-size:17px">'
        f'{text}</a></p>'
    )

def publish_to_blogger(
    service,
    data,
    hero,
    pin_title,
    pin_description,
    amazon_link,
    second_pin=None,
    product_name="",
):
    safe_keyword = html.escape(
        str(data.get("pinterest_keyword", "")),
        quote=True,
    )

    safe_description = html.escape(
        str(pin_description),
        quote=True,
    )

    safe_title = html.escape(
        str(pin_title),
        quote=True,
    )

    safe_intro = html.escape(
        str(data["pinterest_hook_description"])
    )

    safe_anchor = html.escape(
        str(
            data.get("value_anchor")
            or data.get("quick_verdict_pro", "")
        )
    )

    safe_who = html.escape(
        str(data.get("quick_verdict_who", ""))
    )

    safe_pro = html.escape(
        str(data.get("quick_verdict_pro", ""))
    )

    safe_con = html.escape(
        str(data.get("quick_verdict_con", ""))
    )

    safe_link = _escape_url(amazon_link)
    safe_hero = _escape_url(hero)

    disclosure = (
        "As an Amazon Associate I earn from qualifying purchases."
    )

    hero_block = (
        '<p style="text-align:center">'
        f'<a href="{safe_link}" '
        'rel="nofollow sponsored noopener" target="_blank">'
        f'<img src="{safe_hero}" alt="{safe_keyword}" '
        f'title="{safe_title}" width="500" height="750" '
        'loading="eager" '
        f'data-pin-media="{safe_hero}" '
        f'data-pin-title="{safe_title}" '
        f'data-pin-description="{safe_description}" '
        'style="width:100%;max-width:500px;height:auto;'
        'border-radius:12px"/></a></p>'
    )

    save_block = ""

    if second_pin:
        safe_second_pin = _escape_url(second_pin)

        save_block = (
            '<div style="text-align:center;margin:28px 0">'
            '<p style="font-weight:700;font-size:16px;'
            'margin-bottom:8px">Save this for later</p>'
            f'<img src="{safe_second_pin}" alt="{safe_keyword}" '
            f'title="{safe_title}" width="420" height="630" '
            'loading="lazy" '
            f'data-pin-media="{safe_second_pin}" '
            f'data-pin-title="{safe_title}" '
            f'data-pin-description="{safe_description}" '
            'style="width:100%;max-width:420px;height:auto;'
            'border-radius:12px"/></div>'
        )

    part1_html = str(
        data.get("part1_html", "")
    )

    part2_html = str(
        data.get("part2_html", "")
    )

    content = (
        '<div style="background:#faf7f2;border:1px solid #e6dcc8;'
        'padding:14px;margin-bottom:16px;border-radius:10px;'
        'text-align:center">'
        '<p style="margin:0 0 10px 0;font-size:15px;color:#222">'
        f'<b>Buying Note:</b> {safe_anchor}</p>'
        f'<a href="{safe_link}" '
        'rel="nofollow sponsored noopener" target="_blank" '
        'style="background:#FF9900;color:#000;padding:12px 28px;'
        'text-decoration:none;font-weight:bold;border-radius:8px;'
        'display:inline-block;font-size:16px">'
        'Check Current Options on Amazon &rarr;</a>'
        '<p style="margin:8px 0 0 0;font-size:12px;color:#666">'
        f'{disclosure}</p></div>'

        f'{hero_block}'

        '<p style="font-size:17px;line-height:1.7">'
        f'{safe_intro}</p>'

        '<div style="background:#faf7f2;border-left:5px solid #c59b27;'
        'padding:18px;margin:20px 0;border-radius:8px">'
        '<h3 style="margin-top:0">Quick Verdict</h3>'
        f'<p><b>May Suit:</b> {safe_who}</p>'
        '<p style="color:#1b5e20">'
        f'<b>Positive Point:</b> {safe_pro}</p>'
        '<p style="color:#8e2424">'
        f'<b>Worth Knowing:</b> {safe_con}</p></div>'

        f'{part1_html}'
        f'{_cta(amazon_link, "See Availability &amp; Options on Amazon &rarr;")}'
        f'{part2_html}'
        f'{save_block}'
        f'{_cta(amazon_link, "See It on Amazon", background="#111", foreground="#fff")}'

        '<p style="font-size:11px;color:#777"><i>'
        'Affiliate Disclosure: As an Amazon Associate, I earn from '
        'qualifying purchases at no extra cost to you.</i></p>'
    )

    body = {
        "kind": "blogger#post",
        "title": pin_title,
        "content": content,
        "labels": [
            LABELS.get(
                data["category"],
                "Luxury-Skincare",
            ),
            "Luxury Beauty",
            "Amazon Finds",
        ],
    }

    last_error = None

    for attempt in range(3):
        try:
            result = (
                service.posts()
                .insert(
                    blogId=BLOG_ID,
                    body=body,
                    isDraft=False,
                )
                .execute()
            )

            return result["url"]

        except Exception as exc:
            last_error = exc

            log.warning(
                "Blogger insert failed (%d/3): %s",
                attempt + 1,
                str(exc)[:180],
            )

            time.sleep(8 * (attempt + 1))

    raise RuntimeError(
        f"Blogger publish failed: {last_error}"
    )

# ======================================================================
# Pinterest bulk CSV
# ======================================================================

def append_bulk_rows(rows):
    if not rows:
        return

    new_file = not os.path.exists(BULK_FILE)

    with open(
        BULK_FILE,
        "a",
        newline="",
        encoding="utf-8",
    ) as bulk_file:
        writer = csv.writer(bulk_file)

        if new_file:
            writer.writerow(
                [
                    "Title",
                    "Media URL",
                    "Pinterest board",
                    "Description",
                    "Link",
                    "Publish date",
                    "Keywords",
                ]
            )

        writer.writerows(rows)

# ======================================================================
# Daily processing
# ======================================================================

def process_row(service, row, today):
    current_stage = _stage(row["stage"])
    next_stage = current_stage + 1

    product_name = str(
        row["product_name"]
    ).strip()

    amazon_link = str(
        row["amazon_link"]
    ).strip()

    identifier = product_id(amazon_link)

    data = run_council_and_generate_content(
        product_name,
        next_stage,
        row.get("features", ""),
    )

    log.info(
        "Council: %s",
        str(data.get("council_summary", ""))[:180],
    )

    variants = build_variants(
        data,
        data["bg_query"],
    )

    main_image, extra_images = select_product_images(row)

    cutouts = build_cutouts(
        main_image,
        extra_images,
    )

    extra_count = len(cutouts) - 1

    log.info(
        "Usable extra angles: %d | pin variants: %d",
        extra_count,
        len(variants),
    )

    seed = zlib.crc32(
        identifier.encode("utf-8")
    ) % 97

    raw_domain = ".".join(
        ["raw", "githubusercontent", "com"]
    )

    timestamp = datetime.now(
        timezone.utc
    ).strftime("%m%d%H%M%S")

    generated_files = []
    public_urls = []

    for index, variant in enumerate(variants):
        composition_mode = pick_mode(
            extra_count,
            next_stage,
            index,
        )

        product_layer = compose_product(
            cutouts,
            composition_mode,
        )

        filename = (
            f"{PIN_DIR}/{identifier}_s{next_stage}_"
            f"v{index + 1}_{timestamp}.jpg"
        )

        log.info(
            "Variant %d: composition=%s | texture='%s' | overlay='%s'",
            index + 1,
            composition_mode,
            variant["query"],
            variant["overlay"],
        )

        create_pin_image(
            product_layer=product_layer,
            overlay_text=variant["overlay"],
            background_query=variant["query"],
            output_path=filename,
            stage=next_stage,
            variant=index,
            seed=seed,
            micro_text=variant.get("micro", ""),
        )

        generated_files.append(filename)

        public_urls.append(
            f"https://{raw_domain}/"
            f"{GITHUB_REPO}/"
            f"{GITHUB_BRANCH}/"
            f"{filename}"
        )

    if DRY_RUN:
        log.info(
            "[DRY_RUN] generated %s and stopped before publishing",
            generated_files,
        )
        return None

    pushed = git_push(
        generated_files,
        f"Add pin images {identifier} s{next_stage}",
    )

    if not pushed:
        raise RuntimeError(
            "Could not push pin images; skipping Blogger publication"
        )

    time.sleep(4)

    post_url = publish_to_blogger(
        service=service,
        data=data,
        hero=public_urls[0],
        pin_title=variants[0]["title"],
        pin_description=variants[0]["desc"],
        amazon_link=amazon_link,
        second_pin=(
            public_urls[1]
            if len(public_urls) > 1
            else None
        ),
        product_name=product_name,
    )

    log.info("Published: %s", post_url)

    board = BOARDS.get(
        data["category"],
        BOARDS["luxury_skincare"],
    )

    bulk_rows = []

    for index in range(1, len(variants)):
        publish_time = (
            today + timedelta(days=index)
        ).strftime("%Y-%m-%dT15:00:00")

        bulk_rows.append(
            [
                variants[index]["title"],
                public_urls[index],
                board,
                variants[index]["desc"],
                post_url,
                publish_time,
                data.get("pinterest_keyword", ""),
            ]
        )

    append_bulk_rows(bulk_rows)

    if bulk_rows:
        git_push(
            [BULK_FILE],
            "Update Pinterest bulk file",
        )

    save_progress(
        amazon_link,
        next_stage,
        today.strftime("%Y-%m-%d"),
    )

    return post_url

def run_daily_schedule():
    if not os.path.exists("products.csv"):
        raise RuntimeError("products.csv was not found")

    service = (
        None
        if DRY_RUN
        else get_blogger_service()
    )

    dataframe = load_products()
    today = datetime.now()

    completed_count = 0

    for _, row in dataframe.iterrows():
        if completed_count >= POSTS_PER_DAY:
            break

        current_stage = _stage(row["stage"])

        if current_stage >= 3:
            continue

        amazon_link = str(
            row.get("amazon_link", "")
        ).strip()

        image_url = str(
            row.get("image_url", "")
        ).strip()

        if not amazon_link:
            continue

        if not image_url:
            log.warning(
                "Skipping %s because image_url is empty",
                row.get("product_name", ""),
            )
            continue

        if current_stage > 0:
            try:
                last_posted = datetime.strptime(
                    str(row["last_posted"]).strip(),
                    "%Y-%m-%d",
                )

                if (
                    today - last_posted
                ).days < DAYS_BETWEEN_STAGES:
                    continue

            except Exception:
                pass

        log.info(
            "=== [%d/%d] %s (stage %d -> %d) ===",
            completed_count + 1,
            POSTS_PER_DAY,
            row["product_name"],
            current_stage,
            current_stage + 1,
        )

        try:
            process_row(
                service,
                row,
                today,
            )

            completed_count += 1

            if (
                completed_count < POSTS_PER_DAY
                and not DRY_RUN
                and DELAY_MINUTES > 0
            ):
                wait_seconds = (
                    DELAY_MINUTES * 60
                    + random.randint(0, 120)
                )

                log.info(
                    "Waiting %d seconds before the next post",
                    wait_seconds,
                )

                time.sleep(wait_seconds)

        except Exception as exc:
            log.exception(
                "Product failed (%s): %s",
                row.get("product_name", ""),
                str(exc)[:240],
            )

    log.info(
        "Done. Processed %d product(s)",
        completed_count,
    )

if __name__ == "__main__":
    run_daily_schedule()
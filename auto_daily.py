import os
import re
import time
import json
import glob
import math
import requests
import pandas as pd
from datetime import datetime
from io import BytesIO
from PIL import Image, ImageDraw, ImageFont, ImageFilter, ImageOps
from google import genai
from google.oauth2.credentials import Credentials
from google.auth.transport.requests import Request
from googleapiclient.discovery import build

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "")
BLOG_ID = "890712200072433150"
GITHUB_REPO = os.environ.get("GITHUB_REPO", "moamen102/blogger_auto")
GITHUB_BRANCH = "main"

POSTS_PER_DAY = 3
DELAY_MINUTES = 10
DAYS_BETWEEN_STAGES = 10

client = genai.Client(api_key=GEMINI_API_KEY)
SCOPES = json.loads(os.environ["TOKEN_JSON"])["scopes"]
os.makedirs("pins", exist_ok=True)


# ----------------------------------------------------------------------
# الخطوط: Boldonse للعنوان الكبير، Poppins لباقي النصوص
# يبحث تلقائيًا في كل مجلدات المشروع بالاسم، فلا يهم مكان الملف
# ----------------------------------------------------------------------
HEAD_PATTERNS = [
    "**/Boldonse*.ttf",
    "**/Poppins-ExtraBold.ttf",
    "**/Poppins-Bold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
]
BODY_PATTERNS = [
    "**/Poppins-Bold.ttf",
    "**/Poppins-SemiBold.ttf",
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
                print(f"Font [{kind}] -> {p}")
                _path_cache[kind] = p
                return p
    print(f"WARNING: no font found for [{kind}], using Pillow default")
    _path_cache[kind] = None
    return None


def get_font(size=58, kind="body"):
    key = (kind, size)
    if key in _font_cache:
        return _font_cache[key]
    path = _find(kind)
    try:
        font = ImageFont.truetype(path, size) if path else ImageFont.load_default(size=size)
    except Exception:
        font = ImageFont.load_default(size=size)  # يتطلب Pillow >= 10.1
    _font_cache[key] = font
    return font


def wrap_fit(draw, text, max_w, max_lines, start=100, min_size=40):
    """يقسم النص لأسطر ويصغّر الخط تلقائيًا حتى يناسب العرض وعدد الأسطر."""
    words = text.split()
    lines = [text]
    for size in range(start, min_size - 1, -4):
        font = get_font(size, "head")
        lines, cur = [], ""
        for w in words:
            test = f"{cur} {w}".strip()
            if draw.textlength(test, font=font) <= max_w:
                cur = test
            else:
                if cur:
                    lines.append(cur)
                cur = w
        lines.append(cur)
        if len(lines) <= max_lines and all(draw.textlength(l, font=font) <= max_w for l in lines):
            return lines, font, size
    return lines, get_font(min_size, "head"), min_size


def draw_star(draw, cx, cy, r, fill):
    """نجمة مرسومة يدويًا لأن Poppins لا يحتوي رمز ★."""
    pts = []
    for i in range(10):
        ang = math.pi / 2 + i * math.pi / 5
        rad = r if i % 2 == 0 else r * 0.42
        pts.append((cx + rad * math.cos(ang), cy - rad * math.sin(ang)))
    draw.polygon(pts, fill=fill)


# ----------------------------------------------------------------------
# Blogger
# ----------------------------------------------------------------------
def get_blogger_service():
    creds = None
    token_env = os.environ.get("TOKEN_JSON", "").strip()
    if token_env:
        creds = Credentials.from_authorized_user_info(json.loads(token_env), SCOPES)
    elif os.path.exists("token.json"):
        creds = Credentials.from_authorized_user_file("token.json", SCOPES)
    if not creds or not creds.valid:
        if creds and creds.expired and creds.refresh_token:
            creds.refresh(Request())
            if not token_env and os.path.exists("token.json"):
                with open("token.json", "w") as token:
                    token.write(creds.to_json())
        else:
            raise Exception("TOKEN_JSON invalid or missing!")
    return build("blogger", "v3", credentials=creds)


def run_council_and_generate_content(product_name, stage):
    stage_focus = {
        1: "STAGE 1 (Day 0): PROBLEM AND SOLUTION. Focus on a painful beauty/skin problem and position this product as the ultimate luxury at-home solution.",
        2: "STAGE 2 (Day 10): HONEST DEEP-DIVE REVIEW. Research-based analysis of real user feedback, pros and cons, build quality, and whether the high price tag is justified.",
        3: "STAGE 3 (Day 20): SMART COMPARISON AND BUYING GUIDE. Compare this luxury product against salon treatments or cheaper alternatives, including a clean HTML comparison table."
    }
    prompt = (
        "Simulate a closed-door war room council of 8 affiliate marketing experts before generating a blog post and Pinterest Pin.\n"
        f"Product: {product_name}\nPhase: {stage_focus[stage]}\n"
        "Council Roles: [Sam: Long-Tail Keyword 4-6 words], [Devil Advocate: Amazon compliance + 1 realistic con], "
        "[Lazy US Customer: 3-second clarity], [Dr. Mark Vance: Pinterest OCR alignment], [Sarah: 3-5 word uppercase Pin hook, punchy, no punctuation], "
        "[Emma & David: Quick Verdict + clean copy without hashtags], [Lucas: Amazon CTA].\n"
        "Return ONLY valid JSON with keys: council_summary, long_tail_keyword, pin_seo_title (max 88 chars), "
        "pin_seo_first_paragraph (NO hashtags, max 350 chars), quick_verdict_who, quick_verdict_pro, quick_verdict_con, "
        "rating (e.g. 4.8/5), part1_html (h2,h3,p,ul,li), part2_html (h2,h3,p,ul,li,table), overlay_text (3-5 words CAPS), "
        "category (strictly one: luxury_skincare, lip_care, makeup_tools)."
    )
    response = client.models.generate_content(model="gemini-3.5-flash-lite", contents=prompt)
    clean_json = response.text.replace("```json", "").replace("```", "").strip()
    return json.loads(clean_json)


# ----------------------------------------------------------------------
# صورة Pinterest
# ----------------------------------------------------------------------
def create_luxury_pinterest_image(image_url, overlay_text, rating, output_path, stage):
    res = requests.get(image_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=20)
    prod_img = Image.open(BytesIO(res.content)).convert("RGB")

    themes = {
        1: {"bg": (18, 18, 22), "bg2": (40, 36, 30), "t1": (255, 255, 255), "t2": (232, 190, 105),
            "badge": "EXPERT SOLUTION", "btn": (232, 190, 105), "bt": (20, 20, 20),
            "bl": "SEE WHY IT WORKS", "shadow": True},
        2: {"bg": (250, 245, 238), "bg2": (236, 224, 212), "t1": (30, 30, 35), "t2": (165, 45, 75),
            "badge": f"RATED {rating} BY USERS", "btn": (30, 30, 35), "bt": (255, 255, 255),
            "bl": "READ HONEST REVIEW", "shadow": False},
        3: {"bg": (75, 20, 38), "bg2": (110, 35, 58), "t1": (255, 255, 255), "t2": (245, 210, 140),
            "badge": "LUXURY BUYING GUIDE", "btn": (245, 210, 140), "bt": (45, 10, 20),
            "bl": "COMPARE BEFORE BUYING", "shadow": True},
    }
    t = themes.get(stage, themes[1])
    W, H = 1000, 1500

    # خلفية متدرجة
    canvas = Image.new("RGB", (W, H), t["bg"])
    grad = Image.linear_gradient("L").resize((W, H))
    canvas = Image.composite(Image.new("RGB", (W, H), t["bg2"]), canvas,
                             grad.point(lambda v: int(v * 0.8)))
    draw = ImageDraw.Draw(canvas)

    # إطار رفيع
    draw.rectangle([24, 24, W - 24, H - 24], outline=t["t2"], width=3)

    # الشارة العلوية
    bf = get_font(34, "body")
    bw = int(draw.textlength(t["badge"], font=bf)) + 80
    draw.rounded_rectangle([(W - bw) // 2, 65, (W + bw) // 2, 135], radius=35, fill=t["t2"])
    draw.text((W // 2, 100), t["badge"], fill=t["bg"], font=bf, anchor="mm")

    # العنوان الرئيسي (Boldonse): أسطر متعددة، آخر سطر بلون مميز
    lines, hf, hs = wrap_fit(draw, overlay_text.upper(), max_w=840, max_lines=4, start=100, min_size=40)
    line_h = int(hs * 1.45)
    block_h = line_h * len(lines)
    area_top, area_bot = 150, 510
    y = area_top + (area_bot - area_top - block_h) // 2 + line_h // 2
    for i, line in enumerate(lines):
        color = t["t2"] if i == len(lines) - 1 else t["t1"]
        if t["shadow"]:
            draw.text((W // 2 + 3, y + 3), line, fill=(0, 0, 0), font=hf, anchor="mm")
        draw.text((W // 2, y), line, fill=color, font=hf, anchor="mm")
        y += line_h

    # بطاقة المنتج مع ظل ناعم
    cx0, cy0, cx1, cy1 = 70, 530, 930, 1270
    shadow = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    ImageDraw.Draw(shadow).rounded_rectangle([cx0, cy0 + 14, cx1, cy1 + 14], radius=40, fill=(0, 0, 0, 150))
    shadow = shadow.filter(ImageFilter.GaussianBlur(22))
    canvas.paste(shadow, (0, 0), shadow)
    draw = ImageDraw.Draw(canvas)
    draw.rounded_rectangle([cx0, cy0, cx1, cy1], radius=40, fill=(255, 255, 255))

    # المنتج: يكبّر أو يصغّر ليملأ البطاقة
    prod_img = ImageOps.contain(prod_img, (cx1 - cx0 - 60, cy1 - cy0 - 60), Image.LANCZOS)
    canvas.paste(prod_img, (cx0 + (cx1 - cx0 - prod_img.width) // 2,
                            cy0 + (cy1 - cy0 - prod_img.height) // 2))

    # شارة التقييم (نجمة مرسومة)
    rf = get_font(38, "body")
    rtxt = str(rating)
    tw = int(draw.textlength(rtxt, font=rf))
    rw = tw + 110
    draw.rounded_rectangle([cx1 - rw - 25, cy0 + 25, cx1 - 25, cy0 + 95], radius=35, fill=t["btn"])
    draw_star(draw, cx1 - rw - 25 + 45, cy0 + 60, 20, t["bt"])
    draw.text((cx1 - 25 - 30 - tw // 2, cy0 + 60), rtxt, fill=t["bt"], font=rf, anchor="mm")

    # زر الدعوة للإجراء
    draw.rounded_rectangle([140, 1320, 860, 1425], radius=52, fill=t["btn"])
    draw.text((W // 2, 1372), t["bl"], fill=t["bt"], font=get_font(44, "body"), anchor="mm")

    canvas.save(output_path, quality=95, optimize=True)


# ----------------------------------------------------------------------
# النشر
# ----------------------------------------------------------------------
def publish_to_blogger(service, data, pin_img, fallback_img, sec_img, link):
    hero = pin_img if pin_img else fallback_img
    kw = data.get("long_tail_keyword", "")
    sec_html = (
        f'<p style="text-align:center"><a href="{link}" rel="nofollow sponsored"><img src="{sec_img}" alt="{kw}" style="max-width:100%;border-radius:12px"/></a></p>'
        if pd.notna(sec_img) and str(sec_img).startswith("http") else ""
    )
    content = (
        f'<p style="font-size:17px;line-height:1.7">{data["pin_seo_first_paragraph"]}</p>'
        f'<p style="text-align:center"><a href="{link}" rel="nofollow sponsored"><img src="{hero}" alt="{kw}" style="max-width:450px;width:100%;border-radius:12px"/></a></p>'
        f'<div style="background:#faf7f2;border-left:5px solid #c59b27;padding:18px;margin:20px 0;border-radius:8px">'
        f'<h3>Quick Verdict ({data.get("rating", "4.8/5")})</h3>'
        f'<p><b>Best For:</b> {data.get("quick_verdict_who", "")}</p>'
        f'<p style="color:#1b5e20"><b>Standout Benefit:</b> {data.get("quick_verdict_pro", "")}</p>'
        f'<p style="color:#8e2424"><b>Worth Knowing (Con):</b> {data.get("quick_verdict_con", "")}</p>'
        f'<p style="text-align:center"><a href="{link}" rel="nofollow sponsored" style="background:#FF9900;color:#000;padding:12px 25px;text-decoration:none;font-weight:bold;border-radius:8px;display:inline-block">Check Price on Amazon</a></p></div>'
        f'{data["part1_html"]}{sec_html}{data["part2_html"]}'
        f'<p style="text-align:center;margin:25px 0"><a href="{link}" rel="nofollow sponsored" style="background:#111;color:#fff;padding:14px 30px;text-decoration:none;font-weight:bold;border-radius:8px;display:inline-block">View Latest Price on Amazon</a></p>'
        f'<p style="font-size:11px;color:#777"><i>Affiliate Disclosure: As an Amazon Associate, I earn from qualifying purchases at no extra cost to you.</i></p>'
    )
    labels = {"luxury_skincare": "Luxury-Skincare", "lip_care": "Lip-Care", "makeup_tools": "Makeup-Tools"}
    lbl = labels.get(data.get("category", "luxury_skincare").lower(), "Luxury-Skincare")
    body = {"kind": "blogger#post", "title": data["pin_seo_title"], "content": content,
            "labels": [lbl, "Luxury Beauty", "Amazon Finds"]}
    return service.posts().insert(blogId=BLOG_ID, body=body, isDraft=False).execute()["url"]


def run_daily_schedule():
    service = get_blogger_service()
    df = pd.read_csv("products.csv")
    df["stage"] = df.get("stage", pd.Series(0, index=df.index)).fillna(0).astype(int)
    df["last_posted"] = df.get("last_posted", pd.Series("", index=df.index)).fillna("").astype(str)
    today = datetime.now()
    count = 0
    for idx, row in df.iterrows():
        if count >= POSTS_PER_DAY or row["stage"] >= 3:
            continue
        if row["stage"] > 0:
            try:
                if (today - datetime.strptime(row["last_posted"].strip(), "%Y-%m-%d")).days < DAYS_BETWEEN_STAGES:
                    continue
            except Exception:
                pass
        nxt = row["stage"] + 1
        print(f"\n[{count+1}/{POSTS_PER_DAY}] Council Active: {row['product_name']} (Stage {nxt}/3)")
        try:
            data = run_council_and_generate_content(row["product_name"], nxt)
            print(f"Council: {data.get('council_summary', '')}")
            cols = ["image_url", "image_url_2", "image_url_3"]
            img = next(
                (str(row[cols[(nxt - 1 + i) % 3]]).strip() for i in range(3)
                 if cols[(nxt - 1 + i) % 3] in df.columns
                 and pd.notna(row[cols[(nxt - 1 + i) % 3]])
                 and str(row[cols[(nxt - 1 + i) % 3]]).startswith("http")),
                row["image_url"],
            )
            sec = row["image_url_2"] if ("image_url_2" in df.columns and img != row.get("image_url_2")) else ""
            fname = f"pins/prod_{idx+1}_stage_{nxt}.jpg"
            create_luxury_pinterest_image(img, data["overlay_text"], data.get("rating", "4.8/5"), fname, nxt)
            domain = ".".join(["raw", "githubusercontent", "com"])
            pin_url = f"https://{domain}/{GITHUB_REPO}/{GITHUB_BRANCH}/{fname}"
            os.system(f'git config user.email "action@github.com" && git config user.name "Bot" && git add {fname} && git commit -m "Add pin image" && git push')
            time.sleep(3)
            url = publish_to_blogger(service, data, pin_url, img, sec, row["amazon_link"])
            print(f"Published: {url}")
            df.at[idx, "stage"] = nxt
            df.at[idx, "last_posted"] = today.strftime("%Y-%m-%d")
            df.to_csv("products.csv", index=False)
            count += 1
            if count < POSTS_PER_DAY:
                time.sleep(DELAY_MINUTES * 60)
        except Exception as e:
            print(f"Error: {e}")


if __name__ == "__main__":
    run_daily_schedule()

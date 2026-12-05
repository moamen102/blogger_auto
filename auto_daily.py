import os
import time
import json
import requests
import pandas as pd
from datetime import datetime
from io import BytesIO
from PIL import Image, ImageDraw, ImageFont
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


def get_font(size=58):
    font_path = "Roboto-Bold.ttf"
    if not os.path.exists(font_path):
        url = "https://" + "https://github.com"
        try:
            r = requests.get(url, timeout=15)
            with open(font_path, "wb") as f:
                f.write(r.content)
        except Exception:
            return ImageFont.load_default()
    try:
        return ImageFont.truetype(font_path, size)
    except Exception:
        return ImageFont.load_default()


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
        "[Lazy US Customer: 3-second clarity], [Dr. Mark Vance: Pinterest OCR alignment], [Sarah: 4-5 word uppercase Pin hook], "
        "[Emma & David: Quick Verdict + clean copy without hashtags], [Lucas: Amazon CTA].\n"
        "Return ONLY valid JSON with keys: council_summary, long_tail_keyword, pin_seo_title (max 88 chars), "
        "pin_seo_first_paragraph (NO hashtags, max 350 chars), quick_verdict_who, quick_verdict_pro, quick_verdict_con, "
        "rating (e.g. 4.8/5), part1_html (h2,h3,p,ul,li), part2_html (h2,h3,p,ul,li,table), overlay_text (4-5 words CAPS), "
        "category (strictly one: luxury_skincare, lip_care, makeup_tools)."
    )
    response = client.models.generate_content(model="gemini-3.5-flash-lite", contents=prompt)
    clean_json = response.text.replace("```json", "").replace("```", "").strip()
    return json.loads(clean_json)
def create_luxury_pinterest_image(image_url, overlay_text, rating, output_path, stage):
    res = requests.get(image_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=20)
    prod_img = Image.open(BytesIO(res.content)).convert("RGB")
    themes = {
        1: {"bg": (22, 22, 26), "t1": (255, 255, 255), "t2": (218, 175, 95), "badge": "EXPERT SOLUTION", "btn": (218, 175, 95), "bt": (20, 20, 20), "bl": "SEE WHY IT WORKS"},
        2: {"bg": (248, 243, 236), "t1": (30, 30, 35), "t2": (165, 45, 75), "badge": f"RATED {rating} BY USERS", "btn": (30, 30, 35), "bt": (255, 255, 255), "bl": "READ HONEST REVIEW"},
        3: {"bg": (75, 20, 38), "t1": (255, 255, 255), "t2": (245, 210, 140), "badge": "LUXURY BUYING GUIDE", "btn": (245, 210, 140), "bt": (45, 10, 20), "bl": "COMPARE BEFORE BUYING"}
    }
    t = themes.get(stage, themes[1])
    canvas = Image.new("RGB", (1000, 1500), color=t["bg"])
    draw = ImageDraw.Draw(canvas)
    draw.rectangle([28, 28, 972, 1472], outline=t["t2"], width=3)
    draw.rectangle([280, 65, 720, 115], fill=t["t2"])
    draw.text((500, 90), t["badge"], fill=t["bg"], font=get_font(30), anchor="mm")
    words = overlay_text.upper().split()
    mid = max(1, len(words) // 2)
    draw.text((500, 185), " ".join(words[:mid]), fill=t["t1"], font=get_font(58), anchor="mm")
    draw.text((500, 265), " ".join(words[mid:]), fill=t["t2"], font=get_font(58), anchor="mm")
    draw.rounded_rectangle([90, 340, 910, 1250], radius=30, fill=(255, 255, 255))
    prod_img.thumbnail((760, 760))
    canvas.paste(prod_img, ((1000 - prod_img.width) // 2, 340 + (910 - prod_img.height) // 2))
    draw.rounded_rectangle([180, 1310, 820, 1410], radius=15, fill=t["btn"])
    draw.text((500, 1360), t["bl"], fill=t["bt"], font=get_font(40), anchor="mm")
    canvas.save(output_path, quality=95)


def publish_to_blogger(service, data, pin_img, fallback_img, sec_img, link):
    hero = pin_img if pin_img else fallback_img
    kw = data.get("long_tail_keyword", "")
    sec_html = f'<p style="text-align:center"><a href="{link}" rel="nofollow sponsored"><img src="{sec_img}" alt="{kw}" style="max-width:100%;border-radius:12px"/></a></p>' if pd.notna(sec_img) and str(sec_img).startswith("http") else ""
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
    body = {"kind": "blogger#post", "title": data["pin_seo_title"], "content": content, "labels": [lbl, "Luxury Beauty", "Amazon Finds"]}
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
            img = next((str(row[cols[(nxt - 1 + i) % 3]]).strip() for i in range(3) if cols[(nxt - 1 + i) % 3] in df.columns and pd.notna(row[cols[(nxt - 1 + i) % 3]]) and str(row[cols[(nxt - 1 + i) % 3]]).startswith("http")), row["image_url"])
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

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

# ================= إعدادات المفاتيح والبيانات =================
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "")
BLOG_ID = "890712200072433150"
GITHUB_REPO = os.environ.get("GITHUB_REPO", "moamen102/blogger_auto")
GITHUB_BRANCH = "main"

# إعدادات الجدولة
POSTS_PER_DAY = 3
DELAY_MINUTES = 10        # فاصل 10 دقائق بين كل مقال وآخر
DAYS_BETWEEN_STAGES = 10  # الانتظار 10 أيام قبل نشر الزاوية التالية لنفس المنتج
# ================================================================

client = genai.Client(api_key=GEMINI_API_KEY)
SCOPES = ["https://googleapis.com"]
os.makedirs("pins", exist_ok=True)


def get_font(size=58):
    """تحميل خط احترافي متوافق مع خوادم GitHub Actions وويندوز"""
    font_path = "Roboto-Bold.ttf"
    if not os.path.exists(font_path):
        url = "https://github.com"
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
    """قراءة بيانات المصادقة بأمان من GitHub Secrets (TOKEN_JSON) أو ملف محلي"""
    creds = None
    token_env = os.environ.get("TOKEN_JSON", "").strip()

    if token_env:
        token_info = json.loads(token_env)
        creds = Credentials.from_authorized_user_info(token_info, SCOPES)
    elif os.path.exists("token.json"):
        creds = Credentials.from_authorized_user_file("token.json", SCOPES)

    if not creds or not creds.valid:
        if creds and creds.expired and creds.refresh_token:
            creds.refresh(Request())
            if not token_env and os.path.exists("token.json"):
                with open("token.json", "w") as token:
                    token.write(creds.to_json())
        else:
            raise Exception("TOKEN_JSON غير موجود أو غير صالح في GitHub Secrets!")
    return build("blogger", "v3", credentials=creds)


def run_council_and_generate_content(product_name, stage):
    """تشغيل مداولة المجلس المغلقة لكل منتج قبل كتابة المقال"""
    stage_focus = {
        1: "STAGE 1 (Day 0): PROBLEM & SOLUTION. Focus on a painful beauty/skin problem and position this product as the ultimate luxury at-home solution.",
        2: "STAGE 2 (Day 10): HONEST DEEP-DIVE REVIEW. Research-based analysis of real user feedback, pros & cons, build quality, and whether the high price tag is justified.",
        3: "STAGE 3 (Day 20): SMART COMPARISON & BUYING GUIDE. Compare this luxury product against salon treatments or cheaper alternatives, including a clean HTML comparison table."
    }

    prompt = f"""
    You are simulating a closed-door war room council of 8 elite affiliate marketing experts before generating a high-converting blog post and Pinterest Pin for a luxury US beauty product.

    Product: {product_name}
    Current Campaign Phase: {stage_focus[stage]}

    STEP 1: INTERNAL COUNCIL DELIBERATION (Execute these exact perspectives concisely):
    - [Sam - Long-Tail Keyword Hunter]: Pick ONE high-intent, low-competition US Pinterest long-tail keyword (4-6 words) matching this exact stage.
    - [Devil's Advocate]: Reject generic AI hype! Demand strict Amazon Associates compliance (research-based review, NO fake personal claims) and identify ONE realistic drawback/con of this product to build trust.
    - [Lazy US Customer]: Reject boring intros! Demand to know in 3 seconds: Who is this for, why does it beat cheaper alternatives, and is it worth the money?
    - [Dr. Mark Vance - Pinterest OCR & SEO]: Ensure exact semantic alignment between the Pin overlay text, the Blog Title (Pin Title), and the First Paragraph (Pin Description).
    - [Sarah - Viral CTR Designer]: Craft a scroll-stopping 4-5 word uppercase hook for the Pin image graphic.
    - [Emma & David - US Buyer Psychology & Conversion Copy]: Structure a clean Quick Verdict box, realistic pros/cons, and persuasive buying triggers without any ugly hashtags inside the blog text.
    - [Lucas - Amazon Cookie & Affiliate Strategist]: Ensure strategic CTA placement and natural buyer guidance.

    STEP 2: FINAL MAESTRO OUTPUT
    Based on the council's resolution, return ONLY a valid JSON object (no markdown fences) with these exact keys:
    - "council_summary": Brief 3-sentence log of the key decisions made by Devil's Advocate, Sam, and Emma for this product.
    - "long_tail_keyword": The exact 4-6 word keyword selected by Sam.
    - "pin_seo_title": Search-optimized title for Pinterest RSS (max 88 chars, contains the long-tail keyword naturally, NO clickbait).
    - "pin_seo_first_paragraph": Clean, engaging opening paragraph (NO hashtags, max 350 chars) that hooks the US reader AND works perfectly when Pinterest RSS pulls it as the Pin description.
    - "quick_verdict_who": 1 short sentence on who should buy this.
    - "quick_verdict_pro": 1 short sentence on the #1 standout benefit.
    - "quick_verdict_con": 1 honest, realistic drawback (Devil's Advocate & Emma's rule).
    - "rating": Realistic score like "4.8/5" or "4.7/5".
    - "part1_html": Clean HTML (use <h2>, <h3>, <p>, <ul>, <li> only) covering the core hook, science/features, and real user insights.
    - "part2_html": Clean HTML (use <h2>, <h3>, <p>, <ul>, <li>, <table> only) covering how to use, comparison/value breakdown (include a clean styled HTML comparison table if Stage 3), and final verdict.
    - "overlay_text": Punchy 4-5 word hook for the Pinterest image (ALL CAPS, aligned with OCR keyword).
    - "category": Choose strictly one: luxury_skincare, lip_care, makeup_tools.
    """
    response = client.models.generate_content(
        model="gemini-3.5-flash-lite",
        contents=prompt
    )
    clean_json = response.text.replace("```json", "").replace("```", "").strip()
    return json.loads(clean_json)


def create_luxury_pinterest_image(image_url, overlay_text, rating, output_path, stage):
    """تصميم 3 قوالب بصرية فاخرة عالية التباين (توصية سارة ود. مارك فانس)"""
    headers = {"User-Agent": "Mozilla/5.0"}
    res = requests.get(image_url, headers=headers, timeout=20)
    prod_img = Image.open(BytesIO(res.content)).convert("RGB")

    themes = {
        1: {
            "bg": (22, 22, 26),
            "card_bg": (255, 255, 255),
            "title1": (255, 255, 255),
            "title2": (218, 175, 95),
            "badge": "EXPERT SOLUTION",
            "btn_bg": (218, 175, 95),
            "btn_txt_color": (20, 20, 20),
            "btn_label": "SEE WHY IT WORKS >"
        },
        2: {
            "bg": (248, 243, 236),
            "card_bg": (255, 255, 255),
            "title1": (30, 30, 35),
            "title2": (165, 45, 75),
            "badge": f"RATED {rating} BY USERS",
            "btn_bg": (30, 30, 35),
            "btn_txt_color": (255, 255, 255),
            "btn_label": "READ HONEST REVIEW >"
        },
        3: {
            "bg": (75, 20, 38),
            "card_bg": (255, 255, 255),
            "title1": (255, 255, 255),
            "title2": (245, 210, 140),
            "badge": "LUXURY BUYING GUIDE",
            "btn_bg": (245, 210, 140),
            "btn_txt_color": (45, 10, 20),
            "btn_label": "COMPARE BEFORE BUYING >"
        }
    }
    t = themes.get(stage, themes[1])

    canvas = Image.new("RGB", (1000, 1500), color=t["bg"])
    draw = ImageDraw.Draw(canvas)

    draw.rectangle([28, 28, 972, 1472], outline=t["title2"], width=3)

    font_badge = get_font(30)
    draw.rectangle([280, 65, 720, 115], fill=t["title2"])
    draw.text((500, 90), t["badge"], fill=t["bg"], font=font_badge, anchor="mm")

    font_title = get_font(58)
    words = overlay_text.upper().split()
    mid = max(1, len(words) // 2)
    draw.text((500, 185), " ".join(words[:mid]), fill=t["title1"], font=font_title, anchor="mm")
    draw.text((500, 265), " ".join(words[mid:]), fill=t["title2"], font=font_title, anchor="mm")

    draw.rounded_rectangle([90, 340, 910, 1250], radius=30, fill=t["card_bg"])
    prod_img.thumbnail((760, 760))
    x_offset = (1000 - prod_img.width) // 2
    y_offset = 340 + (910 - prod_img.height) // 2
    canvas.paste(prod_img, (x_offset, y_offset))

    font_btn = get_font(40)
    draw.rounded_rectangle([180, 1310, 820, 1410], radius=15, fill=t["btn_bg"])
    draw.text((500, 1360), t["btn_label"], fill=t["btn_txt_color"], font=font_btn, anchor="mm")

    canvas.save(output_path, quality=95)


def publish_to_blogger(service, council_data, pin_img_url, fallback_img, secondary_img, amazon_link):
    hero_image = pin_img_url if pin_img_url else fallback_img
    keyword = council_data.get("long_tail_keyword", "")
    title = council_data["pin_seo_title"]
    first_para = council_data["pin_seo_first_paragraph"]

    second_image_html = ""
    if pd.notna(secondary_img) and str(secondary_img).strip().startswith("http"):
        second_image_html = f"""
        <div style="text-align:center; margin:25px 0;">
            <a href="{amazon_link}" target="_blank" rel="nofollow sponsored">
                <img src="{secondary_img}" alt="{keyword} details" style="max-width:100%; height:auto; border-radius:12px; box-shadow:0 4px 12px rgba(0,0,0,0.1);"/>
            </a>
        </div>
        """

    full_content = f"""
    <p style="font-size:17px; line-height:1.7; color:#222;">
        {first_para}
    </p>
    <div style="text-align:center; margin:20px 0;">
يُرجى استخدام الرمز البرمجي بحذر.
Quick Verdict ({council_data.get('rating', '4.8/5')})
• Best For: {council_data.get('quick_verdict_who', '')}
• Standout Benefit: {council_data.get('quick_verdict_pro', '')}
• Worth Knowing (Con): {council_data.get('quick_verdict_con', '')}
Check Today's Price on Amazon →



{council_data['part1_html']}
{second_image_html}
{council_data['part2_html']}

Ready to Upgrade Your Routine?
Compare current bundle offers and verified buyer reviews directly on Amazon.
View Latest Price & Reviews on Amazon

Affiliate Disclosure: As an Amazon Associate, I earn from qualifying purchases at no additional cost to you. Our reviews are based on thorough product research and verified customer feedback.
"""
    label_map = {
        "luxury_skincare": "Luxury-Skincare",
        "lip_care": "Lip-Care",
        "makeup_tools": "Makeup-Tools"
    }

category = council_data.get("category", "luxury_skincare").lower()
main_label = label_map.get(category, "Luxury-Skincare")
post_body = {
"kind": "blogger#post",
"title": title,
"content": full_content,
"labels": [main_label, "Luxury Beauty", "Amazon Finds"]
}
post = service.posts().insert(blogId=BLOG_ID, body=post_body, isDraft=False).execute()
return post["url"]
def run_daily_schedule():
 blogger_service = get_blogger_service()
df = pd.read_csv("products.csv")
if "stage" not in df.columns:
df["stage"] = 0
if "last_posted" not in df.columns:
df["last_posted"] = ""
df["stage"] = df["stage"].fillna(0).astype(int)
df["last_posted"] = df["last_posted"].fillna("").astype(str)
today = datetime.now()
published_count = 0
for index, row in df.iterrows():
if published_count >= POSTS_PER_DAY:
break
current_stage = row["stage"]
if current_stage >= 3:
continue
is_eligible = False
if current_stage == 0:
is_eligible = True
else:
try:
last_date = datetime.strptime(row["last_posted"].strip(), "%Y-%m-%d")
if (today - last_date).days >= DAYS_BETWEEN_STAGES:
is_eligible = True
except Exception:
is_eligible = True
if not is_eligible:
continue
next_stage = current_stage + 1
print("\n==================================================")
print(f"🚀 [{published_count+1}/{POSTS_PER_DAY}] بدء جلسة المجلس للمنتج: {row['product_name']} (المرحلة {next_stage}/3)")
try:
council_data = run_council_and_generate_content(row["product_name"], next_stage)
print(f"🏛️ قرار المجلس: {council_data.get('council_summary', '')}")
print(f"🔑 الكلمة المفتاحية المستهدفة: {council_data.get('long_tail_keyword', '')}")
img_cols = ["image_url", "image_url_2", "image_url_3"]
chosen_img = row["image_url"]
for offset in range(3):
col_name = img_cols[(next_stage - 1 + offset) % 3]
if col_name in df.columns and pd.notna(row[col_name]) and str(row[col_name]).strip().startswith("http"):
chosen_img = str(row[col_name]).strip()
break
secondary_img = row["image_url_2"] if ("image_url_2" in df.columns and chosen_img != row.get("image_url_2")) else ""
img_filename = f"pins/prod_{index+1}stage{next_stage}.jpg"
create_luxury_pinterest_image(
chosen_img,
council_data["overlay_text"],
council_data.get("rating", "4.8/5"),
img_filename,
next_stage
)
pin_img_url = f"githubusercontent.com{GITHUB_REPO}/{GITHUB_BRANCH}/{img_filename}"
print(f"🖼️ رابط الصورة الطولية الرسمي: {pin_img_url}")
new_blog_url = publish_to_blogger(
blogger_service,
council_data,
pin_img_url,
chosen_img,
secondary_img,
row["amazon_link"]
)
print(f"✅ تم النشر بنجاح على بلوجر: {new_blog_url}")
df.at[index, "stage"] = next_stage
df.at[index, "last_posted"] = today.strftime("%Y-%m-%d")
df.to_csv("products.csv", index=False)
published_count += 1
if published_count < POSTS_PER_DAY:
print(f"⏳ انتظار {DELAY_MINUTES} دقائق قبل المقال التالي...")
time.sleep(DELAY_MINUTES * 60)
except Exception as e:
print(f"❌ حدث خطأ مع {row['product_name']}: {e}")
if published_count == 0:
print("ℹ️ لا توجد منتجات مستحقة للنشر اليوم.")
if name == "main":
run_daily_schedule()
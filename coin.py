#!/usr/bin/env python3
"""AliExpress daily coin check-in on the owner's own account (GitHub Actions).

Two stages, because each storefront has its own check-in:
  1. Korea on a desktop browser  -> collect, screenshot the Korean page.
  2. France on a phone browser   -> collect, screenshot the French page.
Each stage also has its own coin page: the desktop host serves
/p/coin-pc-index/index.html, the phone host m.aliexpress.com serves
/p/coin-index/index.html (coin-pc-index is a 404 there).
Then the account is put back to Morocco / English / MAD and both screenshots
are sent to Telegram with what each stage added and the balance.

The ship-to country is switched with the site's own selector and picked by the
country flag class, so it works whatever language the page is in. The balance
read is best effort and never fails the run.

After the check-in the script works the "Gagner plus de pièces" sheet: it reads
every task row (name, button, N/M badge, done state), claims what is claimable,
opens each task that has a start button, and finishes the ones with an N/M badge
by tapping the items they ask for, dwelling on each opened item so the visit
counts, then coming back to the sheet and re-reading the badge. Games, feedback,
installs and anything that would spend money are skipped, and a task that cannot
be opened or re-read never stops the rest.

Collecting is the hard part: the check-in button is not always a real <button>,
its label differs per language, and on the phone layout the card can sit inside
an iframe or a shadow root. So collect_stage() tries four strategies in order,
never stops on a failed click, and clicks the way a person does (pointer travel,
hover, press, release) because the card has been seen to credit a human click
and ignore a scripted one. Every attempt is verified by polling the balance for
up to 20s, and if the card is still there with the balance unmoved the page is
reloaded once with a fresh mtop token before trying again.
"""
import json
import os
import re
import sys
import time
import unicodedata
import urllib.parse
import urllib.request

from playwright.sync_api import sync_playwright

BASE = "https://www.aliexpress.com"
COIN_PATH = "/p/coin-pc-index/index.html"

# The phone host has its own coin page: the desktop path is a 404 there, while
# /p/coin-index/index.html renders the mobile check-in card. _immersiveMode is
# what the site appends itself when it sends a phone to this page, and from=pc302
# keeps the attribution the mobile build expects.
MOBILE_BASE = "https://m.aliexpress.com"
MOBILE_COIN_PATH = "/p/coin-index/index.html"
MOBILE_COIN_QUERY = "?_immersiveMode=true&from=pc302"

# How long a click gets to show up in the balance before the next strategy runs.
BALANCE_POLL_S = 20.0
BALANCE_POLL_EVERY_S = 2.0

# The mtop H5 token pair the check-in API signs its calls with.
MTOP_TOKEN_COOKIES = ("_m_h5_tk", "_m_h5_tk_enc")

DESKTOP_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
MOBILE_UA = (
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) "
    "AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1"
)

RAW_COOKIES = os.environ.get("ALIEXPRESS_COOKIES", "").strip()
STATE_JSON = os.environ.get("ALIEXPRESS_STORAGE_STATE", "").strip()
TG_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TG_CHAT = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

HEADER_FLAG = (
    "() => {"
    "const f = document.querySelector('.ship-to--menuItem--WdBDsYl .country-flag-y2023')"
    " || document.querySelector('.country-flag-y2023');"
    "return f ? String(f.className) : '';}"
)
OPEN_PANEL = (
    "() => {"
    "const f = document.querySelector('.ship-to--menuItem--WdBDsYl .country-flag-y2023')"
    " || document.querySelector('.country-flag-y2023');"
    "if (!f) return 'no-flag';"
    "let t = f;"
    "for (let i = 0; i < 6 && t; i++) {"
    " if (t.tagName === 'BUTTON' || t.getAttribute('aria-label') || t.getAttribute('role') === 'button') break;"
    " t = t.parentElement;}"
    "(t || f).click();"
    "return 'clicked';}"
)

# Labels the check-in button carries across the storefronts the script visits.
# "Get" is deliberately left out of the role/text strategies: on a coin page it
# also labels coupon and app banners, so it is only tried by the DOM walk, and
# there only inside a card that looks like a check-in card.
COLLECT_LABELS = ("Collect", "Recevoir", "Réclamer", "Reclamer", "Claim", "Collecter", "받기")
COLLECT_LABELS_JS = COLLECT_LABELS + ("Get",)

COLLECT_NAME_RE = re.compile(
    r"^\s*(collect|recevoir|réclamer|reclamer|claim|collecter|받기)\s*$",
    re.IGNORECASE,
)

# Exact-text fallbacks, restricted to things that are actually clickable, so a
# heading such as "Coins — Collect, shop and save" can never be the target.
TEXT_IS_SELECTORS = tuple(
    sel
    for label in COLLECT_LABELS
    for sel in (
        f'button:text-is("{label}")',
        f'[role="button"]:text-is("{label}")',
        f'[class*="btn"]:text-is("{label}")',
        f'a:text-is("{label}")',
        f'button:text-matches("^\\s*{re.escape(label)}\\s*$", "i")',
        f'[role="button"]:text-matches("^\\s*{re.escape(label)}\\s*$", "i")',
    )
)

# Walk the document (plus open shadow roots), score every element whose whole
# text is one of the labels, and mark the best candidate's clickable ancestor.
FIND_COLLECT_JS = r"""
(payload) => {
  const labels = (payload && payload.labels) || [];
  const allowPlus = !!(payload && payload.plus);
  const doMark = !(payload && payload.mark === false);
  const ZW = /[\u200b\u200c\u200d\u2060\ufeff\u00ad]/g;
  const norm = (s) => String(s == null ? '' : s).replace(ZW, '').replace(/\s+/g, ' ').trim();
  const fold = (s) => norm(s).toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g, '');
  const wanted = new Set(labels.map(fold));
  const HINT = /check[\s-]?in|streak|s[ée]rie|aujourd|today|jours|day|coins?|pi[èe]ces|받기|코인/i;
  const HEAD_TAG = /^H[1-6]$/;
  const HEAD_CLS = /(^|[\s_-])(title|heading|header|subtitle|h[1-6])([\s_-]|$)/i;
  const BTN_CLS = /(^|[\s_-])(btn|button)([\s_-]|$)/i;
  const SKIP_TAG = /^(HTML|BODY|HEAD|SCRIPT|STYLE|NOSCRIPT|TEMPLATE)$/;

  const attr = (el, name) => {
    try { return (el && el.getAttribute && el.getAttribute(name)) || ''; } catch (e) { return ''; }
  };
  const els = [];
  const seen = new Set();
  const walk = (root, depth) => {
    if (!root || depth > 8) return;
    let list = [];
    try { list = root.querySelectorAll('*'); } catch (e) { return; }
    for (const el of list) {
      if (seen.has(el)) continue;
      seen.add(el);
      els.push(el);
      if (el.shadowRoot) walk(el.shadowRoot, depth + 1);
    }
  };
  walk(document, 0);
  for (const el of els) {
    try { if (el.hasAttribute('data-coinbot-target')) el.removeAttribute('data-coinbot-target'); } catch (e) {}
  }

  const clickableOf = (el) => {
    let t = el;
    for (let i = 0; i < 6 && t; i++, t = t.parentElement) {
      const tag = (t.tagName || '').toUpperCase();
      const role = attr(t, 'role');
      const cls = attr(t, 'class');
      if (tag === 'BUTTON' || tag === 'A' || role === 'button' || BTN_CLS.test(cls)) return t;
    }
    return null;
  };
  const hintNear = (el) => {
    let t = el;
    for (let i = 0; i < 8 && t; i++, t = t.parentElement) {
      const tag = (t.tagName || '').toUpperCase();
      if (tag === 'BODY' || tag === 'HTML') break;
      if (HINT.test(norm(t.innerText || t.textContent || ''))) return true;
    }
    return false;
  };
  const textOf = (el) => norm(el.innerText || el.textContent || '');

  let best = null;
  const consider = (el, target, score, via) => {
    if (!best || score > best.score) best = { el: el, target: target, score: score, via: via };
  };

  for (const el of els) {
    const tag = (el.tagName || '').toUpperCase();
    if (!tag || SKIP_TAG.test(tag) || HEAD_TAG.test(tag)) continue;
    if (el.childElementCount > 6) continue;
    const cheap = norm(el.textContent || '');
    if (!cheap || cheap.length > 60) continue;
    const txt = textOf(el);
    if (!txt || txt.length > 40) continue;
    if (!wanted.has(fold(txt))) continue;
    const cls = attr(el, 'class');
    if (HEAD_CLS.test(cls)) continue;
    const ft = fold(txt);
    const hint = hintNear(el);
    // "Get" also labels coupon and app banners, so it only counts inside a
    // card that looks like a check-in card.
    if (ft === 'get' && !hint) continue;
    const target = clickableOf(el);
    let score = 0;
    if (target) {
      const ttag = (target.tagName || '').toUpperCase();
      const trole = attr(target, 'role');
      const tcls = attr(target, 'class');
      if (ttag === 'BUTTON' || trole === 'button') score += 6;
      else if (BTN_CLS.test(tcls)) score += 4;
      else score += 2;
      if (HEAD_CLS.test(tcls)) score -= 6;
    } else {
      score -= 2;
    }
    if (hint) score += 4;
    let sameChild = false;
    for (const ch of el.children || []) {
      if (fold(textOf(ch)) === ft) { sameChild = true; break; }
    }
    if (sameChild) score -= 1;
    consider(el, target || el, score, 'label');
  }

  if (!best && allowPlus) {
    for (const el of els) {
      const tag = (el.tagName || '').toUpperCase();
      if (!tag || SKIP_TAG.test(tag)) continue;
      if (el.childElementCount > 6) continue;
      const cheap = norm(el.textContent || '');
      if (!/^\+\s*\d{1,4}$/.test(cheap)) continue;
      const txt = textOf(el);
      if (!/^\+\s*\d{1,4}$/.test(txt)) continue;
      let card = el;
      for (let i = 0; i < 6 && card; i++) {
        card = card.parentElement;
        if (!card) break;
        const ct = norm(card.innerText || card.textContent || '');
        if (ct.length > 800) break;
        if (!HINT.test(ct)) continue;
        const cand = card.querySelector('button, [role="button"], [class*="btn"], [class*="button"]');
        if (cand && cand !== el && norm(cand.innerText || cand.textContent || '').length <= 24) {
          consider(el, cand, 5, 'plus');
          break;
        }
      }
    }
  }

  if (!best) return { ok: false };
  const target = best.target || best.el;
  if (doMark) {
    try { target.setAttribute('data-coinbot-target', '1'); } catch (e) { return { ok: false }; }
  }
  return {
    ok: true,
    via: best.via,
    text: textOf(best.el).slice(0, 40),
    targetTag: (target.tagName || '').toUpperCase(),
    targetClass: attr(target, 'class').slice(0, 80),
    score: best.score
  };
}
"""


def log(msg):
    print(msg, flush=True)


def tg_send_photo(text, path):
    if not (TG_TOKEN and TG_CHAT):
        log("telegram: not configured, skipping")
        return
    try:
        if not (path and os.path.exists(path)):
            tg_send_text(text)
            return
        boundary = "----coinbot"
        with open(path, "rb") as fh:
            photo = fh.read()
        body = b""
        for name, value in (("chat_id", TG_CHAT), ("caption", text[:1000])):
            body += (
                f"--{boundary}\r\nContent-Disposition: form-data; "
                f'name="{name}"\r\n\r\n{value}\r\n'
            ).encode()
        body += (
            f"--{boundary}\r\nContent-Disposition: form-data; "
            'name="photo"; filename="coins.png"\r\n'
            "Content-Type: image/png\r\n\r\n"
        ).encode() + photo + f"\r\n--{boundary}--\r\n".encode()
        req = urllib.request.Request(
            f"https://api.telegram.org/bot{TG_TOKEN}/sendPhoto",
            data=body,
            headers={"Content-Type": f"multipart/form-data; boundary={boundary}"},
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            log(f"telegram photo ({path}): {resp.status}")
    except Exception as exc:  # noqa: BLE001
        log(f"telegram photo failed: {exc}")


def tg_send_text(text):
    if not (TG_TOKEN and TG_CHAT):
        return
    try:
        data = urllib.parse.urlencode({"chat_id": TG_CHAT, "text": text[:4000]}).encode()
        req = urllib.request.Request(
            f"https://api.telegram.org/bot{TG_TOKEN}/sendMessage", data=data
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            log(f"telegram text: {resp.status}")
    except Exception as exc:  # noqa: BLE001
        log(f"telegram text failed: {exc}")


def parse_cookies():
    if STATE_JSON:
        return json.loads(STATE_JSON).get("cookies", [])
    if not RAW_COOKIES:
        raise SystemExit("ALIEXPRESS_COOKIES secret is empty")
    raw = RAW_COOKIES.strip()
    if raw.startswith("[") or raw.startswith("{"):
        data = json.loads(raw)
        if isinstance(data, dict):
            data = data.get("cookies", [])
        out = []
        for c in data:
            if not isinstance(c, dict) or not c.get("name"):
                continue
            out.append(
                {
                    "name": c["name"],
                    "value": str(c.get("value", "")),
                    "domain": c.get("domain") or ".aliexpress.com",
                    "path": c.get("path") or "/",
                }
            )
        return out
    raw = raw.replace("\n", " ")
    if raw.lower().startswith("cookie:"):
        raw = raw.split(":", 1)[1]
    cookies = []
    for part in raw.split(";"):
        if "=" not in part:
            continue
        name, value = part.strip().split("=", 1)
        if name:
            cookies.append(
                {"name": name, "value": value, "domain": ".aliexpress.com", "path": "/"}
            )
    return cookies


def header_flag(page):
    try:
        return page.evaluate(HEADER_FLAG) or ""
    except Exception:  # noqa: BLE001
        return ""


def ship_country(page):
    m = re.search(r"country-flag-y2023\s+([A-Z]{2})", header_flag(page))
    return m.group(1) if m else ""


def cookie_region(ctx):
    for c in ctx.cookies():
        if c.get("name") == "aep_usuc_f":
            return c.get("value", "")
    return ""


def rewrite_region_cookie(ctx, region, currency, locale, site):
    parts = [p for p in cookie_region(ctx).split("&") if "=" in p]
    kept = [p for p in parts if p.split("=", 1)[0] not in ("region", "c_tp", "b_locale", "site")]
    kept += [f"site={site}", f"region={region}", f"c_tp={currency}", f"b_locale={locale}"]
    value = "&".join(kept)
    log(f"  aep_usuc_f -> {value}")
    ctx.add_cookies(
        [{"name": "aep_usuc_f", "value": value, "domain": ".aliexpress.com", "path": "/"}]
    )


def coins_url(suffix="", mobile=False):
    """The coin page for the layout in use. The desktop URL is unchanged; the
    phone host gets its own path and its own query, and a suffix (region
    parameters) is appended to the query that is already there."""
    if not mobile:
        return f"{BASE}{COIN_PATH}{suffix}"
    url = f"{MOBILE_BASE}{MOBILE_COIN_PATH}{MOBILE_COIN_QUERY}"
    if suffix:
        url += "&" + suffix.lstrip("?&")
    return url


def open_coins(page, suffix="", wait_ms=8000, mobile=False):
    url = coins_url(suffix, mobile)
    log(f"GET {url}")
    try:
        page.goto(url, wait_until="domcontentloaded", timeout=90000)
    except Exception as exc:  # noqa: BLE001
        log(f"  navigation failed: {exc}")
    page.wait_for_timeout(wait_ms)
    log(f"  page: {page.url} | {page.title()!r} | ship-to={ship_country(page) or '?'}")


def money_text(page):
    for sel in (".mycoin-content-right-money", "[class*='mycoin'] [class*='money']",
                "[class*='aecoin-marqueeList']"):
        try:
            el = page.locator(sel)
            if el.count():
                return " ".join(el.first.inner_text().split())
        except Exception:  # noqa: BLE001
            continue
    return ""


def read_balance_card(page):
    """Read the number in the 'My coins' card. Language-proof fallback to the
    odometer: the card is plain text, so it never miscounts the digits."""
    try:
        return page.evaluate("""(() => {
          const els = [...document.querySelectorAll('div,span,a,p')];
          const hit = els.find(e => {
            const t = (e.innerText || '').trim();
            return t === 'My coins' || t === 'Coins' || t === '\u0643\u0648\u064a\u0646\u0632'
              || t.startsWith('My coins') || t.startsWith('Coins');
          });
          if (hit) {
            let card = hit.parentElement;
            for (let i = 0; i < 5 && card; i++) {
              const t = card.innerText || '';
              if (/\d{1,6}/.test(t)) break;
              card = card.parentElement;
            }
            if (card) {
              const m = (card.innerText || '').match(/(?:^|\n)\s*(\d{1,6})\s*(?:\n|$)/);
              if (m) return parseInt(m[1], 10);
            }
          }
          const body = document.body ? (document.body.innerText || '') : '';
          const bm = body.match(/My coins[\s\S]{0,120}?(\d{1,6})/);
          return bm ? parseInt(bm[1], 10) : null;
        })()""")
    except Exception:  # noqa: BLE001
        return None


def read_balance(page):
    """Desktop layout: .number-scroll-column, least significant digit first.
    Phone layout (m. site): [class*=aecoin-digitRollContainer], most significant
    first. Both are odometers, so read the digit that is actually in view."""
    card = read_balance_card(page)
    if isinstance(card, int) and card > 0:
        log(f"  balance from the My coins card: {card}")
        return card
    try:
        cols = page.locator('[class*="aecoin-digitRollContainer"]')
        if cols.count():
            digits = []
            for i in range(cols.count()):
                col = cols.nth(i)
                box = col.bounding_box()
                found = ""
                if box:
                    for d in col.locator('[class*="aecoin-digitItem"]').all():
                        b = d.bounding_box(timeout=2000)
                        if not b:
                            continue
                        cy = b["y"] + b["height"] / 2
                        if box["y"] + 1 < cy < box["y"] + box["height"] - 1:
                            found = d.inner_text().strip()
                digits.append(found)
            log(f"  phone odometer digits: {digits}")
            if digits and all(x.isdigit() and len(x) == 1 for x in digits):
                return int("".join(digits))
    except Exception as exc:  # noqa: BLE001
        log(f"  phone balance read failed: {exc}")
    try:
        view_loc = page.locator(".number-scroll-view")
        if not view_loc.count():
            return None
        cols = page.locator(".number-scroll-column")
        n = cols.count()
        if not n:
            return None
        view = view_loc.first.bounding_box(timeout=3000)
        if not view:
            return None
        digits = []
        for i in range(n):
            col = cols.nth(i)
            found = ""
            for d in col.locator(".number-scroll-digit").all():
                b = d.bounding_box(timeout=2000)
                if not b:
                    continue
                cy = b["y"] + b["height"] / 2
                if view["y"] + 1 < cy < view["y"] + view["height"] - 1:
                    found = d.inner_text().strip()
            digits.append(found)
        digits.reverse()
        log(f"  odometer digits: {digits}")
        if digits and all(x.isdigit() and len(x) == 1 for x in digits):
            return int("".join(digits))
    except Exception as exc:  # noqa: BLE001
        log(f"  balance read failed: {exc}")
    return None


def poll_balance(page, before, timeout_s=None, interval_s=BALANCE_POLL_EVERY_S):
    """Wait for the click to land instead of guessing one fixed delay.

    A credited check-in shows up in the page's own state: the odometer rolls and
    the card swaps to its collected form. Polling the balance catches that
    whenever it happens, so a slow round trip no longer reads as a refusal and
    a refusal no longer gets the benefit of the doubt. With no readable starting
    balance there is nothing to compare, so the wait is short and the caller
    falls back to the button-gone check."""
    if timeout_s is None:
        timeout_s = BALANCE_POLL_S if before is not None else 6.0
    deadline = time.monotonic() + timeout_s
    last = before
    reads = 0
    while True:
        page.wait_for_timeout(int(interval_s * 1000))
        reads += 1
        now = read_balance(page)
        if now is not None:
            last = now
            if before is not None and now > before:
                log(f"    balance moved after {reads} poll(s): {before} -> {now}")
                return now
        if time.monotonic() >= deadline:
            log(f"    balance poll: no change in {reads} poll(s) over {timeout_s:.0f}s "
                f"(last={last})")
            return last


def streak_of(page):
    try:
        body = page.inner_text("body")
    except Exception:  # noqa: BLE001
        return None
    m = re.search(r"([0-9]{1,4})\s*일\s*연속", body) or re.search(r"([0-9]{1,4})\s*day streak", body)
    if not m:
        m = re.search(r"([0-9]{1,4})\s*jours?\s*(?:de\s*suite|consécutifs?)", body)
    return int(m.group(1)) if m else None


def try_ui_switch(page, flag_code, lang_text=None):
    log("  opening the region panel")
    try:
        page.evaluate(OPEN_PANEL)
    except Exception as exc:  # noqa: BLE001
        log(f"  could not open the panel: {exc}")
        return False
    page.wait_for_timeout(3000)
    combos = page.locator('[role="combobox"][aria-controls^="nano-ship-to-select"]')
    n = combos.count()
    log(f"  panel comboboxes: {n}")
    if n < 1:
        return False
    if combos.nth(0).get_attribute("aria-expanded") != "true":
        combos.nth(0).click()
    page.wait_for_timeout(2000)
    opt = page.locator(
        f'[id^="nano-ship-to-select"] [role="option"]:has(.country-flag-y2023.{flag_code})'
    ).first
    if not opt.count():
        log(f"  no option with the {flag_code} flag")
        page.keyboard.press("Escape")
        return False
    log(f"  ship-to option: {' '.join(opt.inner_text().split())!r}")
    opt.click()
    page.wait_for_timeout(2500)
    if lang_text:
        idx = None
        total = combos.count()
        for i in range(total):
            aria = combos.nth(i).get_attribute("aria-label") or ""
            if re.search(r"language|langue|sprache|idioma|언어|语言", aria, re.IGNORECASE):
                idx = i
                break
        if idx is None and total > 1:
            idx = 1
        if idx is not None:
            if combos.nth(idx).get_attribute("aria-expanded") != "true":
                combos.nth(idx).click()
            page.wait_for_timeout(1500)
            lang = page.locator(
                f'[id^="nano-ship-to-select"] [role="option"]:has-text("{lang_text}")'
            ).first
            if lang.count():
                lang.click()
                page.wait_for_timeout(1500)
                log(f"  language option: {lang_text}")
            else:
                log(f"  no language option {lang_text!r}")
    save = page.locator('div[class*="saveBtn"]').first
    if save.count():
        save.click()
        page.wait_for_timeout(6000)
        log("  panel saved")
    else:
        log("  no save button")
    return True


def switch_country(page, ctx, flag_code, name, region, currency, locale):
    """Three routes in order; after each one the header flag must match."""
    log(f"switching ship-to to {name} ({flag_code})")
    log(" route 1: region cookie + reload")
    rewrite_region_cookie(ctx, region, currency, locale, "glo")
    open_coins(page)
    if ship_country(page) == flag_code:
        log("  route 1 worked")
        return "cookie"

    log(" route 2: URL parameters")
    open_coins(page, f"?region={region}&shipCountry={flag_code}&currency={currency}&locale={locale}")
    if ship_country(page) == flag_code:
        log("  route 2 worked")
        return "url"

    log(" route 3: the site's own ship-to selector")
    try:
        page.goto(f"{BASE}/", wait_until="domcontentloaded", timeout=90000)
        page.wait_for_timeout(5000)
    except Exception as exc:  # noqa: BLE001
        log(f"  home page failed: {exc}")
    try_ui_switch(page, flag_code)
    open_coins(page)
    if ship_country(page) == flag_code:
        log("  route 3 worked")
        return "ui"
    log(f"  all routes failed; ship-to is {ship_country(page) or '?'}")
    return None


def find_collect(page, labels=COLLECT_LABELS_JS, plus=False, mark=True):
    """Mark the best check-in candidate in the first frame that has one."""
    for frame in page.frames:
        try:
            info = frame.evaluate(
                FIND_COLLECT_JS, {"labels": list(labels), "plus": plus, "mark": mark}
            )
        except Exception as exc:  # noqa: BLE001
            log(f"    frame scan failed ({frame.url[:60]!r}): {exc}")
            continue
        if info and info.get("ok"):
            return frame, info
    return None, None


def page_alive(page):
    """True when the coin page actually rendered something, so a missing
    button means 'already collected' and not 'the page never loaded'."""
    try:
        return len(page.inner_text("body") or "") > 200
    except Exception:  # noqa: BLE001
        return False


def human_click(page, locator, label=""):
    """Click the way a hand does: bring the element into view, travel to it in a
    few steps, hover, press, hold for a moment, release.

    A plain locator.click() lands on the element in one jump with no pointer
    path and no press duration. On the coin check-in card that difference has
    been visible: a person's click credits the coins, a scripted one on the same
    card does not. This is still a real pointer through the browser, just with
    the approach and the timing a person produces.

    Returns False when the element cannot be aimed at (no box, or outside the
    viewport after scrolling), so the caller can fall back to locator.click()."""
    try:
        locator.scroll_into_view_if_needed(timeout=5000)
    except Exception:  # noqa: BLE001
        pass
    try:
        box = locator.bounding_box()
    except Exception as exc:  # noqa: BLE001
        log(f"    human click: no box ({exc})")
        return False
    if not box or box["width"] < 2 or box["height"] < 2:
        log("    human click: the element has no usable box")
        return False
    vp = page.viewport_size or {"width": 1280, "height": 800}
    cx = box["x"] + box["width"] / 2
    cy = box["y"] + box["height"] / 2
    if not (1 <= cx <= vp["width"] - 1 and 1 <= cy <= vp["height"] - 1):
        log(f"    human click: target ({cx:.0f}, {cy:.0f}) is outside the viewport")
        return False
    # Approach from below-left, like a hand coming up to the button.
    ax = min(max(cx - 90, 2), vp["width"] - 2)
    ay = min(max(cy + 70, 2), vp["height"] - 2)
    try:
        page.mouse.move(ax, ay)
        page.wait_for_timeout(150)
        page.mouse.move((ax + cx) / 2, (ay + cy) / 2, steps=10)
        page.wait_for_timeout(120)
        page.mouse.move(cx, cy, steps=8)
        page.wait_for_timeout(220)  # hover: the card reacts before the press
        page.mouse.down()
        page.wait_for_timeout(110)  # a hand holds the button down for a moment
        page.mouse.up()
    except Exception as exc:  # noqa: BLE001
        log(f"    human click failed: {exc}")
        return False
    log(f"    human click at ({cx:.0f}, {cy:.0f}){label}")
    return True


def click_marked(frame, marker="data-coinbot-target"):
    loc = frame.locator(f'[{marker}="1"]')
    try:
        n = loc.count()
    except Exception as exc:  # noqa: BLE001
        log(f"    marked locator failed: {exc}")
        return False
    if not n:
        return False
    first = loc.first
    if human_click(frame.page, first):
        return True
    try:
        first.click(timeout=8000)
        return True
    except Exception as exc:  # noqa: BLE001
        log(f"    pointer click failed: {exc}")
    try:
        ok = frame.evaluate(
            "(marker) => {"
            "const els = [...document.querySelectorAll('[' + marker + '=\"1\"]')];"
            "if (!els.length) return false;"
            "els[0].click();"
            "return true;}", marker
        )
        if ok:
            log("    JS .click() fallback used")
            return True
    except Exception as exc:  # noqa: BLE001
        log(f"    JS click failed: {exc}")
    return False


def strat_role(page):
    """Real buttons only, exact case-insensitive accessible name."""
    try:
        loc = page.get_by_role("button", name=COLLECT_NAME_RE)
        n = loc.count()
    except Exception as exc:  # noqa: BLE001
        log(f"    role lookup failed: {exc}")
        return None
    if not n:
        log("    role=button: no exact-name match")
        return None
    log(f"    role=button exact name: {n} match(es)")
    for i in range(min(n, 3)):
        if human_click(page, loc.nth(i), f" (role-button #{i})"):
            return f"role-button #{i}"
        try:
            loc.nth(i).click(timeout=8000)
            return f"role-button #{i}"
        except Exception as exc:  # noqa: BLE001
            log(f"    role click #{i} failed: {exc}")
    return None


def strat_exact_text(page):
    """Exact-text fallbacks on clickable elements; keep going after a failure."""
    for sel in TEXT_IS_SELECTORS:
        try:
            loc = page.locator(sel)
            n = loc.count()
        except Exception:  # noqa: BLE001
            continue
        if not n:
            continue
        log(f"    {sel!r}: {n} match(es)")
        if human_click(page, loc.first, f" ({sel!r})"):
            return sel
        try:
            loc.first.click(timeout=8000)
            return sel
        except Exception as exc:  # noqa: BLE001
            log(f"    click failed for {sel!r}: {exc}")
            continue
    return None


def strat_dom(page, plus=False):
    """DOM walk over the page and every frame, shadow roots included."""
    frame, info = find_collect(page, labels=() if plus else COLLECT_LABELS_JS, plus=plus, mark=True)
    if not frame:
        log("    dom walk: no candidate")
        return None
    host = frame.url.split("/")[2] if "//" in frame.url else frame.url
    log(f"    dom walk found {info} in {host!r}")
    if click_marked(frame):
        return f"dom-walk[{info.get('via')}] {info.get('text')!r}@{host}"
    return None


def refresh_mtop_token(ctx):
    """Expire the mtop H5 token cookies so the page asks for a new one.

    The check-in API signs every call with the _m_h5_tk token, and a stale token
    makes the API answer FAIL_SYS_TOKEN_EXOIRED while the page itself still looks
    healthy: the click goes through, nothing credits, nothing says why. Clearing
    the pair and reloading makes the page fetch a fresh token on its next call.

    Only the two token cookies are touched (empty value, expired in 1970), so the
    session, the region cookie and everything else stay exactly as they were."""
    try:
        cookies = ctx.cookies()
    except Exception as exc:  # noqa: BLE001
        log(f"  could not read cookies for the mtop token refresh: {exc}")
        return 0
    stale = [c for c in cookies if c.get("name") in MTOP_TOKEN_COOKIES]
    if not stale:
        log("  no mtop token cookies to expire")
        return 0
    expired = []
    for c in stale:
        dead = {
            "name": c["name"],
            "value": "",
            "domain": c.get("domain") or ".aliexpress.com",
            "path": c.get("path") or "/",
            "expires": 1,
        }
        try:
            ctx.add_cookies([dead])
            expired.append(f"{c['name']}@{dead['domain']}")
        except Exception as exc:  # noqa: BLE001
            log(f"  could not expire {c['name']} on {dead['domain']}: {exc}")
    if expired:
        log(f"  expired mtop token cookies: {', '.join(sorted(set(expired)))}")
    return len(expired)


def collect_stage(page, shot_path, label, mobile=False):
    """Read the balance, collect the check-in, screenshot, read again.

    Every strategy is tried in order, a failed click no longer ends the search,
    and each attempt is checked against the balance by polling it for up to 20s,
    so a click the page answers slowly is not mistaken for a refused one. When
    the card is still there and the balance has not moved, the coins page is
    reloaded once with a fresh mtop token and the strategies run a second time.
    """
    before = read_balance(page)
    money_before = money_text(page)
    log(f"[{label}] before: balance={before} money={money_before!r}")

    strategies = (
        ("role-button", lambda: strat_role(page)),
        ("exact-text", lambda: strat_exact_text(page)),
        ("dom-walk", lambda: strat_dom(page)),
        ("plus-badge", lambda: strat_dom(page, plus=True)),
    )

    attempts = []
    clicked = False
    collected = False
    verified = ""

    for round_no in (1, 2):
        for name, fn in strategies:
            if collected:
                break
            log(f"[{label}] try {name} (round {round_no})")
            desc = None
            try:
                desc = fn()
            except Exception as exc:  # noqa: BLE001
                log(f"[{label}] {name} raised: {exc}")
            if not desc:
                log(f"[{label}] {name}: nothing clicked")
                continue
            clicked = True
            attempts.append(f"r{round_no}:{name}")
            log(f"[{label}] clicked via {desc}; watching the balance")
            after = poll_balance(page, before)
            if before is not None and after is not None:
                if after > before:
                    collected = True
                    verified = "balance"
                    log(f"[{label}] balance {before} -> {after}")
                    break
                log(f"[{label}] balance still {after}, next strategy")
            else:
                frame, info = find_collect(page, mark=False)
                if frame is None and page_alive(page):
                    collected = True
                    verified = "button-gone"
                    log(f"[{label}] balance unreadable but the collect button is gone")
                    break
                log(f"[{label}] balance unreadable and the button is still there")
        if collected:
            break
        if round_no == 1:
            alive = page_alive(page)
            card = find_collect(page, mark=False)[1] is not None
            if not card and alive:
                log(f"[{label}] the check-in card is gone, nothing left to click")
                break
            log(f"[{label}] nothing collected yet (card={card}, alive={alive}); "
                "reloading the coins page with a fresh mtop token")
            refresh_mtop_token(page.context)
            open_coins(page, mobile=mobile)
            page.wait_for_timeout(2000)
            if before is None:
                before = read_balance(page)
                log(f"[{label}] balance after reload: {before}")

    if shot_path:
        log(f"[{label}] screenshot on: {page.url} | {page.title()!r}")
        page.screenshot(path=shot_path)
        log(f"[{label}] screenshot saved as {shot_path}")

    after = read_balance(page)
    money_after = money_text(page)
    streak = streak_of(page)
    still_there = find_collect(page, mark=False)[1] is not None
    log(f"[{label}] after: balance={after} money={money_after!r} streak={streak} "
        f"still_there={still_there} collected={collected} ({verified or 'no'}) attempts={attempts}")
    return {
        "clicked": clicked,
        "collected": collected,
        "verified": verified,
        "before": before,
        "after": after,
        "money": money_after or money_before,
        "streak": streak,
        "country": ship_country(page),
        "attempts": attempts,
        "still_there": still_there,
    }


EARN_TITLES = (
    "Gagner plus de pièces",
    "Gagnez plus de pièces",
    "Gagner des pièces",
    "Earn more coins",
    "Get more coins",
    "Earn coins",
    "Ganhe mais moedas",
    "코인 더 받기",
    "코인 더 모으기",
)

# --------------------------------------------------------------- earn sheet
#
# "Gagner plus de pièces" is a modal on the coins page with one row per task: a
# title, a subtitle, a +N amount, sometimes a progress badge (N/M), and a button
# on the right. The button reads "Commencer" / "Visiter" / "Start" while the
# task is open and becomes a plain check pill once it is done. Rows are found by
# their shape (an amount or an N/M badge plus a button), not by one class name,
# because the class names differ between the desktop and phone builds.

# Labels that start a task (anchored, case-insensitive).
START_LABEL_SRC = (
    r"^\s*(commencer(\s+maintenant)?|visiter|visite|start(\s+now)?|begin|continuer|"
    r"continue|aller|ouvrir|explorer|d[ée]couvrir|parcourir|voir|participer|jouer|"
    r"시작(하기)?|방문|확인|열기|보기|이동|참여)\s*$"
)
# Labels that hand out coins already earned.
CLAIM_LABEL_SRC = (
    r"^\s*(\+\s*\d|r[ée]clamer|r[ée]clamez|claim|recevoir|recevez|collecter|collectez|"
    r"collect|obtenir|받기|get)\s*$"
)
# Labels / pills that mean the row is finished.
DONE_LABEL_SRC = (
    r"^\s*(termin[ée]|fait|compl[ée]t[ée]|complete[d]?|done|r[ée]clam[ée]|claimed|"
    r"r[ée]cup[ée]r[ée]|완료|✓|✔)\s*$"
)

# Scan the sheet (open shadow roots included) and describe every task row.
# With mark+index it also tags that row's button so Playwright can click it.
_TASK_SCAN_FN = r"""
(payload) => {
  const ZW = /[\u200b\u200c\u200d\u2060\ufeff\u00ad]/g;
  const norm = (s) => String(s == null ? '' : s).replace(ZW, '').replace(/\s+/g, ' ').trim();
  const START = new RegExp(payload.start, 'i');
  const CLAIM = new RegExp(payload.claim, 'i');
  const DONE = new RegExp(payload.done, 'i');
  const AMOUNT = /\+\s*\d{1,4}/;
  const BADGE = /^(\d{1,2})\s*\/\s*(\d{1,2})$/;
  const ANY_BADGE = /(\d{1,2})\s*\/\s*(\d{1,2})/;
  const SKIP_TAG = /^(HTML|BODY|HEAD|SCRIPT|STYLE|NOSCRIPT|TEMPLATE|SVG|PATH|CIRCLE|RECT|LINE|G|IMG|BR)$/;

  const txt = (el) => norm(el.innerText || el.textContent || '');
  const strip = (t) => norm(
    norm(t).replace(/\d{1,2}\s*\/\s*\d{1,2}/g, ' ').replace(/\+\s*\d{1,4}/g, ' ')
  );
  const labelish = (t) => {
    const f = strip(t);
    return !!f && f.length <= 26 && (START.test(f) || CLAIM.test(f) || DONE.test(f));
  };

  const els = [];
  const seen = new Set();
  const walk = (root, depth) => {
    if (!root || depth > 8) return;
    let list;
    try { list = root.querySelectorAll('*'); } catch (e) { return; }
    for (const el of list) {
      if (seen.has(el)) continue;
      seen.add(el);
      els.push(el);
      if (el.shadowRoot) walk(el.shadowRoot, depth + 1);
    }
  };
  walk(document, 0);
  for (const el of els) { try { el.removeAttribute('data-coinbot-task'); } catch (e) {} }

  // The clickable control of a row: the innermost element whose whole text is a
  // known button label, else the innermost button-ish node (the done pill holds
  // an icon and no text at all).
  const controlOf = (row) => {
    let all = [];
    try { all = [...row.querySelectorAll('*')]; } catch (e) { all = []; }
    const labeled = [];
    for (const el of all) {
      const tag = (el.tagName || '').toUpperCase();
      if (SKIP_TAG.test(tag)) continue;
      const t = norm(el.innerText || '');
      if (t && t.length <= 26 && labelish(t)) labeled.push(el);
    }
    const inner = labeled.filter((el) => !labeled.some((o) => o !== el && el.contains(o)));
    if (inner.length) return { el: inner[0], via: 'label' };
    let cands = [];
    try {
      cands = [...row.querySelectorAll(
        'button, a, [role="button"], [class*="btn"], [class*="button"]'
      )];
    } catch (e) {}
    const inner2 = cands.filter((el) => !cands.some((o) => o !== el && el.contains(o)));
    if (inner2.length) return { el: inner2[0], via: 'class' };
    return { el: null, via: '' };
  };

  const onScreen = (el) => {
    try {
      const b = el.getBoundingClientRect();
      return b.width > 8 && b.height > 8;
    } catch (e) { return false; }
  };

  const found = [];
  for (const el of els) {
    const tag = (el.tagName || '').toUpperCase();
    if (!tag || SKIP_TAG.test(tag)) continue;
    if (!onScreen(el)) continue;
    const t = txt(el);
    if (!t || t.length < 6 || t.length > 400) continue;
    if (!AMOUNT.test(t) && !ANY_BADGE.test(t)) continue;
    const ctrl = controlOf(el);
    if (!ctrl.el) continue;
    found.push({ el: el, ctrl: ctrl.el, via: ctrl.via });
  }
  // every row contains its children, so keep the innermost matches only
  const rows = found.filter((r) => !found.some((o) => o !== r && r.el.contains(o.el)));

  const out = [];
  for (const r of rows) {
    const t = txt(r.el);
    let badge = null;
    let badgeEl = null;
    try {
      badgeEl = [...r.el.querySelectorAll('*')].find(
        (x) => x.childElementCount === 0 && BADGE.test(norm(x.innerText || ''))
      );
    } catch (e) {}
    if (badgeEl) {
      const m = norm(badgeEl.innerText || '').match(BADGE);
      if (m) badge = [parseInt(m[1], 10), parseInt(m[2], 10)];
    }
    if (!badge) {
      const m = t.match(ANY_BADGE);
      if (m && parseInt(m[1], 10) <= parseInt(m[2], 10) && parseInt(m[2], 10) <= 12) {
        badge = [parseInt(m[1], 10), parseInt(m[2], 10)];
      }
    }
    const rawLabel = norm(r.ctrl.innerText || '');
    let label = strip(rawLabel);
    if (!label && rawLabel) label = rawLabel;
    const amountM = t.match(AMOUNT);
    // text blocks in reading order: works without any class name, and does not
    // depend on innerText line breaks
    const blocks = [];
    let leaves = [];
    try { leaves = [...r.el.querySelectorAll('*')]; } catch (e) {}
    for (const el of leaves) {
      if (el.childElementCount > 0) continue;
      const lt = norm(el.innerText || el.textContent || '');
      if (!lt || lt.length > 120) continue;
      if (AMOUNT.test(lt) || BADGE.test(lt) || labelish(lt)) continue;
      if (blocks.indexOf(lt) !== -1) continue;
      blocks.push(lt);
    }
    const pickText = (sel) => {
      let el = null;
      try { el = r.el.querySelector(sel); } catch (e) {}
      const v = el ? norm(el.innerText || el.textContent || '') : '';
      return v && v.length <= 120 ? v : '';
    };
    let name = pickText('[class*="title"], [class*="name"], [class*="subject"]');
    if (!name || name.length > 80) name = blocks[0] || '';
    let sub = pickText('[class*="desc"], [class*="subtitle"], [class*="sub_title"], [class*="remark"]');
    if (!sub) {
      sub = blocks.filter((b) => b !== name).join(' ').slice(0, 160);
    }
    const done = (!label && !!r.ctrl.querySelector('svg, img, [class*="check"], [class*="done"]'))
      || (!label && !norm(r.ctrl.innerText || ''))
      || (!!label && DONE.test(label));
    let box = { y: 0, x: 0 };
    try {
      const b = r.el.getBoundingClientRect();
      box = { y: Math.round(b.y), x: Math.round(b.x) };
    } catch (e) {}
    out.push({
      name: name,
      sub: sub,
      label: label,
      badge: badge,
      amount: amountM ? parseInt(amountM[0].replace(/[^0-9]/g, ''), 10) : null,
      done: !!done,
      claim: !!label && CLAIM.test(label) && !done,
      start: !!label && START.test(label) && !done,
      via: r.via,
      box: box,
    });
  }
  out.sort((a, b) => (a.box.y - b.box.y) || (a.box.x - b.box.x));

  if (payload.mark && typeof payload.index === 'number' && rows[payload.index]) {
    try { rows[payload.index].ctrl.setAttribute('data-coinbot-task', '1'); } catch (e) {}
  }
  return out;
}
"""

# Item cards on an opened task page. An anchor to an item page is the first
# choice; class-based cards and plain image tiles are the fallbacks. The card
# picked is marked with data-coinbot-card so it can be tapped for real.
FIND_CARD_JS = r"""
(payload) => {
  const seen = payload.seen || [];
  const norm = (s) => String(s == null ? '' : s).replace(/\s+/g, ' ').trim();
  const isItem = (h) => /\/item\/|item_id=|\/i\/\d{6,}/.test(h || '');
  const visible = (el) => {
    try {
      const b = el.getBoundingClientRect();
      if (b.width < 40 || b.height < 40) return false;
      const st = window.getComputedStyle(el);
      return st.display !== 'none' && st.visibility !== 'hidden' && st.opacity !== '0';
    } catch (e) { return false; }
  };
  const key = (el, href) => href || (norm(el.innerText || el.textContent || '') + '|' +
    Math.round(el.getBoundingClientRect().top));

  const cands = [];
  const add = (el, href) => {
    if (!el || !visible(el)) return;
    if (cands.some((c) => c.el === el || c.el.contains(el) || el.contains(c.el))) return;
    cands.push({ el: el, href: href || '', k: key(el, href) });
  };

  for (const a of document.querySelectorAll('a[href]')) {
    const h = a.getAttribute('href') || '';
    if (isItem(h)) add(a, h);
  }
  if (!cands.length) {
    for (const el of document.querySelectorAll(
      '[class*="product-card"], [class*="item-card"], [class*="productCard"], [class*="card--"], [data-item-id]'
    )) {
      if (el.querySelectorAll('img').length) add(el, '');
    }
  }
  if (!cands.length) {
    for (const el of document.querySelectorAll('div, li, section, article')) {
      if (el.querySelectorAll('img').length !== 1) continue;
      const t = norm(el.innerText || '');
      if (!t || t.length > 90) continue;
      add(el, '');
    }
  }
  for (const c of cands) { try { c.el.removeAttribute('data-coinbot-card'); } catch (e) {} }
  cands.sort((a, b) => {
    const ba = a.el.getBoundingClientRect();
    const bb = b.el.getBoundingClientRect();
    return (ba.top - bb.top) || (ba.left - bb.left);
  });
  const pick = cands.find((c) => !seen.includes(c.k)) || null;
  if (!pick) return { ok: false, count: cands.length, exhausted: cands.length > 0 };
  try { pick.el.setAttribute('data-coinbot-card', '1'); } catch (e) {}
  return {
    ok: true,
    key: pick.k,
    href: pick.href,
    count: cands.length,
    text: norm(pick.el.innerText || '').slice(0, 60),
  };
}
"""

MAX_TASK_ROUNDS = 3       # re-read the badge this many times per task
MAX_CARD_TAPS = 8         # hard cap of item taps inside one task page
DWELL_MS = 15000          # the visit only counts after ~15s on the item page


def fold(s):
    s = unicodedata.normalize("NFD", str(s or ""))
    s = "".join(c for c in s if unicodedata.category(c) != "Mn")
    return re.sub(r"\s+", " ", s).strip().lower()


# Tasks that would spend money, place an order, install something or submit
# feedback are never opened. Checked on the task name first; the subtitle only
# counts for hard money signals, because "Explorez, commandez et économisez" is
# the subtitle of a plain browsing task.
EXCLUDE_NAME_RE = re.compile(
    r"merge\s*boss|\bjouez|\bjouer\b|\bquiz\b|\bjeu\b|\bgame\b|\bplay\b|install|installe|"
    r"t[ée]l[ée]charg|download|abonne|abonnement|subscribe|inscri|sign\s*up|\bavis\b|"
    r"feedback|r[ée]pond|repond|\bsondage\b|survey|enqu[êe]te|commande[rz]?\b|achet|"
    r"\bbuy\b|purchase|\bpayer\b|\bpay\b|d[ée]pens|depens|spend|r[ée]serv|reserv|"
    r"\bbook\b|recharge|\btop\s*up\b|\bpr[êe]t\b|\bloan\b",
    re.IGNORECASE,
)
EXCLUDE_SUB_RE = re.compile(
    r"\d+[.,]\d{2}\s*(?:€|eur|usd|\$|mad|dh)|\bachet|\bpayer\b|\bd[ée]pens|\binstalle|"
    r"\bt[ée]l[ée]charg|\babonne|\br[ée]serve\b",
    re.IGNORECASE,
)
SUB_TARGET_RE = re.compile(
    r"(\d{1,2})\s*(?:articles?|items?|produits?|pages?|offres?|annonces?)", re.IGNORECASE
)


def dismiss_overlays(page):
    """Close the streak / promo popups that can sit over the coins page."""
    closed = 0
    for sel in ('[class*="close"]', '[aria-label*="close" i]', '[aria-label*="fermer" i]',
                '[aria-label*="닫기"]'):
        try:
            loc = page.locator(sel)
            n = min(loc.count(), 6)
        except Exception:  # noqa: BLE001
            continue
        for i in range(n):
            try:
                el = loc.nth(i)
                if not el.is_visible():
                    continue
                box = el.bounding_box()
                if not box or box["width"] > 64 or box["height"] > 64:
                    continue
                if (el.inner_text() or "").strip():
                    continue
                el.click(timeout=3000)
                closed += 1
                page.wait_for_timeout(1200)
            except Exception:  # noqa: BLE001
                continue
        if closed >= 2:
            break
    if closed:
        log(f"  dismissed {closed} popup(s)")
    return closed


TASK_PAYLOAD = {"start": START_LABEL_SRC, "claim": CLAIM_LABEL_SRC,
                "done": DONE_LABEL_SRC, "mark": False}


def read_tasks(page):
    """Rows of the earn sheet from the first frame that has any."""
    payload = TASK_PAYLOAD
    for frame in page.frames:
        try:
            rows = frame.evaluate(_TASK_SCAN_FN, payload)
        except Exception:  # noqa: BLE001
            continue
        if rows:
            for i, r in enumerate(rows):
                r["index"] = i
            return frame, rows
    return None, []


def sheet_visible(page):
    """True when the earn sheet is open on this page."""
    try:
        body = page.inner_text("body")
    except Exception:  # noqa: BLE001
        return False
    titled = any(fold(t) in fold(body) for t in EARN_TITLES)
    _, rows = read_tasks(page)
    if not rows:
        return False
    if titled:
        return True
    return len(rows) >= 2 and sum(1 for r in rows if r.get("start") or r.get("claim")) >= 2


def click_text(page, titles):
    for t in titles:
        try:
            loc = page.locator(f"text={t}")
            n = min(loc.count(), 4)
        except Exception:  # noqa: BLE001
            continue
        for i in range(n):
            try:
                el = loc.nth(i)
                if not el.is_visible():
                    continue
                el.click(timeout=8000)
                log(f"  clicked {t!r}")
                return True
            except Exception:  # noqa: BLE001
                continue
    return False


def open_earn_sheet(page):
    """Make sure the earn sheet is open, without leaving the page elsewhere."""
    if sheet_visible(page):
        return True
    if not click_text(page, EARN_TITLES):
        return False
    page.wait_for_timeout(3500)
    return sheet_visible(page)


def click_row(page, index):
    """Click row #index's button: real pointer click, JS .click() fallback."""
    payload = {"start": START_LABEL_SRC, "claim": CLAIM_LABEL_SRC, "done": DONE_LABEL_SRC,
               "mark": True, "index": index}
    for frame in page.frames:
        try:
            rows = frame.evaluate(_TASK_SCAN_FN, payload)
        except Exception as exc:  # noqa: BLE001
            log(f"    row scan failed ({frame.url[:50]!r}): {exc}")
            continue
        if not rows:
            continue
        if index < 0 or index >= len(rows):
            return False
        if not click_marked(frame, "data-coinbot-task"):
            return False
        log(f"    clicked row {index} {rows[index]['name']!r} ({rows[index]['label']!r})")
        return True
    return False


def task_page_after_click(ctx, page, before_pages, before_url):
    """Where the task opened: a new tab, this tab, or inline on this page."""
    page.wait_for_timeout(4000)
    extra = [p for p in ctx.pages if p not in before_pages]
    if extra:
        tab = extra[-1]
        try:
            tab.wait_for_load_state("domcontentloaded", timeout=20000)
        except Exception:  # noqa: BLE001
            pass
        tab.wait_for_timeout(1500)
        log(f"    task opened in a new tab: {tab.url[:80]}")
        return tab, True
    if page.url != before_url:
        log(f"    task opened in this tab: {page.url[:80]}")
        return page, True
    log("    task opened inline (no navigation)")
    return page, False


def close_tab(ctx, tab, page):
    if tab is page:
        return
    try:
        tab.close()
        log("    closed the task tab")
    except Exception as exc:  # noqa: BLE001
        log(f"    closing the task tab failed: {exc}")


def dwell(page, ms=None):
    """Stay on the opened item long enough for the visit to register, with a
    little scrolling so the page counts as read."""
    page.wait_for_timeout(DWELL_MS if ms is None else ms)
    for dy in (400, 350):
        try:
            page.mouse.wheel(0, dy)
            page.wait_for_timeout(1200)
        except Exception:  # noqa: BLE001
            try:
                page.evaluate("(d) => window.scrollBy(0, d)", dy)
                page.wait_for_timeout(1200)
            except Exception:  # noqa: BLE001
                break


def page_progress(page):
    """N/M shown on the task page itself, when it shows one."""
    try:
        body = page.inner_text("body")
    except Exception:  # noqa: BLE001
        return None
    m = re.search(r"\b(\d{1,2})\s*/\s*(\d{1,2})\b", body)
    if m and int(m.group(1)) <= int(m.group(2)) <= 12:
        return int(m.group(1)), int(m.group(2))
    return None


def find_card(page, seen):
    for frame in page.frames:
        try:
            info = frame.evaluate(FIND_CARD_JS, {"seen": list(seen)})
        except Exception:  # noqa: BLE001
            continue
        if info and info.get("ok"):
            return frame, info
    return None, None


def tap_cards(page, ctx, count, seen):
    """Tap up to `count` distinct item cards, dwelling on each opened item."""
    taps = 0
    for _ in range(max(0, count)):
        frame, info = find_card(page, seen)
        if not frame:
            log("    no more item cards on this page")
            break
        seen.add(info["key"])
        before_url = page.url
        before_pages = list(ctx.pages)
        if not click_marked(frame, "data-coinbot-card"):
            log(f"    could not tap card {info.get('key')!r}")
            break
        taps += 1
        page.wait_for_timeout(2500)
        extra = [p for p in ctx.pages if p not in before_pages]
        if extra:
            item = extra[-1]
            try:
                item.wait_for_load_state("domcontentloaded", timeout=20000)
            except Exception:  # noqa: BLE001
                pass
            dwell(item)
            close_tab(ctx, item, page)
        elif page.url != before_url:
            dwell(page)
            try:
                page.go_back(wait_until="domcontentloaded", timeout=30000)
            except Exception as exc:  # noqa: BLE001
                log(f"    go_back failed: {exc}")
            page.wait_for_timeout(2500)
        else:
            page.wait_for_timeout(1500)
        prog = page_progress(page)
        log(f"    tapped card {taps}/{count}: {info.get('text', '')[:40]!r} "
            f"(page progress {prog})")
        if prog and prog[1] and prog[0] >= prog[1]:
            break
    return taps


def subtitle_target(sub):
    m = SUB_TARGET_RE.search(sub or "")
    return int(m.group(1)) if m else None


def pick_row(rows, name):
    """The same task after a reload: matched by name, never by row number, so a
    shifted list can never make the script click a different task."""
    want = fold(name)
    if not rows or not want:
        return None
    for r in rows:
        if fold(r["name"]) == want:
            return r
    for r in rows:
        got = fold(r["name"])
        if got and (got in want or want in got):
            return r
    return None


def work_task(page, ctx, row, mobile=False):
    """Open one task, do what it asks, then come back to the sheet and re-read
    the row. Returns what really happened to it."""
    name = row["name"]
    badge = row.get("badge")
    target = max([x for x in ((badge[1] if badge else None),
                              subtitle_target(row.get("sub"))) if x] or [0]) or None
    if target:
        target = min(target, MAX_CARD_TAPS)
    res = {"name": name, "completed": False, "why": "", "taps": 0, "rounds": 0,
           "target": target}
    seen = set()
    log(f"  task {name!r}: target={target or 'visit'} badge={badge} label={row['label']!r}")

    for rnd in range(1, MAX_TASK_ROUNDS + 1):
        res["rounds"] = rnd
        if not open_earn_sheet(page):
            log(f"  [{name}] sheet could not be opened, leaving this task")
            res["why"] = "sheet"
            break
        rows = read_tasks(page)[1]
        cur = pick_row(rows, name)
        if cur is None:
            log(f"  [{name}] row is gone from the sheet")
            res["why"] = "row-gone"
            break
        if cur.get("done"):
            res["completed"] = True
            res["why"] = "done"
            break
        if cur.get("claim"):
            if not click_row(page, cur["index"]):
                res["why"] = "claim-click"
                break
            page.wait_for_timeout(4000)
            # a claim is only counted when the row really turns done
            again = pick_row(read_tasks(page)[1], name)
            if again is None or not again.get("done"):
                open_coins(page, wait_ms=4000, mobile=mobile)
                page.wait_for_timeout(1500)
                if open_earn_sheet(page):
                    again = pick_row(read_tasks(page)[1], name)
            if again is not None and again.get("done"):
                res["completed"] = True
                res["why"] = "claimed"
                log(f"  [{name}] claimed")
            else:
                res["why"] = "claim-unverified"
                log(f"  [{name}] claim clicked but the row is not done")
            break

        before_url = page.url
        before_pages = list(ctx.pages)
        if not click_row(page, cur["index"]):
            res["why"] = "no-button"
            break
        task_page, navigated = task_page_after_click(ctx, page, before_pages, before_url)

        if target:
            have = (cur.get("badge") or [0, target])[0] if cur.get("badge") else 0
            need = max(target - have, 1)
            res["taps"] += tap_cards(task_page, ctx, min(need, MAX_CARD_TAPS), seen)
        else:
            task_page.wait_for_timeout(2000)

        if navigated and task_page is not page:
            close_tab(ctx, task_page, page)
        open_coins(page, wait_ms=4000, mobile=mobile)
        page.wait_for_timeout(1500)

    if not res["completed"]:
        res["why"] = res["why"] or "unverified"
    log(f"  task {name!r}: completed={res['completed']} why={res['why']} "
        f"taps={res['taps']} rounds={res['rounds']}")
    return res


def earn_tasks(page, ctx, mobile=False):
    """Work the 'Gagner plus de pièces' sheet: claim what is claimable, open
    every task that starts with a button and finish the ones with an N/M badge
    by tapping the items they ask for. Games, feedback, installs and anything
    that would spend money are skipped, and a task that cannot be opened or
    re-read is logged and the remaining tasks still run."""
    stats = {"completed": 0, "done": 0, "visited": 0, "skipped": 0}
    skip_why = []
    log("[france-mobile] opening the earn-more-coins sheet")
    dismiss_overlays(page)
    if not open_earn_sheet(page):
        log("[france-mobile] no earn-more-coins button")
        return ["ما لقيتش زر Gagner"]
    rows = read_tasks(page)[1]
    if not rows:
        log("[france-mobile] could not read the task list")
        return ["ما قدرتش نقرا لائحة المهام"]

    for i, r in enumerate(rows):
        r["index"] = i
        log(f"  row {i} {r['name']!r}: label={r['label']!r} badge={r['badge']} "
            f"amount={r['amount']} done={r['done']} sub={r['sub'][:60]!r}")

    for r in rows:
        if r["done"]:
            stats["done"] += 1
            continue
        if EXCLUDE_NAME_RE.search(r["name"]) or EXCLUDE_SUB_RE.search(r["sub"]):
            stats["skipped"] += 1
            skip_why.append(r["name"][:28])
            log(f"  skipped {r['name']!r}: spends money / installs / feedback")
            continue
        if not r["label"]:
            stats["skipped"] += 1
            skip_why.append(r["name"][:28])
            log(f"  skipped {r['name']!r}: no button")
            continue

        res = work_task(page, ctx, r, mobile=mobile)
        if res["completed"]:
            stats["completed"] += 1
        else:
            stats["visited"] += 1
            if res["why"] in ("sheet", "row-gone"):
                log(f"  {r['name']!r} left unfinished ({res['why']})")
        open_earn_sheet(page)

    log(f"[france-mobile] tasks: completed={stats['completed']} already-done={stats['done']} "
        f"visited-unverified={stats['visited']} skipped={stats['skipped']} "
        f"skipped-names={skip_why}")
    try:
        log(f"[france-mobile] gagner sheet screenshot on: {page.url}")
        page.screenshot(path="coins_gagner.png")
        log("[france-mobile] gagner sheet screenshot saved as coins_gagner.png")
    except Exception as exc:  # noqa: BLE001
        log(f"[france-mobile] gagner screenshot failed: {exc}")

    lines = [f"مهام: {stats['completed']} مقروض، {stats['visited']} زيارة، "
             f"{stats['skipped']} متخطية"]
    extra = []
    if stats["done"]:
        extra.append(f"مكملين من قبل: {stats['done']}")
    if skip_why:
        extra.append("متخطية: " + "، ".join(dict.fromkeys(skip_why)))
    if extra:
        lines.append(" · ".join(extra))
    return lines


def settle_gain(res):
    """+N only when the check-in really moved the balance."""
    before, after = res.get("before"), res.get("after")
    if res.get("collected") and before is not None and after is not None and after > before:
        res["gained"] = after - before
    else:
        res["gained"] = None
    return res


def stage_caption(title, res, extra=None):
    lines = [title]
    gained = res.get("gained")
    if gained:
        lines.append(f"+{gained} كوين")
    elif res.get("collected"):
        lines.append("جمعت ولكن ما تأكدتش من الرقم")
    else:
        lines.append("ما زاد حتى كوين")
    if res.get("after") is not None:
        lines.append(f"الرصيد: {res['after']}")
    if res.get("money"):
        lines.append(f"القيمة: {res['money']}")
    if not res.get("clicked"):
        lines.append("ما لقيتش زر الجمع")
    for line in extra or []:
        lines.append(line)
    return "\n".join(lines)


def main():
    cookies = parse_cookies()
    log(f"cookies received: {len(cookies)}")
    log("cookie names: " + ", ".join(sorted(c["name"] for c in cookies)))
    if not cookies:
        log("RESULT: no cookies at all in the secret")
        tg_send_text("كوينز: السر ديال الكوكيز خاوي.")
        sys.exit(1)

    korea = {"clicked": False, "collected": False, "before": None, "after": None,
             "money": "", "streak": None, "country": "", "gained": None}
    france = {"clicked": False, "collected": False, "before": None, "after": None,
              "money": "", "streak": None, "country": "", "gained": None}
    kr_route = fr_route = None

    with sync_playwright() as p:
        browser = p.chromium.launch(args=["--no-sandbox"])

        # ---- stage 1: Korea, desktop ----
        ctx = browser.new_context(
            storage_state={"cookies": cookies, "origins": []},
            user_agent=DESKTOP_UA,
            locale="en-US",
            timezone_id="Africa/Casablanca",
            viewport={"width": 1504, "height": 764},
        )
        page = ctx.new_page()
        try:
            page.goto(f"{BASE}/", wait_until="domcontentloaded", timeout=90000)
            page.wait_for_timeout(5000)
            body = page.inner_text("body")
            log(f"home: {page.url} | signed in: {'Hi,' in body or '계정' in body}")
        except Exception as exc:  # noqa: BLE001
            log(f"home page failed: {exc}")

        kr_route = switch_country(page, ctx, "KR", "Korea", "KR", "KRW", "en_US")
        open_coins(page)
        korea = collect_stage(page, "coins_korea.png", "korea-desktop")

        # ---- stage 2: France, phone ----
        fr_route = switch_country(page, ctx, "FR", "France", "FR", "EUR", "fr_FR")
        desktop_cookies = ctx.cookies()
        mobile = browser.new_context(
            storage_state={"cookies": desktop_cookies, "origins": []},
            user_agent=MOBILE_UA,
            viewport={"width": 390, "height": 844},
            is_mobile=True,
            has_touch=True,
            device_scale_factor=3,
            locale="fr-FR",
            timezone_id="Africa/Casablanca",
        )
        mpage = mobile.new_page()
        open_coins(mpage, mobile=True)
        france = collect_stage(mpage, None, "france-mobile", mobile=True)
        earn_lines = earn_tasks(mpage, mobile, mobile=True)
        open_coins(mpage, mobile=True)
        log(f"[france-mobile] screenshot on: {mpage.url} | {mpage.title()!r}")
        mpage.screenshot(path="coins_france.png")
        france["after"] = read_balance(mpage) or france["after"]
        france["money"] = money_text(mpage) or france["money"]
        log(f"[france-mobile] final balance={france['after']} money={france['money']!r}")

        # ---- restore Morocco / English / MAD on the desktop layout ----
        # The phone coin page has no ship-to switcher, so the restore runs on the
        # desktop context.
        log("restoring Morocco / English / MAD")
        try:
            mobile.close()
        except Exception as exc:  # noqa: BLE001
            log(f"  closing the phone context failed: {exc}")
        try:
            page.goto(f"{BASE}/", wait_until="domcontentloaded", timeout=90000)
            page.wait_for_timeout(4000)
        except Exception as exc:  # noqa: BLE001
            log(f"  home page failed: {exc}")
        try_ui_switch(page, "MA", "English")
        log(f"restored ship-to flag: {ship_country(page) or '?'}")

        browser.close()

    settle_gain(korea)
    settle_gain(france)

    log(f"RESULT: korea(route={kr_route}, clicked={korea['clicked']}, collected={korea['collected']}, "
        f"{korea['before']}->{korea['after']}, {korea['attempts']}) "
        f"france(route={fr_route}, clicked={france['clicked']}, collected={france['collected']}, "
        f"{france['before']}->{france['after']}, {france['attempts']})")

    fr_extra = []
    if (not france["collected"] and france["before"] is not None
            and france["after"] is not None and france["after"] > france["before"]):
        fr_extra.append("الزيادة من مهام Gagner، ماشي من الشيك إن")

    tg_send_photo(stage_caption("كوينز كوريا — إصدار الحاسوب", korea), "coins_korea.png")
    tg_send_photo(stage_caption("كوينز فرنسا — إصدار الهاتف", france, fr_extra), "coins_france.png")
    tg_send_photo("لائحة Gagner plus de pièces\n" + "\n".join(earn_lines), "coins_gagner.png")
    sys.exit(0)


if __name__ == "__main__":
    main()

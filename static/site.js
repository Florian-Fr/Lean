"use strict";
const normalize = value => value.normalize("NFKD").toLowerCase().replace(/\p{M}/gu, "")
  .replace(/\bz\s*\/\s*2z?\b/g, "z2").replace(/[_/–—‑−-]+/g, " ").replace(/\s+/g, " ").trim();

const query = document.querySelector("#q");
if (query) {
  const hint = () => { query.placeholder = query.clientWidth >= 385 ?
    "Search by topic, theorem, Lean name or arXiv ID" :
    query.clientWidth < 185 ? "Search TopComb" : "Topic, theorem or arXiv ID"; };
  hint();
  window.addEventListener("resize", hint);
}

for (const button of document.querySelectorAll(".copy")) {
  button.hidden = false;
  const original = button.textContent;
  button.addEventListener("click", async () => {
    const code = button.closest(".code").querySelector("code");
    try {
      await navigator.clipboard.writeText(code.textContent);
      button.textContent = "Copied ✓";
    } catch {
      const range = document.createRange();
      range.selectNodeContents(code);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      button.textContent = "Selected · copy manually";
    }
    setTimeout(() => { button.textContent = original; }, 2200);
  });
}

const filter = document.querySelector("[data-filter]");
if (filter) {
  const items = Array.from(document.querySelectorAll("[data-item]"));
  const text = items.map(item => normalize(item.textContent));
  const update = () => {
    const terms = normalize(filter.value).split(" ");
    let count = 0;
    items.forEach((item, i) => {
      item.hidden = !terms.every(t => text[i].includes(t));
      if (!item.hidden) count++;
    });
    for (const group of document.querySelectorAll("[data-group]")) {
      group.hidden = !group.querySelector("[data-item]:not([hidden])");
    }
    document.querySelector(".empty").hidden = count !== 0;
  };
  filter.addEventListener("input", update);
  window.addEventListener("pageshow", update);
  window.addEventListener("hashchange", () => {
    filter.value = "";
    update();
    document.getElementById(location.hash.slice(1))?.scrollIntoView();
  });
}

if (location.protocol === "file:") {
  for (const node of document.querySelectorAll("a[href], form[action]")) {
    const key = node.tagName === "A" ? "href" : "action";
    const url = new URL(node[key]);
    if (url.protocol === "file:" && url.pathname.endsWith("/")) {
      url.pathname += "index.html";
      node[key] = url.href;
    }
  }
}

;
/* TopComb: optional, consent-first audience measurement. */
(() => {
  "use strict";
  const id = "G-YKB2ZV0RMZ";
  const path = "/Lean/";
  if (location.origin !== "https://florian-fr.github.io" || !location.pathname.startsWith(path)) return;
  if (document.querySelector("[data-topcomb-analytics]")) return;

  const key = "topcomb-analytics-consent-v1";
  const prefix = "topcomb";
  const disable = "ga-disable-" + id;
  let choice;
  const preference = document.createElement("div");
  preference.setAttribute("data-topcomb-analytics", "");
  preference.style.cssText = "max-width:72rem;margin:1rem auto;padding:0 1rem;font:inherit;font-size:.9rem";
  const host = document.querySelector("footer") || document.body;
  host.appendChild(preference);

  const clean = (value) => {
    if (!value) return "";
    try {
      const url = new URL(value);
      return /^https?:$/.test(url.protocol) ? url.origin + url.pathname : "";
    } catch (_) { return ""; }
  };
  const start = () => {
    window[disable] = false;
    window.dataLayer = window.dataLayer || [];
    const gtag = function () { window.dataLayer.push(arguments); };
    gtag("js", new Date());
    gtag("config", id, {
      allow_google_signals: false,
      allow_ad_personalization_signals: false,
      cookie_domain: "none",
      cookie_path: path,
      cookie_prefix: prefix,
      page_location: clean(location.href),
      page_referrer: clean(document.referrer),
      send_page_view: false
    });
    gtag("event", "page_view", { send_to: id });
    const tag = document.createElement("script");
    tag.async = true;
    tag.referrerPolicy = "no-referrer";
    tag.src = "https://www.googletagmanager.com/gtag/js?id=" + id;
    document.head.appendChild(tag);
  };
  const set = (value) => {
    try { localStorage.setItem(key, value); } catch (_) { return; }
    if (value === "off") {
      window[disable] = true;
      for (const entry of document.cookie.split(";")) {
        const name = entry.trim().split("=")[0];
        if (/^topcomb_ga(?:_[A-Za-z0-9]+)?$/.test(name)) {
          document.cookie = name + "=; Max-Age=0; Path=" + path + "; Secure; SameSite=Lax";
        }
      }
    }
    location.reload();
  };
  try { choice = localStorage.getItem(key); } catch (_) { return; }

  const detail = document.createElement("details");
  detail.open = choice !== "on" && choice !== "off";
  const summary = document.createElement("summary");
  summary.textContent = "Analytics privacy settings";
  const note = document.createElement("p");
  note.textContent = "TopComb uses optional Google Analytics cookies to count visits. They load only if you allow them. ";
  const info = document.createElement("a");
  info.href = "https://policies.google.com/technologies/partner-sites";
  info.textContent = "How Google uses this data";
  note.append(info);
  const button = (value, label) => {
    const control = document.createElement("button");
    control.type = "button";
    control.textContent = label;
    control.disabled = choice === value;
    control.addEventListener("click", () => set(value));
    return control;
  };
  detail.append(summary, note, button("on", "Allow analytics"), " ", button("off", "Decline analytics"));
  preference.append(detail);
  if (choice === "on") start();
})();

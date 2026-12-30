"use strict";
const normalize = value => value.normalize("NFKD").toLowerCase().replace(/\p{M}/gu, "")
  .replace(/\bz\s*\/\s*2z?\b/g, "z2").replace(/[_/–—‑−-]+/g, " ")
  .replace(/\b([ivx]+)\s*\((\d+\.\d+)\)/g, " $1.$2 ")
  .replace(/\s+/g, " ").trim();

// A substring match for II(2.4) would also include III(2.4).
const hasTerm = (text, term) => /^[ivx]+\.\d+\.\d+$/.test(term)
  ? text.split(" ").includes(term) : text.includes(term);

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

// A link to something inside a closed section opens the section. On the overview of a book, a link
// to a statement or a difference goes on to the page of its chapter.
function showTarget() {
  const id = decodeURIComponent(location.hash.slice(1));
  const target = id && document.getElementById(id);
  if (!target) {
    const moved = document.getElementById("moved");
    const chapter = moved && JSON.parse(moved.textContent)[id];
    if (chapter) location.replace(new URL("chapter-" + chapter + "/" + (location.protocol === "file:" ? "index.html" : "")
      + location.hash, location.href.split("#")[0].replace(/index\.html$/, "")));
    return;
  }
  const closed = [];
  for (let e = target; e; e = e.parentElement) if (e.matches("details:not([open])")) closed.push(e);
  for (const e of closed) e.open = true;
  if (closed.length) target.scrollIntoView();
}
showTarget();
window.addEventListener("hashchange", showTarget);

const filter = document.querySelector("[data-filter]");
if (filter) {
  const items = Array.from(document.querySelectorAll("[data-item]"));
  // Without the lists of papers that use a declaration: their titles do not describe it.
  const words = item => Array.from(item.childNodes).filter(n => !(n.classList?.contains("users")))
    .map(n => n.textContent).join(" ");
  const text = items.map(item => normalize(words(item) + " " + (item.dataset.terms || "")));
  // The list of papers: all, those of the author of the collection, or those by others (?by=others).
  const authorship = Array.from(document.querySelectorAll("[data-by]"));
  let by = new URLSearchParams(location.search).get("by") || "";
  if (!authorship.some(b => b.dataset.by === by)) by = "";
  if (authorship.length) authorship[0].parentElement.hidden = false;
  const update = () => {
    for (const b of authorship) b.setAttribute("aria-pressed", String(b.dataset.by === by));
    const terms = normalize(filter.value).split(" ");
    let count = 0;
    items.forEach((item, i) => {
      item.hidden = by && item.dataset.authors !== by || !terms.every(t => hasTerm(text[i], t));
      if (!item.hidden) count++;
    });
    for (const group of document.querySelectorAll("[data-group]")) {
      group.hidden = !group.querySelector("[data-item]:not([hidden])");
    }
    document.querySelector(".empty").hidden = count !== 0;
  };
  filter.addEventListener("input", update);
  for (const b of authorship) b.addEventListener("click", () => {
    by = b.dataset.by;
    history.replaceState(history.state, "", location.pathname + (by && "?by=" + by));
    update();
  });
  window.addEventListener("pageshow", update);
  if (by && location.hash) {
    update();
    document.getElementById(location.hash.slice(1))?.scrollIntoView();
  }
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

// Aggregate public page counts. No external script, storage, session identifier,
// referrer, query string, fragment, or credentials. Do not count local previews.
(() => {
  if (location.protocol !== "https:" || location.hostname !== "topcomb.org") return;
  if (navigator.globalPrivacyControl === true ||
      [navigator.doNotTrack, window.doNotTrack, navigator.msDoNotTrack].some(v => v === "1" || v === "yes")) return;
  const path = location.pathname.replace(/\/index\.html$/, "/");
  // The endpoint accepts GET requests without running GoatCounter's standard script.
  void fetch("https://topcomb.goatcounter.com/count?p=" + encodeURIComponent(path), {
    mode: "no-cors", credentials: "omit", referrerPolicy: "no-referrer",
    cache: "no-store", keepalive: true
  }).catch(() => {});
})();

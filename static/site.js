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

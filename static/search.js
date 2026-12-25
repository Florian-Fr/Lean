"use strict";
(() => {
  const input = document.querySelector("#q");
  const buttons = Array.from(document.querySelectorAll("[data-kind]"));
  const matches = document.querySelector("#matches");
  const status = document.querySelector("#status");
  const more = document.querySelector("#more");
  const empty = document.querySelector("#empty");
  const params = new URLSearchParams(location.search);
  const base = document.body.dataset.base;
  const pageSize = 25;
  const index = [];
  let results = [];
  let shown = 0;
  let loading = false;
  let loaded = false;
  let failed = false;
  let timer;
  let kind = params.get("kind") || "";
  if (!buttons.some(b => b.dataset.kind === kind)) kind = "";
  input.value = params.get("q") || "";

  function add(rows) {
    for (const [type, title, detail, path, terms, keys = [], cites = [], papers = [], authors = "", lead = ""] of rows) {
      index.push({type, title, detail, path, papers, lead, keys: keys.map(normalize), cites, authors: normalize(authors),
        name: normalize(title), identifier: normalize(detail.split("  ·  ")[0]),
        match: normalize(title + " " + detail + " " + terms + " " + lead)});
    }
  }

  function loadMoreIndexes() {
    if (loaded || loading || failed) return;
    loading = true;
    const load = section => new Promise((resolve, reject) => {
      const script = document.createElement("script");
      script.src = base + "data/" + section + ".js";
      script.onload = () => resolve(window["topcomb_" + section]);
      script.onerror = reject;
      document.head.append(script);
    });
    Promise.all([load("modules"), load("symbols")]).then(groups => {
      groups.forEach(add);
      loaded = true;
    }).catch(() => { failed = true; }).finally(() => {
      loading = false;
      search();
    });
  }

  function normalizeQuery(value) {
    return normalize(value)
      .replace(/^arxiv:\s*/, "")
      .replace(/^(\d{4}\.\d{4,5})(?:v\d+)?(?:[,\s]+(?:thm\.?|theorem)?\s*(?=\d)|$)/, "$1 ")
      .replace(/^thm\.?\s+(?=\d)/, "theorem ")
      .trim();
  }

  function rank(item, q, words, citation) {
    if (kind && item.type !== kind) return 0;
    if (!q) return item.type === "Topic" ? 8 : item.type === "Paper" ? 6 : item.type === "Literature" ? 4 : 2;
    if (item.keys.includes(q)) return 120;
    if (citation) return item.cites.includes(q) ? 108 : 0;
    if (item.identifier === q) return 115;
    if (/^\d+\.\d+$/.test(q) && !/^\d{4}\.\d{4,5}$/.test(q)) {
      return item.cites.some(ref => ref.endsWith(" " + q)) ? 100 : 0;
    }
    if (item.name === q) return 106;
    if (!words.every(w => hasTerm(item.match, w))) return 0;
    // Topics and papers first when the query names them, then lemma names.
    if (item.type === "Topic" && words.every(w => item.name.includes(w))) return 97;
    if (item.type === "Paper" && words.every(w => item.name.includes(w))) return 96;
    if (item.type === "Literature" && words.every(w => item.name.includes(w))) return 95;
    if (item.authors && words.every(w => item.authors.includes(w))) return 94;
    if (item.name.startsWith(q)) return 92;
    if (item.name.includes(q)) return 87;
    if (words.every(w => item.name.includes(w))) return 82;
    if (item.identifier.includes(q)) return 76;
    if (item.type === "Topic") return 71;
    if (item.keys.length && item.type === "Theorem") return 67;
    return item.match.includes(q) ? 56 : 43;
  }

  function append(count) {
    const end = Math.min(shown + count, results.length);
    const fragment = document.createDocumentFragment();
    for (; shown < end; ++shown) {
      const item = results[shown].item;
      const link = document.createElement("a");
      link.className = "row match";
      const url = new URL(base + item.path, location.href);
      if (url.protocol === "file:" && url.pathname.endsWith("/")) url.pathname += "index.html";
      link.href = url.href;
      const type = document.createElement("small");
      type.textContent = item.type;
      const title = document.createElement("h3");
      title.textContent = item.title;
      const detail = document.createElement("p");
      detail.textContent = item.detail;
      link.append(type, title, detail);
      if (item.lead) {
        const gist = document.createElement("p");
        gist.className = "gist";
        gist.textContent = item.lead;
        link.append(gist);
      }
      if (/^(?:(?:theorem|lemma|corollary|proposition|definition|remark)\s+)?\d/i.test(normalizeQuery(input.value))) {
        for (const [pid, name] of new Map(item.papers)) {
          const citation = document.createElement("p");
          citation.textContent = name + " · " + pid;
          link.append(citation);
        }
      }
      fragment.append(link);
    }
    matches.append(fragment);
    more.hidden = shown >= results.length;
  }

  function search(reset = false) {
    const raw = input.value.trim();
    const q = normalizeQuery(raw);
    const citation = /^\d{4}\.\d{4,5} \d+(\.\d+)*$/.test(q);
    const words = q.split(" ");
    if (reset) {
      const url = new URL(location.href);
      url.search = new URLSearchParams([["q",raw], ["kind",kind]].filter(pair => pair[1]));
      history.replaceState({count: pageSize}, "", url);
    }
    buttons.forEach(b => b.setAttribute("aria-pressed", String(b.dataset.kind === kind)));
    // Citation mappings all live in the small index. Leave their links in place
    // while the user tabs through them, even on a slow connection.
    if (!citation && !["Paper", "Topic", "Literature", "Family"].includes(kind) && (q || kind)) loadMoreIndexes();
    results = [];
    for (const item of index) {
      const score = rank(item, q, words, citation);
      if (score) results.push({item,score});
    }
    results.sort((a,b) => b.score - a.score);
    if (citation && results[0]?.score === 120) results = results.filter(r => r.score === 120);
    const focus = matches.contains(document.activeElement) ? document.activeElement.href : null;
    matches.replaceChildren();
    shown = 0;
    append(history.state?.count || pageSize);
    if (focus) {
      const link = Array.from(matches.children).find(a => a.href === focus);
      (link || input).focus({preventScroll: true});
    }
    status.textContent = failed ? "Partial results. Reload to retry the complete index." :
      loading ? "Loading modules and declarations…" :
      (!q && !kind) ? "Browse topics and selected results, or enter a search." :
      results.length.toLocaleString() + (results.length === 1 ? " result" : " results");
    empty.hidden = loading || results.length > 0;
    if (!reset && !loading && history.state?.y) window.scrollTo(0, history.state.y);
  }

  more.addEventListener("click", () => {
    const first = shown;
    append(pageSize);
    matches.children[first]?.focus({preventScroll: true});
    history.replaceState({count: shown}, "");
  });
  matches.addEventListener("click", () => history.replaceState({count:shown, y:scrollY}, ""));
  for (const b of buttons) b.addEventListener("click", () => {
    kind = b.dataset.kind;
    search(true);
  });
  empty.querySelector("button").addEventListener("click", () => {
    input.value = kind = "";
    search(true);
    input.focus();
  });
  input.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(() => search(true), 85);
  });
  input.form.addEventListener("submit", e => {
    e.preventDefault();
    clearTimeout(timer);
    search(true);
    const first = results[0];
    if (first && first.score >= 106 && results[1]?.score !== first.score) matches.firstChild.click();
  });
  add(window.topcomb_main);
  search();
})();

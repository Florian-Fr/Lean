"use strict";
(() => {
  const input = document.querySelector("#q");
  const buttons = Array.from(document.querySelectorAll("[data-kind]"));
  const matches = document.querySelector("#matches");
  const status = document.querySelector("#status");
  const more = document.querySelector("#more");
  const empty = document.querySelector("#empty");
  const partial = document.querySelector("#partial");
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
      // The id of an entry on changes, "1803.11516-3.13", differs from the citation "1803.11516 3.13" by its hyphen.
      const id = type === "Change" ? keys[0].toLowerCase() : "";
      index.push({type, title, detail, path, papers, lead, id, keys: id ? [] : keys.map(normalize), cites, authors: normalize(authors),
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

  // Words of a query at the beginning of words: "index" is in "Fadell–Husseini index" and not in "coindex".
  const startsWords = (text, words) => words.every(w => (" " + text).includes(" " + w));

  function rank(item, q, words, citation, raw) {
    if (kind && item.type !== kind) return 0;
    if (!q) return item.type === "Topic" ? 8 : item.type === "Paper" || item.type === "Book" ? 6 : item.type === "Literature" ? 4 : 2;
    if (item.keys.includes(q)) return 120;
    if (item.id && item.id === raw.toLowerCase()) return 121;
    // The result page of a printed statement comes before an entry on its changes.
    const later = item.type === "Change" ? 1 : 0;
    if (citation) return item.cites.includes(q) ? 108 - later : 0;
    if (item.identifier === q) return 115;
    if (/^\d+\.\d+$/.test(q) && !/^\d{4}\.\d{4,5}$/.test(q)) {
      return item.cites.some(ref => ref.endsWith(" " + q)) ? 100 - later : 0;
    }
    if (item.name === q) return 106;
    if (!words.every(w => hasTerm(item.match, w))) return 0;
    // Topics, papers and books first when the query names them, then lemma names.
    if (item.type === "Topic" && words.every(w => item.name.includes(w))) return 97;
    if ((item.type === "Paper" || item.type === "Book") && words.every(w => item.name.includes(w))) return 96;
    if (item.type === "Literature" && words.every(w => item.name.includes(w))) return 95;
    if (item.authors && words.every(w => item.authors.includes(w))) return 94;
    // An entry of the catalogue whose title has all words of a query of several words, before the
    // declarations whose names or descriptions have them.
    if (item.type === "Catalogue" && words.length > 1 && startsWords(item.name, words)) return 93;
    if (item.name.startsWith(q)) return 92;
    if (item.name.includes(q)) return 87;
    if (words.every(w => item.name.includes(w))) return 82;
    if (item.identifier.includes(q)) return 76;
    if (item.type === "Topic") return 71;
    if (item.type === "Catalogue") return startsWords(item.match, words) ? 70 : 50;
    if (item.keys.length && item.type === "Theorem") return 67;
    return item.match.includes(q) ? 56 : 43;
  }

  // Words that say nothing about the subject of a query.
  const FUNCTION_WORDS = new Set(("a an and are as at be between by do does each every for from has have how if in into is it "
    + "its of on or some such than that the their there these this to what when where which whose with").split(" "));
  // A word counts if a word of the entry begins with it: "sphere" is in "spheres", "ball" is not in "football".
  const hasWord = (text, word) => hasTerm(text, word) && (" " + text).includes(" " + word);

  // When no entry has all words of a query of several words: the entries with the most of them, if these
  // are at least half. Among equals those with more of the words in the title come first, then the
  // topics, papers and results before the modules and declarations.
  function mostWords(words) {
    words = [...new Set(words)].filter(w => !FUNCTION_WORDS.has(w));
    if (words.length < 2) return [];
    let most = Math.ceil(words.length / 2), found = [];
    for (const item of index) {
      if (kind && item.type !== kind) continue;
      const missing = words.filter(w => !hasWord(item.match, w));
      const count = words.length - missing.length;
      if (count < most) continue;
      if (count > most) { most = count; found = []; }
      const titled = words.filter(w => hasWord(item.name, w)).length;
      const listed = !["Theorem", "Definition", "Alias", "Module"].includes(item.type) || item.keys.length && item.type !== "Module";
      found.push({item, missing, words: words.length, score: titled + (listed ? 0.5 : 0)});
    }
    return found;
  }

  function append(count) {
    const end = Math.min(shown + count, results.length);
    const fragment = document.createDocumentFragment();
    for (; shown < end; ++shown) {
      const {item, missing} = results[shown];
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
      if (missing?.length) {
        const without = document.createElement("p");
        without.className = "without";
        without.textContent = "Not found here: " + missing.join(", ");
        link.append(without);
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
    if (!citation && !["Paper", "Book", "Topic", "Literature", "Catalogue", "Family"].includes(kind) && (q || kind)) loadMoreIndexes();
    results = [];
    for (const item of index) {
      const score = rank(item, q, words, citation, raw);
      if (score) results.push({item,score});
    }
    const some = !results.length && !loading && !citation && words.length > 1;
    if (some) results = mostWords(words);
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
    partial.hidden = !some || !results.length;
    if (!partial.hidden) {
      const {missing, words: all} = results[0];
      const count = `${results.length.toLocaleString()} result${results.length === 1 ? "" : "s"} with ${all - missing.length} of ${all} words.`;
      status.textContent = `No result has all words. ${count}${failed ? " " + status.textContent : ""}`;
    }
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

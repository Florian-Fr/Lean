#!/usr/bin/env python3
"""Build the static website of the Catalogue of Topological Bounds.

Usage (from the catalogue directory):

    python3 scripts/site.py [--export build/entries.json] [--out _site] [--source-url URL]
                            [--site-url URL] [--check-links]

Reads the data (`data/`) and, if given, the JSON of `lake exe topbounds-export`, and writes a
static site: a landing page (headline numbers, search, featured entries); the entries with
search and filters; a page per entry (the bound, status, Lean declarations with their types,
axioms, copy buttons and source links, derived bounds, references with BibTeX, a citation); a
page per space family, per invariant and per relation; the diagram of the relations between the
invariants; a look-up of every bound known for a space (client-side, from `catalogue.json`); a
page on how to use a bound; and the downloads `catalogue.json`, `search.json`,
`references.bib` and `catalogue-data.zip` (the YAML files and schemas).

Formulas are typeset in the browser by KaTeX, which is bundled (`site-assets/katex/`, see
`NOTICE`): the site needs no server and no content delivery network. The site's own style and
scripts are `site-assets/site.css` and `site-assets/*.js`; everything in `site-assets/` is
copied to `assets/`.

`--source-url` is the prefix of links to source files in the public repository (default
https://github.com/Florian-Fr/Lean/blob/main/); `--site-url` the address of the published site,
for citations and canonical links (default https://florian-fr.github.io/Lean/catalogue/, the
catalogue's section of the project's website). `--check-links` checks that every
relative link of the generated pages resolves, and fails otherwise.
"""

from __future__ import annotations

import argparse
import datetime
import html
import json
import math
import re
import shutil
import sys
import zipfile
from types import SimpleNamespace
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catdata  # noqa: E402
from catdata import (ALLOWED_AXIOMS, FAMILIES, RELATION_SYMBOLS, ROOT, STATUSES,  # noqa: E402
                     Catalogue, entry_bounds, entry_invariants)

DEFAULT_SOURCE_URL = "https://github.com/Florian-Fr/Lean/blob/main/"
DEFAULT_SITE_URL = "https://florian-fr.github.io/Lean/catalogue/"
TITLE = "Catalogue of Topological Bounds"
ASSETS = ROOT / "site-assets"

# Entries shown on the landing page (those that exist, in this order).
FEATURED = ["sphere.z2.ind", "box-complex.z2.chain", "tverberg-test.sym.ozaydin",
            "rips-sphere.z2.sandwich", "products.z2k.hopf", "kneser-hypergraph.sym"]

RELATION_TEX = {"eq": "=", "le": r"\le", "ge": r"\ge"}

NAV = [("entries.html", "Entries"), ("families.html", "Spaces"),
       ("invariants.html", "Invariants"), ("relations.html", "Relations"),
       ("lookup.html", "Look up"), ("using.html", "Using a bound"), ("about.html", "About")]

# The diagram of the relations: positions of the invariants (centres, in the coordinates of the
# SVG), the columns, and the bend of the edges that would cross a node if drawn straight
# (positive: to the right of the direction of the edge). Invariants without a position are
# placed in a row below.
DIAGRAM_W, DIAGRAM_H = 960, 662
NODE_W, NODE_H = 164, 78
LAYOUT = {
    "genus": (420, 92), "ind": (420, 222), "ht": (420, 352), "coind": (420, 482),
    "conn": (420, 612),
    "chromatic": (140, 222),
    "volovikov": (690, 300), "fh-index": (860, 300), "maps": (860, 482), "g-index": (690, 612),
    "g-genus": (860, 612),
}
COLUMNS = [(140, "Combinatorial"), (420, "Free ℤ/2-spaces"), (775, "G-spaces and maps")]
BENDS = {"R1": 220, "R17": -220}

# TeX of the fixed text of the pages (kept out of f-string expressions).
T = SimpleNamespace(
    Z2=r"\mathbb Z/2",
    coind_ge_d=r"\operatorname{coind} X \ge d",
    X_to_Rd=r"X \to \mathbb R^d",
    X_to_Y=r"X \to Y",
    ind_Y_lt_d=r"\operatorname{ind} Y < d",
    chain_genus=r"1 + \operatorname{conn} X \le \operatorname{coind} X \le \operatorname{ht} X \le \operatorname{ind} X = g(X) - 1",
    X_mod_Z2=r"X/\mathbb Z_2",
    coind_Sd=r"\operatorname{coind} S^d = d",
    Sd_to_Rd=r"S^d \to \mathbb R^d",
    Rd=r"\mathbb R^d",
    unit_vector=r"(u_0, u) \in S^d",
    hyperplane=r"\{x : \langle u, x\rangle = u_0\}",
    conn_deleted_join=r"\operatorname{conn} (\Delta_N)^{*r}_\Delta \ge N - 1",
    volovikov_bound=r"(r-1)D - 1",
    Sr=r"\mathfrak S_r",
    tverberg_test_map=r"(\Delta_N)^{*r}_\Delta \to W_r^{\oplus(d+1)}",
    chi_ge_coind=r"\chi(G) \ge \operatorname{coind} B_0(G) + 1",
    box_chain=r"\omega(G) - 1 \le \operatorname{coind} B_0(G) \le \operatorname{ind} B_0(G) \le \chi(G) - 1",
    chain=r"1 + \operatorname{conn} X \le \operatorname{coind} X \le \operatorname{ht} X \le \operatorname{ind} X",
)
UNDERSCORE = r"\_"

ICON_COPY = ('<svg class="icon" viewBox="0 0 24 24" aria-hidden="true"><rect x="9" y="9" '
             'width="11" height="11" rx="2"/><path d="M5 15V6a2 2 0 0 1 2-2h9"/></svg>')
ICON_EXT = ('<svg class="icon" viewBox="0 0 24 24" aria-hidden="true"><path d="M14 4h6v6"/>'
            '<path d="M20 4l-9 9"/><path d="M18 14v5a1 1 0 0 1-1 1H5a1 1 0 0 1-1-1V7a1 1 0 0 1 '
            '1-1h5"/></svg>')
ICON_SEARCH = ('<svg class="icon" viewBox="0 0 24 24" aria-hidden="true"><circle cx="11" '
               'cy="11" r="7"/><path d="M20 20l-4-4"/></svg>')
LOGO = ('<svg class="logo" viewBox="0 0 32 32" aria-hidden="true"><circle cx="16" cy="16" '
        'r="12.5"/><ellipse cx="16" cy="16" rx="12.5" ry="4.6"/><path d="M7.2 7.2 24.8 24.8" '
        'class="logo-axis"/><circle cx="7.2" cy="7.2" r="2.6" class="logo-pt"/><circle cx="24.8" '
        'cy="24.8" r="2.6" class="logo-pt"/></svg>')


# --------------------------------------------------------------------------------------------
# Text and formulas
# --------------------------------------------------------------------------------------------
def esc(s) -> str:
    return html.escape(str(s), quote=True)


def prose(s) -> str:
    """Prose of the data as HTML: escaped, `code` in backticks; formulas in `$…$` stay for
    KaTeX's auto-render."""
    text = esc(s or "")
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", text)


def md(s) -> str:
    """The small Markdown of Lean docstrings: `code`, **bold**, *italic*, paragraphs."""
    out = []
    for para in re.split(r"\n\s*\n", (s or "").strip()):
        t = esc(" ".join(para.split()))
        t = re.sub(r"`([^`]+)`", r"<code>\1</code>", t)
        t = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", t)
        t = re.sub(r"(?<![\w*])\*([^*\s][^*]*?)\*(?![\w*])", r"<em>\1</em>", t)
        out.append(f"<p>{t}</p>")
    return "".join(out)


def im(t: str) -> str:
    """An inline formula for auto-render."""
    return r"\(" + esc(t) + r"\)"


def dm(t: str) -> str:
    """A displayed formula for auto-render."""
    return r"\[" + esc(t) + r"\]"


DOUBLE = {"Z": "ℤ", "R": "ℝ", "C": "ℂ", "F": "𝔽", "N": "ℕ", "Q": "ℚ"}
FRAK = {"S": "𝔖", "A": "𝔄"}
GREEK = {
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "varepsilon": "ε", "epsilon": "ϵ",
    "zeta": "ζ", "eta": "η", "theta": "θ", "iota": "ι", "kappa": "κ", "lambda": "λ", "mu": "μ",
    "nu": "ν", "xi": "ξ", "pi": "π", "rho": "ρ", "sigma": "σ", "tau": "τ", "varphi": "φ",
    "phi": "ϕ", "chi": "χ", "psi": "ψ", "omega": "ω", "Gamma": "Γ", "Delta": "Δ", "Theta": "Θ",
    "Lambda": "Λ", "Pi": "Π", "Sigma": "Σ", "Phi": "Φ", "Psi": "Ψ", "Omega": "Ω",
}
SYMBOLS = {
    "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥", "ne": "≠", "neq": "≠", "to": "→",
    "mapsto": "↦", "oplus": "⊕", "bigoplus": "⊕", "times": "×", "cdot": "·", "dots": "…",
    "ldots": "…", "cdots": "⋯", "in": "∈", "subseteq": "⊆", "subset": "⊂", "setminus": "∖",
    "sqcup": "⊔", "lfloor": "⌊", "rfloor": "⌋", "lceil": "⌈", "rceil": "⌉", "langle": "⟨",
    "rangle": "⟩", "emptyset": "∅", "infty": "∞", "sum": "∑", "prod": "∏", "partial": "∂",
    "Diamond": "◇", "pm": "±", "iff": "⟺", "Rightarrow": "⇒", "simeq": "≃", "cap": "∩",
    "cup": "∪", "colon": ":", "max": "max", "min": "min", "log": "log", "dim": "dim",
    "quad": " ", "ast": "∗",
}
SUP = dict(zip("0123456789+-−=()nijkdrN", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁻⁼⁽⁾ⁿⁱʲᵏᵈʳᴺ"))
SUB = dict(zip("0123456789+-−=()ijkrn", "₀₁₂₃₄₅₆₇₈₉₊₋₋₌₍₎ᵢⱼₖᵣₙ"))


def tex_plain(t: str) -> str:
    """A formula in TeX as readable Unicode (for titles, tooltips and search)."""
    t = t.replace(r"\{", "\x01").replace(r"\}", "\x02")
    t = re.sub(r"\\widetilde\{\\mathrm\{(\w+)\}\}", lambda m: m.group(1)[0] + "\u0303"
               + m.group(1)[1:], t)
    t = re.sub(r"\\mathbb\s*\{?([A-Z])\}?", lambda m: DOUBLE.get(m.group(1), m.group(1)), t)
    t = re.sub(r"\\mathfrak\s*\{?([A-Z])\}?", lambda m: FRAK.get(m.group(1), m.group(1)), t)
    t = re.sub(r"\\(?:operatorname|mathrm|text|textrm|mathit|mathbf)\{([^{}]*)\}", r"\1", t)
    t = t.replace(r"\not\to", "↛")
    t = re.sub(r"\\(?:bigl|bigr|Bigl|Bigr|left|right|textstyle|displaystyle)\b", "", t)
    t = re.sub(r"\\[,;: !]", " ", t)
    t = re.sub(r"\\([A-Za-z]+)", lambda m: GREEK.get(m.group(1), SYMBOLS.get(m.group(1),
                                                                             m.group(1))), t)
    t = t.replace("-", "−").replace(r"\|", "‖")

    def script(m: re.Match) -> str:
        table = SUP if m.group(1) == "^" else SUB
        body = m.group(2) if m.group(2) is not None else m.group(3)
        if all(c in table for c in body):
            return "".join(table[c] for c in body)
        return m.group(1) + (body if len(body) == 1 else "(" + body + ")")
    t = re.sub(r"([\^_])(?:\{([^{}]*)\}|(\S))", script, t)
    t = t.replace("{", "").replace("}", "")
    t = t.replace("\x01", "{").replace("\x02", "}")
    return re.sub(r"\s+", " ", t).strip()


def plain(s: str) -> str:
    """Prose with `$…$` formulas as plain Unicode text."""
    s = re.sub(r"\$([^$]*)\$", lambda m: tex_plain(m.group(1)), s or "")
    return s.replace("`", "")


def badge(status: str, small: bool = False) -> str:
    cls = "badge badge-" + esc(status) + (" badge-sm" if small else "")
    return (f'<span class="{cls}" title="{esc(STATUSES.get(status, ""))}">'
            f'<span class="dot" aria-hidden="true"></span>{esc(status)}</span>')


def copy_button(target: str, label: str, cls: str = "btn") -> str:
    return (f'<button type="button" class="{cls} copy" data-copy="{esc(target)}">'
            f'{ICON_COPY}<span>{esc(label)}</span></button>')


def count(n: int, noun: str) -> str:
    plural = noun[:-1] + "ies" if noun.endswith("y") else noun + "s"
    return f"{n} {noun if n == 1 else plural}"


def anchor(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "-", s).strip("-")


def entry_status_counts(cat: Catalogue) -> dict[str, int]:
    out: dict[str, int] = defaultdict(int)
    for e in cat.entries.values():
        out[e.get("status", "")] += 1
    return out


# --------------------------------------------------------------------------------------------
class Site:
    def __init__(self, cat: Catalogue, export: dict | None, out: Path, source_url: str,
                 site_url: str):
        self.cat = cat
        self.export = export or {}
        self.out = out
        self.source_url = source_url.rstrip("/") + "/"
        self.site_url = site_url.rstrip("/") + "/"
        self.lean = {r["decl"]: r for r in self.export.get("entries", [])}
        self.refs = {r["decl"]: r for r in self.export.get("references", []) if r.get("found")}
        self.pages: dict[str, str] = {}
        self.extra_files: dict[str, str] = {}
        self.year = datetime.date.today().year
        self.authors = citation_authors()

    # ---------------------------------------------------------------------------------------
    # The page frame
    # ---------------------------------------------------------------------------------------
    def page(self, path: str, title: str, body: str, *, plain_title: str | None = None,
             scripts: tuple[str, ...] = (), crumbs: list[tuple[str, str]] | None = None,
             description: str = "", lead: str = "", head_extra: str = "",
             bare: bool = False, current: str = "") -> None:
        """`title` is prose (formulas in `$…$`); `body` is HTML. `bare` pages draw their own
        heading (the landing page)."""
        up = "../" * path.count("/")
        plain_t = plain_title or plain(title)
        nav = "".join(
            f'<a href="{up}{href}"' + (' aria-current="page"' if href == current else "")
            + f">{esc(text)}</a>" for href, text in NAV)
        crumb_html = ""
        if crumbs:
            items = "".join(f'<li><a href="{up}{h}">{prose(t)}</a></li>' for h, t in crumbs)
            crumb_html = (f'<nav class="crumbs" aria-label="Breadcrumb"><ol>{items}'
                          f'<li aria-current="page">{prose(title)}</li></ol></nav>')
        heading = "" if bare else (f'{crumb_html}<h1 class="page-title">{prose(title)}</h1>'
                                   + (f'<p class="lead">{lead}</p>' if lead else ""))
        script_tags = "".join(f'<script defer src="{up}assets/{s}"></script>' for s in scripts)
        desc = description or ("Bounds on the ℤ/2-index and coindex, the Stiefel–Whitney height, "
                               "connectivity, the genus and equivariant maps for the spaces of "
                               "topological combinatorics, checked in Lean.")
        full_title = TITLE if path == "index.html" else f"{plain_t} · {TITLE}"
        self.pages[path] = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<title>{esc(full_title)}</title>
<meta name="description" content="{esc(desc)}">
<link rel="canonical" href="{esc(self.site_url + ("" if path == "index.html" else path))}">
<link rel="icon" href="{up}assets/favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="{up}assets/katex/katex.min.css">
<link rel="stylesheet" href="{up}assets/site.css">
<script defer src="{up}assets/katex/katex.min.js"></script>
<script defer src="{up}assets/katex/contrib/auto-render.min.js"></script>
<script defer src="{up}assets/site.js"></script>
{script_tags}{head_extra}
</head>
<body data-root="{up}">
<a class="skip" href="#main">Skip to content</a>
<header class="site-header">
<div class="wrap header-inner">
<a class="brand" href="{up}index.html">{LOGO}<span>{TITLE}</span></a>
<nav class="main-nav" aria-label="Main">{nav}</nav>
</div>
</header>
<main id="main" class="wrap">
{heading}
{body}
</main>
<footer class="site-footer">
<div class="wrap footer-inner">
<div>
<p class="footer-title">{TITLE}</p>
<p>Data and text: <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>.
Code: Apache License 2.0. Formulas typeset with <a href="https://katex.org">KaTeX</a> (MIT).</p>
</div>
<nav class="footer-nav" aria-label="Footer">
<a href="{up}downloads.html">Downloads</a>
<a href="{up}about.html#cite">Cite</a>
<a href="{up}about.html">About</a>
<a href="{esc(self.source_url.rsplit('/blob/', 1)[0])}">Source repository</a>
</nav>
</div>
</footer>
<div class="toast" role="status" aria-live="polite"></div>
</body>
</html>
"""

    # ---------------------------------------------------------------------------------------
    # Links and small pieces
    # ---------------------------------------------------------------------------------------
    def link_entry(self, label: str, up: str) -> str:
        e = self.cat.entries.get(label, {})
        return (f'<a class="label-link" href="{up}entries/{esc(label)}.html" '
                f'title="{esc(plain(e.get("title", "")))}"><code>{esc(label)}</code></a>')

    def inv_symbol(self, inv: str) -> str:
        i = self.cat.get("invariant").get(inv, {})
        return i.get("symbol_tex") or i.get("symbol", inv)

    def inv_chip(self, inv: str, up: str) -> str:
        i = self.cat.get("invariant").get(inv, {})
        return (f'<a class="chip chip-inv" href="{up}invariants/{esc(inv)}.html" '
                f'title="{esc(plain(i.get("name", inv)))}">{im(self.inv_symbol(inv))}</a>')

    def inv_link(self, inv: str, up: str) -> str:
        i = self.cat.get("invariant").get(inv, {})
        return f'<a href="{up}invariants/{esc(inv)}.html">{prose(i.get("name", inv))}</a>'

    def space_link(self, sid: str, up: str, symbol: bool = True) -> str:
        s = self.cat.get("space").get(sid, {})
        sym = f'{im(s["symbol_tex"])} ' if symbol and s.get("symbol_tex") else ""
        return (f'<a href="{up}families/{esc(s.get("family", ""))}.html#{esc(sid)}">'
                f'{sym}<span>{prose(s.get("name", sid))}</span></a>')

    def action_html(self, action: str) -> str:
        if action in ("none", "", None):
            return '<span class="muted">none</span>'
        a = self.cat.get("action").get(action)
        if not a:
            return esc(action)
        if a.get("group_tex") and a["group_tex"] in a["name"]:
            return prose(a["name"])
        g = im(a["group_tex"]) if a.get("group_tex") else esc(a["group"])
        return f"{prose(a['name'])} <span class=\"muted\">({g})</span>"

    def source_url_of(self, rec: dict) -> str:
        mod = rec.get("module", "")
        file = rec.get("file", "")
        prefix = {"TopBounds": "catalogue/", "TopComb": "lib/",
                  "PaperLib": "lib/Vendor/"}.get(mod.split(".")[0])
        if prefix is None or not file:
            return ""
        lines = rec.get("lines") or {}
        frag = f"#L{lines['start']}-L{lines['end']}" if lines else ""
        return self.source_url + prefix + file + frag

    def source_link(self, rec: dict, text: str = "Source") -> str:
        url = self.source_url_of(rec)
        if not url:
            return ""
        return f'<a class="ext" href="{esc(url)}">{esc(text)}{ICON_EXT}</a>'

    def space_tex(self, sid: str) -> str:
        return self.cat.get("space").get(sid, {}).get("symbol_tex", "")

    def inv_on_space(self, inv: str, space_tex: str) -> str:
        """The symbol of an invariant applied to a space: `\\operatorname{ind} X` and `S^n`
        give `\\operatorname{ind} S^n`."""
        sym = self.inv_symbol(inv)
        if not space_tex:
            return sym
        prefix = re.fullmatch(r"(.*\S)\s+X", sym)
        if prefix:
            arg = space_tex
            if re.search(r"\s(\\times|\\cdots|\+|\\setminus)\s", space_tex):
                arg = r"\left(" + space_tex + r"\right)"
            return prefix.group(1) + " " + arg
        return re.sub(r"(?<![\\A-Za-z])X(?![A-Za-z])", lambda _m: space_tex, sym, count=1)

    def bound_tex(self, e: dict) -> str:
        """The whole bound as one TeX formula."""
        if e.get("bound_tex"):
            return e["bound_tex"]
        rel = e.get("relation")
        if rel in RELATION_TEX:
            lhs = " = ".join(self.inv_on_space(i, self.space_tex(e.get("space", "")))
                             for i in entry_invariants(e))
            return f"{lhs} {RELATION_TEX[rel]} {e.get('bound', '')}"
        return r"\text{" + plain(e.get("bound", "")) + "}"

    # ---------------------------------------------------------------------------------------
    # Derived bounds
    # ---------------------------------------------------------------------------------------
    def derived(self, e: dict) -> list[tuple[str, str, str, list[str]]]:
        """Bounds that follow from the entry by the implications of the relations, at most three
        steps: (invariant, relation, bound in TeX, chain of relation ids). Facts the entry
        states are not repeated."""
        act = self.cat.get("action").get(e.get("action", "none"), {})
        free_z2 = bool(act) and act.get("group") == "ℤ/2" and act.get("free")
        # the implications are relations between invariants of free ℤ/2-spaces
        if not entry_bounds(e) or not free_z2:
            return []
        start = []
        for inv, rel, b in entry_bounds(e):
            for r in (("le", "ge") if rel == "eq" else (rel,)):
                start.append((inv, r, b, []))
        known = {(i, r) for i, r, _, _ in start}
        out = []
        frontier = start
        for _ in range(3):
            nxt = []
            for inv, r, b, chain in frontier:
                for rid in self.relation_ids():
                    R = self.cat.get("relation")[rid]
                    for imp in R.get("implications", []) or []:
                        if imp["from"] != {"invariant": inv, "relation": r}:
                            continue
                        key = (imp["to"]["invariant"], imp["to"]["relation"])
                        if key in known:
                            continue
                        known.add(key)
                        fact = (key[0], key[1], combine(imp["bound"], b), chain + [rid])
                        out.append(fact)
                        nxt.append(fact)
            frontier = nxt
        return out

    def relation_ids(self) -> list[str]:
        return sorted(self.cat.get("relation"), key=lambda x: int(x[1:]))

    def edges(self) -> list[tuple[str, str, str]]:
        """The edges of the diagram: (relation, from, to)."""
        out = []
        for rid in self.relation_ids():
            R = self.cat.get("relation")[rid]
            if R.get("edges"):
                pairs = [(x["from"], x["to"]) for x in R["edges"]]
            else:
                pairs = [(i["from"]["invariant"], i["to"]["invariant"])
                         for i in R.get("implications", []) or []]
            seen = set()
            for a, b in pairs:
                key = frozenset((a, b))
                if key in seen:
                    continue
                seen.add(key)
                out.append((rid, a, b))
        return out

    # ---------------------------------------------------------------------------------------
    def build(self) -> None:
        self.build_index()
        self.build_entries()
        self.build_families()
        self.build_invariants()
        self.build_relations()
        for label in self.cat.entries:
            self.build_entry(label)
        self.build_lookup()
        self.build_using()
        self.build_downloads()
        self.build_about()

    # ---------------------------------------------------------------------------------------
    # Entry cards
    # ---------------------------------------------------------------------------------------
    def entry_search_text(self, label: str) -> str:
        e = self.cat.entries[label]
        s = self.cat.get("space").get(e.get("space"), {})
        parts = [label, plain(e.get("title", "")), plain(e.get("statement", "")),
                 tex_plain(self.bound_tex(e)), plain(s.get("name", "")),
                 " ".join(e.get("keywords", []) or []),
                 " ".join(plain(self.cat.get("invariant").get(i, {}).get("name", i))
                          + " " + self.cat.get("invariant").get(i, {}).get("symbol", i)
                          for i in entry_invariants(e)),
                 " ".join(x["decl"] for x in e.get("lean", []) or [])]
        return " ".join(parts).lower()

    def entry_card(self, label: str, up: str, filters: bool = False, heading: str = "h3") -> str:
        e = self.cat.entries[label]
        space = self.cat.get("space").get(e.get("space"), {})
        attrs = ""
        if filters:
            data = {
                "family": space.get("family", ""),
                "invariant": " ".join(entry_invariants(e)),
                "status": e.get("status", ""),
                "application": " ".join(e.get("applications", []) or []),
                "sharp": "yes" if str(e.get("sharp", "")).lower().startswith(
                    ("yes", "tight", "each")) else "no",
                "search": self.entry_search_text(label),
            }
            attrs = " " + " ".join(f'data-{k}="{esc(v)}"' for k, v in data.items())
        invs = "".join(self.inv_chip(i, up) for i in entry_invariants(e))
        action = self.cat.get("action").get(e.get("action", "none"))
        group = (f'<span class="chip chip-group" title="{esc(plain(action["name"]))}">'
                 f'{im(action.get("group_tex", action["group"]))}</span>' if action else "")
        return f"""<article class="card entry-card"{attrs}>
<div class="card-top"><code class="label">{esc(label)}</code>{badge(e.get("status", ""), True)}</div>
<{heading} class="card-title"><a class="stretch" href="{up}entries/{esc(label)}.html">{prose(e.get("title", ""))}</a></{heading}>
<div class="bound">{im(self.bound_tex(e))}</div>
<div class="card-meta"><span class="meta-space">{im(space.get("symbol_tex", "")) if space.get("symbol_tex") else ""} {prose(space.get("name", ""))}</span>{group}{invs}</div>
</article>"""

    # ---------------------------------------------------------------------------------------
    # Landing page
    # ---------------------------------------------------------------------------------------
    def lean_stats(self) -> tuple[int, bool]:
        """The number of Lean declarations of the entries, and whether all of them are in the
        export with only the standard axioms."""
        if self.export:
            recs = self.export.get("entries", [])
            ok = bool(recs) and all(set(r.get("axioms", [])) <= ALLOWED_AXIOMS for r in recs)
            return len(recs), ok
        n = sum(1 for e in self.cat.entries.values() for x in e.get("lean", []) or []
                if not x.get("planned"))
        return n, False

    def build_index(self) -> None:
        cat = self.cat
        n_lean, kernel_ok = self.lean_stats()
        counts = entry_status_counts(cat)
        stats = [(len(cat.entries), "entries", "entries.html"),
                 (len(cat.get("space")), "spaces", "families.html"),
                 (len(cat.get("invariant")), "invariants", "invariants.html"),
                 (len(cat.get("relation")), "relations", "relations.html"),
                 (n_lean, "Lean declarations", "about.html#lean")]
        stat_html = "".join(f'<a class="stat" href="{h}"><span class="stat-n">{n}</span>'
                            f'<span class="stat-l">{esc(t)}</span></a>' for n, t, h in stats)
        status_line = " · ".join(f"{counts[s]} {s}" for s in STATUSES if counts.get(s))
        kernel = (f"All {n_lean} Lean declarations are checked by Lean's kernel and depend only on "
                  "the axioms <code>propext</code>, <code>Classical.choice</code> and "
                  "<code>Quot.sound</code>." if kernel_ok else
                  "Lean statements are checked against the library <code>TopComb</code>.")
        featured = [lb for lb in FEATURED if lb in cat.entries][:6]
        if len(featured) < 3:
            featured = sorted(cat.entries)[:6]
        cards = "\n".join(self.entry_card(lb, "") for lb in featured)
        by_family: dict[str, list[str]] = defaultdict(list)
        for sid, s in sorted(cat.get("space").items()):
            by_family[s["family"]].append(sid)
        ent_by_family: dict[str, int] = defaultdict(int)
        for e in cat.entries.values():
            ent_by_family[cat.get("space").get(e.get("space"), {}).get("family")] += 1
        fam_cards = []
        for fam, title in FAMILIES.items():
            syms = [cat.get("space")[s].get("symbol_tex") for s in by_family[fam]
                    if cat.get("space")[s].get("symbol_tex")][:2]
            sym_html = " ".join(im(t) for t in syms)
            fam_cards.append(
                f'<a class="card family-card" href="families/{esc(fam)}.html">'
                f'<span class="family-syms">{sym_html}</span>'
                f'<span class="family-title">{esc(title)}</span>'
                f'<span class="muted small">{count(len(by_family[fam]), "space")} · '
                f'{count(ent_by_family[fam], "entry")}</span></a>')
        body = f"""<section class="hero">
<p class="eyebrow">Equivariant topology · topological combinatorics · Lean</p>
<h1 class="hero-title">{TITLE}</h1>
<p class="hero-lede">Bounds on the {im(T.Z2)}-index and coindex, the Stiefel–Whitney
height, connectivity, the genus and the existence of equivariant maps, for the spaces that
topological combinatorics uses as configuration spaces and test spaces. Every entry records its
bound with conventions, sources and a permanent label, and the formalized entries carry a Lean
statement that is proved and checked by Lean's kernel.</p>
<form class="search" action="entries.html" method="get" role="search" autocomplete="off">
<label class="sr-only" for="site-search">Search the catalogue</label>
<div class="search-box">{ICON_SEARCH}<input id="site-search" name="q" type="search"
placeholder="Search entries, spaces, invariants, Lean names…" aria-autocomplete="list"
aria-controls="search-results" aria-expanded="false"><kbd class="kbd" aria-hidden="true">/</kbd></div>
<ul id="search-results" class="search-results" role="listbox" hidden></ul>
</form>
<div class="stats">{stat_html}</div>
<p class="kernel-note"><span class="check" aria-hidden="true">✓</span> {kernel}
<span class="muted">{esc(status_line)}.</span></p>
</section>

<section class="section">
<div class="section-head"><h2>Featured entries</h2><a class="more" href="entries.html">All {len(cat.entries)} entries →</a></div>
<div class="card-grid">
{cards}
</div>
</section>

<section class="section two-up">
<div class="card prose-card">
<h2>How to use a bound</h2>
<p>For a free {im(T.Z2)}-space the invariants form a chain</p>
<div class="formula-block">{dm(T.chain)}</div>
<p>and a lower bound turns into statements about maps: if {im(T.coind_ge_d)},
every odd map {im(T.X_to_Rd)} has a zero, every map {im(T.X_to_Rd)}
identifies two antipodal points, and there is no odd map {im(T.X_to_Y)} when
{im(T.ind_Y_lt_d)}.</p>
<p><a class="btn" href="using.html">The lemmas and worked examples →</a></p>
</div>
{self.lookup_teaser()}
</section>

<section class="section">
<div class="section-head"><h2>The relations between the invariants</h2><a class="more" href="relations.html">All {len(cat.get("relation"))} relations →</a></div>
{self.diagram_svg("")}
</section>

<section class="section">
<div class="section-head"><h2>Spaces</h2><a class="more" href="lookup.html">Look up a space →</a></div>
<div class="family-grid">
{"".join(fam_cards)}
</div>
</section>"""
        self.page("index.html", TITLE, body, bare=True, scripts=("search.js", "diagram.js"),
                  plain_title=TITLE)

    def lookup_teaser(self) -> str:
        """A card of the landing page: what the look-up shows for one space."""
        cat = self.cat
        sid = "sphere" if "sphere" in cat.get("space") else next(
            (e.get("space") for e in cat.entries.values()), "")
        sp = cat.get("space").get(sid, {})
        facts = []
        for label in sorted(cat.entries):
            e = cat.entries[label]
            if e.get("space") != sid or e.get("relation") not in RELATION_TEX:
                continue
            for inv, r, b in entry_bounds(e):
                facts.append((inv, f"{self.inv_on_space(inv, sp.get('symbol_tex', ''))} "
                              f"{RELATION_TEX[r]} {b}"))
            for inv, r, b, chain in self.derived(e):
                if not any(inv in entry_invariants(f) and f.get("space") == sid
                           for f in cat.entries.values()):
                    facts.append((inv, f"{self.inv_on_space(inv, sp.get('symbol_tex', ''))} "
                                  f"{RELATION_TEX[r]} {b}" + r"\quad\text{(" + ", ".join(chain) + ")}"))
        order = ["conn", "coind", "ht", "ind", "genus"]
        facts.sort(key=lambda f: order.index(f[0]) if f[0] in order else 9)
        items = "".join(f"<li>{im(f[1])}</li>" for f in facts[:6])
        return (f'<div class="card prose-card"><h2>Look up a space</h2>'
                f'<p>Choose a space and see every bound known for it: the entries, and the bounds '
                f'that follow from them by the relations. For the {prose(sp.get("name", sid))} '
                f'{im(sp.get("symbol_tex", ""))}:</p><ul class="teaser-facts">{items}</ul>'
                f'<p><a class="btn" href="lookup.html?space={esc(sid)}">Look up a space →</a></p></div>')

    # ---------------------------------------------------------------------------------------
    # Entries
    # ---------------------------------------------------------------------------------------
    def build_entries(self) -> None:
        cat = self.cat

        def select(name: str, label: str, options: list[tuple[str, str]]) -> str:
            opts = "".join(f'<option value="{esc(v)}">{esc(t)}</option>' for v, t in options)
            return (f'<label class="field"><span>{esc(label)}</span><select name="{name}">'
                    f'<option value="">All</option>{opts}</select></label>')

        filters = "".join([
            f'<label class="field field-q"><span>Search</span><span class="search-box small">'
            f'{ICON_SEARCH}<input id="q" type="search" name="q" '
            f'placeholder="Label, title, space, Lean name…"></span></label>',
            select("family", "Space family", list(FAMILIES.items())),
            select("invariant", "Invariant",
                   [(k, f"{plain(v['name'])} ({v.get('symbol', k)})")
                    for k, v in sorted(cat.get("invariant").items())]),
            select("status", "Status", [(s, s) for s in STATUSES]),
            select("application", "Application",
                   [(k, v["name"]) for k, v in sorted(cat.get("application").items())]),
            select("sharp", "Sharpness", [("yes", "sharp"), ("no", "not known to be sharp")]),
        ])
        cards = "\n".join(self.entry_card(lb, "", filters=True, heading="h2")
                          for lb in sorted(cat.entries))
        body = f"""<form id="filters" class="filters" role="search" onsubmit="return false">
{filters}
<div class="filter-foot"><p id="count" class="muted small" aria-live="polite"></p>
<button type="reset" class="btn btn-quiet btn-sm" id="clear">Clear filters</button></div>
</form>
<div id="entries" class="card-list">
{cards}
</div>
<p id="empty" class="empty" hidden>No entry matches. <a href="entries.html">Clear the filters</a>
or <a href="lookup.html">look up a space</a>.</p>"""
        lead = (f"{len(cat.entries)} entries. Each has a permanent label "
                "<code>space.action.invariant</code>, a status and its sources; filter them by "
                "space family, invariant, status, application or sharpness.")
        self.page("entries.html", "Entries", body, lead=lead, current="entries.html")

    # ---------------------------------------------------------------------------------------
    # Space families
    # ---------------------------------------------------------------------------------------
    def build_families(self) -> None:
        cat = self.cat
        by_family: dict[str, list[str]] = defaultdict(list)
        for sid, s in sorted(cat.get("space").items()):
            by_family[s["family"]].append(sid)
        entries_by_space: dict[str, list[str]] = defaultdict(list)
        for label, e in sorted(cat.entries.items()):
            entries_by_space[e.get("space")].append(label)
            if e.get("target"):
                entries_by_space[e["target"]].append(label)
        cards = []
        for fam, title in FAMILIES.items():
            spaces = "".join(
                f'<li><a href="families/{esc(fam)}.html#{esc(s)}">'
                f'{im(cat.get("space")[s]["symbol_tex"]) if cat.get("space")[s].get("symbol_tex") else ""}'
                f' {prose(cat.get("space")[s]["name"])}</a></li>' for s in by_family[fam])
            n_ent = len({lb for s in by_family[fam] for lb in entries_by_space[s]})
            cards.append(f'<section class="card family-block"><h2><a href="families/{esc(fam)}.html">'
                         f'{esc(title)}</a></h2><p class="muted small">'
                         f'{count(len(by_family[fam]), "space")} · {count(n_ent, "entry")}</p><ul class="space-list">{spaces}</ul></section>')
        self.page("families.html", "Spaces", '<div class="family-blocks">' + "".join(cards)
                  + "</div>", current="families.html",
                  lead="The spaces of the catalogue by family. Each family page has a table of "
                       "the bounds of its spaces; <a href=\"lookup.html\">Look up</a> collects "
                       "every bound known for one space, including the derived ones.")
        invs = sorted(cat.get("invariant"))
        for fam, title in FAMILIES.items():
            parts = []
            used = [i for i in invs if any(i in entry_invariants(cat.entries[lb])
                                           for s in by_family[fam] for lb in entries_by_space[s])]
            if used:
                head = "".join(f"<th scope=\"col\">{self.inv_chip(i, '../')}</th>" for i in used)
                rows = []
                for sid in by_family[fam]:
                    cells = []
                    for inv in used:
                        labels = [lb for lb in entries_by_space[sid]
                                  if inv in entry_invariants(cat.entries[lb])]
                        cells.append("<td>" + "".join(
                            f'<div class="cell-bound">{im(self.cell_tex(cat.entries[lb], inv))}'
                            f' {self.link_entry(lb, "../")}</div>' for lb in labels) + "</td>")
                    rows.append(f"<tr><th scope=\"row\">{self.space_link(sid, '../')}</th>"
                                f"{''.join(cells)}</tr>")
                parts.append('<div class="table-wrap"><table class="table bounds-table"><thead>'
                             f'<tr><th scope="col">Space</th>{head}</tr></thead><tbody>'
                             + "".join(rows) + "</tbody></table></div>")
            for sid in by_family[fam]:
                s = cat.get("space")[sid]
                params = "".join(f"<dt>{im(k)}</dt><dd>{prose(v)}</dd>"
                                 for k, v in (s.get("parameters") or {}).items())
                lean = self.lean_list(s.get("lean", []), "../")
                ents = "".join(self.entry_card(lb, "../") for lb in entries_by_space[sid])
                sym = f'<span class="space-sym">{dm(s["symbol_tex"])}</span>' if s.get(
                    "symbol_tex") else ""
                parts.append(
                    f'<section class="space-section" id="{esc(sid)}">'
                    f'<div class="space-head"><h2>{prose(s["name"][:1].upper() + s["name"][1:])}</h2>{sym}</div>'
                    f"<p>{prose(s['definition'])}</p>"
                    + (f'<h3 class="h-small">Parameters</h3><dl class="params">{params}</dl>'
                       if params else "")
                    + (f'<h3 class="h-small">Lean</h3>{lean}' if lean else "")
                    + (f'<h3 class="h-small">Entries</h3><div class="card-grid">{ents}</div>'
                       if ents else '<p class="muted small">No entry yet.</p>')
                    + f'<p><a class="btn btn-sm" href="../lookup.html?space={esc(sid)}">'
                      f"All bounds for this space →</a></p></section>")
            self.page(f"families/{fam}.html", title, "\n".join(parts),
                      crumbs=[("families.html", "Spaces")], current="families.html")

    def cell_tex(self, e: dict, inv: str) -> str:
        rel = e.get("relation")
        if rel in RELATION_TEX:
            return r",\ ".join(f"{RELATION_TEX[r]} {b}" for i, r, b in entry_bounds(e)
                               if i == inv) or f"{RELATION_TEX[rel]} {e.get('bound', '')}"
        return {"no-map": r"\not\to", "map": r"\to", "zero": r"\text{zero}"}.get(rel, rel)

    def lean_list(self, refs: list[dict], up: str) -> str:
        """Lean references of spaces, invariants, actions and relations that exist (planned
        declarations are not shown)."""
        out = []
        for r in refs or []:
            if r.get("planned"):
                continue
            rec = self.refs.get(r["decl"])
            link = self.source_link(rec) if rec else ""
            note = f'<span class="lean-note">{prose(r["note"])}</span>' if r.get("note") else ""
            out.append(f'<li><code class="decl">{esc(r["decl"])}</code>{note}'
                       f'{(" " + link) if link else ""}</li>')
        return f'<ul class="lean-list">{"".join(out)}</ul>' if out else ""

    # ---------------------------------------------------------------------------------------
    # Invariants
    # ---------------------------------------------------------------------------------------
    def build_invariants(self) -> None:
        cat = self.cat
        cards = []
        for i, v in sorted(cat.get("invariant").items()):
            n = sum(1 for e in cat.entries.values() if i in entry_invariants(e))
            cards.append(f'<a class="card inv-card" href="invariants/{esc(i)}.html">'
                         f'<span class="inv-sym">{dm(v.get("symbol_tex", v["symbol"]))}</span>'
                         f'<span class="inv-name">{prose(v["name"])}</span>'
                         f'<span class="muted small">{count(n, "entry")}</span></a>')
        self.page("invariants.html", "Invariants", '<div class="inv-grid">' + "".join(cards)
                  + "</div>", current="invariants.html",
                  lead="Definitions and conventions are stated once, on the page of each "
                       "invariant; the entries link to them.")
        for inv, v in sorted(cat.get("invariant").items()):
            rels = []
            for rid in self.relation_ids():
                R = cat.get("relation")[rid]
                if any(inv in (a, b) for r2, a, b in self.edges() if r2 == rid):
                    rels.append(self.relation_item(rid, "../"))
            ents = [lb for lb, e in sorted(cat.entries.items()) if inv in entry_invariants(e)]
            lean = self.lean_list(v.get("lean"), "../")
            body = (f'<div class="inv-head"><div class="inv-sym big">'
                    f'{dm(v.get("symbol_tex", v["symbol"]))}</div>'
                    f'<p class="definition">{prose(v["definition"])}</p></div>'
                    + (f'<dl class="facts"><dt>Conventions</dt><dd>{prose(v["conventions"])}</dd>'
                       if v.get("conventions") else '<dl class="facts">')
                    + (f'<dt>Values</dt><dd><code>{esc(v["value_type"])}</code></dd>'
                       if v.get("value_type") else "") + "</dl>"
                    + (f'<h2>Lean</h2>{lean}' if lean else "")
                    + '<h2>Relations</h2>'
                    + f'<div class="diagram-inline">{self.diagram_svg("../", focus=inv, mini=True)}</div>'
                    + (f'<ul class="rel-list">{"".join(rels)}</ul>' if rels else
                       '<p class="muted">No relation of the catalogue involves this invariant '
                       'yet.</p>')
                    + f"<h2>Entries</h2>"
                    + ('<div class="card-grid">' + "".join(self.entry_card(lb, "../")
                                                           for lb in ents) + "</div>"
                       if ents else '<p class="muted">None yet.</p>')
                    + self.sources_html(v.get("sources")))
            self.page(f"invariants/{inv}.html", v["name"], body, scripts=("diagram.js",),
                      crumbs=[("invariants.html", "Invariants")], current="invariants.html")

    def relation_item(self, rid: str, up: str) -> str:
        R = self.cat.get("relation")[rid]
        return (f'<li><a class="rel-id" href="{up}relations/{rid}.html">{rid}</a> '
                f'<span><a href="{up}relations/{rid}.html">{prose(R["name"][:1].upper() + R["name"][1:])}</a>'
                f'<span class="rel-statement">{prose(R["statement"])}</span></span>'
                f'{badge(R["status"], True)}</li>')

    # ---------------------------------------------------------------------------------------
    # The diagram of the relations
    # ---------------------------------------------------------------------------------------
    def diagram_positions(self) -> dict[str, tuple[float, float]]:
        pos = {i: LAYOUT[i] for i in self.cat.get("invariant") if i in LAYOUT}
        extra = sorted(i for i in self.cat.get("invariant") if i not in LAYOUT)
        for k, i in enumerate(extra):
            pos[i] = (140 + 200 * (k % 4), DIAGRAM_H + 40 + 110 * (k // 4))
        return pos

    def diagram_svg(self, up: str, focus: str | None = None, mini: bool = False) -> str:
        cat = self.cat
        pos = self.diagram_positions()
        height = max(DIAGRAM_H, max(y for _, y in pos.values()) + 70)
        uid = "d" + str(len(self.pages)) + ("m" if mini else "") + (focus or "")
        hw, hh = NODE_W / 2, NODE_H / 2
        rects = {i: (x - hw, y - hh, x + hw, y + hh) for i, (x, y) in pos.items()}
        edges = self.edges()
        selfs: dict[str, list[str]] = defaultdict(list)
        parts = []
        groups: dict[frozenset, int] = defaultdict(int)
        for rid, a, b in edges:
            if a == b:
                if rid not in selfs[a]:
                    selfs[a].append(rid)
                continue
            if a not in pos or b not in pos:
                continue
            key = frozenset((a, b))
            k = groups[key]
            groups[key] += 1
            (x0, y0), (x1, y1) = pos[a], pos[b]
            bend = BENDS.get(rid)
            if bend is None:
                bend = 0.0
                others = [r for i, r in rects.items() if i not in (a, b)]
                for cand in (0, 160, -160, 240, -240):
                    if not curve_hits((x0, y0), (x1, y1), cand, others):
                        bend = cand
                        break
            bend += 44 * k * (1 if k % 2 else -1)
            dx, dy = x1 - x0, y1 - y0
            ln = math.hypot(dx, dy) or 1
            nx, ny = -dy / ln, dx / ln
            # the control point of a quadratic Bézier curve: twice the bend at the middle
            cx, cy = (x0 + x1) / 2 + nx * bend, (y0 + y1) / 2 + ny * bend
            sx, sy = border_point((x0, y0), (cx, cy) if bend else (x1, y1), hw + 3, hh + 3)
            ex, ey = border_point((x1, y1), (cx, cy) if bend else (x0, y0), hw + 9, hh + 9)
            if bend:
                d = f"M{sx:.1f},{sy:.1f} Q{cx:.1f},{cy:.1f} {ex:.1f},{ey:.1f}"
                mx = 0.25 * sx + 0.5 * cx + 0.25 * ex
                my = 0.25 * sy + 0.5 * cy + 0.25 * ey
            else:
                d = f"M{sx:.1f},{sy:.1f} L{ex:.1f},{ey:.1f}"
                mx, my = (sx + ex) / 2, (sy + ey) / 2
            R = cat.get("relation")[rid]
            label = f"{rid}: {plain(R['name'])}"
            cls = "edge" + (" is-focus" if focus in (a, b) else "")
            w = 12 + 8 * len(rid)
            parts.append(
                f'<a class="{cls}" href="{up}relations/{rid}.html" data-rel="{rid}" '
                f'data-from="{esc(a)}" data-to="{esc(b)}" aria-label="{esc(label)}">'
                f'<title>{esc(label)}</title>'
                f'<path class="edge-hit" d="{d}"/>'
                f'<path class="edge-line" d="{d}" marker-end="url(#{uid}-arrow)"/>'
                f'<g class="edge-chip" transform="translate({mx:.1f},{my:.1f})">'
                f'<rect x="{-w / 2:.1f}" y="-10" width="{w}" height="20" rx="10"/>'
                f'<text y="4" text-anchor="middle">{rid}</text></g></a>')
        nodes = []
        for inv, (x, y) in pos.items():
            v = cat.get("invariant")[inv]
            cls = "node" + (" is-current" if inv == focus else "")
            n_ent = sum(1 for e in cat.entries.values() if inv in entry_invariants(e))
            has_edges = any(inv in (a, b) and a != b for _, a, b in edges)
            if not has_edges:
                cls += " is-isolated"
            props = ""
            if selfs.get(inv):
                ids = selfs[inv]
                total = sum(8 * len(r) + 6 for r in ids) - 6
                xx = -total / 2
                links = []
                for r in ids:
                    links.append(f'<a class="prop" href="{up}relations/{r}.html" data-rel="{r}" '
                                 f'aria-label="{esc(r + ": " + plain(cat.get("relation")[r]["name"]))}">'
                                 f'<title>{esc(r + ": " + plain(cat.get("relation")[r]["name"]))}</title>'
                                 f'<text x="{xx:.1f}" y="{hh - 9:.1f}">{r}</text></a>')
                    xx += 8 * len(r) + 6
                props = f'<g class="props">{"".join(links)}</g>'
            name = plain(v["name"])
            short = re.sub(r"\s*\(.*\)$", "", name)
            nodes.append(
                f'<g class="{cls}" data-inv="{esc(inv)}" transform="translate({x},{y})">'
                f'<a class="node-link" href="{up}invariants/{esc(inv)}.html" '
                f'aria-label="{esc(name)}, {n_ent} entries"><title>{esc(name)}</title>'
                f'<rect x="{-hw}" y="{-hh}" width="{NODE_W}" height="{NODE_H}" rx="14"/>'
                f'<foreignObject x="{-hw}" y="{-hh + 6}" width="{NODE_W}" height="34">'
                f'<div xmlns="http://www.w3.org/1999/xhtml" class="node-sym">'
                f'{im(v.get("symbol_tex", v["symbol"]))}</div></foreignObject>'
                f'<text class="node-name" y="{10 if props else 16}" text-anchor="middle">'
                f'{esc(short)}</text></a>{props}</g>')
        cols = "".join(f'<text class="col-label" x="{x}" y="28" text-anchor="middle">'
                       f'{esc(t)}</text>' for x, t in COLUMNS)
        data = {
            "nodes": {i: {"name": v["name"], "symbol": v.get("symbol_tex", v["symbol"]),
                          "definition": v["definition"],
                          "url": f"{up}invariants/{i}.html",
                          "entries": sum(1 for e in cat.entries.values()
                                         if i in entry_invariants(e))}
                      for i, v in cat.get("invariant").items()},
            "edges": {rid: {"name": R["name"], "statement": R["statement"],
                            "status": R["status"], "url": f"{up}relations/{rid}.html"}
                      for rid, R in cat.get("relation").items()},
            "entriesUrl": f"{up}entries.html",
        }
        data_json = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
        svg = (f'<svg class="reldiagram{" mini" if mini else ""}" id="{uid}" '
               f'viewBox="0 0 {DIAGRAM_W} {height}" role="group" '
               f'aria-label="Diagram of the relations between the invariants">'
               f'<defs><marker id="{uid}-arrow" viewBox="0 0 10 10" refX="8" refY="5" '
               f'markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
               f'<path class="arrowhead" d="M0,0 L10,5 L0,10 z"/></marker>'
               f'<marker id="{uid}-arrow-hot" viewBox="0 0 10 10" refX="8" refY="5" '
               f'markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
               f'<path class="arrowhead-hot" d="M0,0 L10,5 L0,10 z"/></marker></defs>'
               f'<style>#{uid} .edge:hover .edge-line, #{uid} .edge:focus .edge-line, '
               f'#{uid} .edge.is-hot .edge-line, #{uid} .edge.is-focus .edge-line '
               f'{{ marker-end: url(#{uid}-arrow-hot); }}</style>'
               f'{cols}<g class="edges">{"".join(parts)}</g><g class="nodes">{"".join(nodes)}</g>'
               f'</svg>')
        if mini:
            return f'<div class="diagram-mini">{svg}</div>'
        return (f'<div class="diagram" data-diagram="{uid}">'
                f'<div class="diagram-canvas">{svg}</div>'
                f'<aside class="diagram-panel card" aria-live="polite"><div class="panel-body">'
                f'<p class="eyebrow">Diagram</p><p>Hover over or focus an invariant or a '
                f'relation to see it here; select it to open its page. Arrows go from the '
                f'invariant that gives a bound to the one that receives it; the identifiers '
                f'inside a box are properties of that invariant alone (monotonicity, products, '
                f'joins).</p></div></aside>'
                f'<script type="application/json" class="diagram-data">{data_json}</script>'
                f'</div>')

    def build_relations(self) -> None:
        cat = self.cat
        items = "".join(self.relation_card(rid, "") for rid in self.relation_ids())
        body = (f'{self.diagram_svg("")}'
                f'<p class="caption">For a free {im(T.Z2)}-space {im("X")}, '
                f'{im(T.chain_genus)} '
                f'(the last equality for paracompact {im(T.X_mod_Z2)}). The diagram follows '
                f'the parameter diagrams of Matoušek–Ziegler '
                f'(<a href="https://arxiv.org/abs/math/0208072">arXiv:math/0208072</a>) and '
                f'Daneshpajouh–Meunier (<a href="https://arxiv.org/abs/2307.00299">'
                f'arXiv:2307.00299</a>).</p>'
                f'<h2>All relations</h2><div class="rel-cards">{items}</div>')
        self.page("relations.html", "Relations between the invariants", body,
                  scripts=("diagram.js",), current="relations.html",
                  lead="Each relation is a lemma of <code>TopComb</code> (or, where marked, a "
                       "result from the literature). Its implications turn a bound on one "
                       "invariant into a bound on another; they give the derived bounds of the "
                       "entries and of the look-up.")
        for rid in self.relation_ids():
            self.build_relation(rid)

    def relation_card(self, rid: str, up: str) -> str:
        R = self.cat.get("relation")[rid]
        return (f'<article class="card rel-card" id="{rid}"><div class="card-top">'
                f'<span class="rel-id">{rid}</span>{badge(R["status"], True)}</div>'
                f'<h3 class="card-title"><a class="stretch" href="{up}relations/{rid}.html">'
                f'{prose(R["name"][:1].upper() + R["name"][1:])}</a></h3>'
                f'<p>{prose(R["statement"])}</p></article>')

    def implication_tex(self, imp: dict) -> str:
        f, t = imp["from"], imp["to"]
        lhs = f"{self.inv_symbol(f['invariant'])} {RELATION_TEX[f['relation']]} b"
        rhs = (f"{self.inv_symbol(t['invariant'])} {RELATION_TEX[t['relation']]} "
               f"{imp['bound'].replace('{b}', 'b')}")
        return f"{lhs} \\;\\Longrightarrow\\; {rhs}"

    def build_relation(self, rid: str) -> None:
        cat = self.cat
        R = cat.get("relation")[rid]
        parts = [f'<div class="rel-head">{badge(R["status"])}</div>',
                 f'<p class="statement-lg">{prose(R["statement"])}</p>']
        imps = R.get("implications") or []
        if imps:
            items = "".join(
                f'<li>{dm(self.implication_tex(i))}'
                + ('<span class="muted small">for free {}-actions</span>'.format(
                    im(r"\mathbb Z/2")) if i.get("requires") == "free-z2" else "")
                + "</li>" for i in imps)
            parts.append(f'<h2>Implications</h2><ul class="imp-list">{items}</ul>')
        invs = sorted({x for r2, a, b in self.edges() if r2 == rid for x in (a, b)})
        if invs:
            parts.append('<h2>Invariants</h2><p class="chips">'
                         + "".join(self.inv_chip(i, "../") for i in invs) + "</p>")
        lean = self.lean_list(R.get("lean"), "../")
        if lean:
            parts.append(f"<h2>Lean</h2>{lean}")
        users = [lb for lb in sorted(cat.entries)
                 if any(rid in chain for _, _, _, chain in self.derived(cat.entries[lb]))]
        if users:
            parts.append("<h2>Used in the derived bounds of</h2><p class=\"chips\">"
                         + " ".join(self.link_entry(lb, "../") for lb in users) + "</p>")
        parts.append(self.sources_html(R.get("sources")))
        ids = self.relation_ids()
        k = ids.index(rid)
        prev_l = f'<a href="{ids[k - 1]}.html">← {ids[k - 1]}</a>' if k > 0 else "<span></span>"
        next_l = (f'<a href="{ids[k + 1]}.html">{ids[k + 1]} →</a>' if k + 1 < len(ids)
                  else "<span></span>")
        parts.append(f'<nav class="pager" aria-label="Relations">{prev_l}'
                     f'<a href="../relations.html#{rid}">All relations</a>{next_l}</nav>')
        self.page(f"relations/{rid}.html", f"{rid}. {R['name'][:1].upper()}{R['name'][1:]}",
                  "\n".join(parts), crumbs=[("relations.html", "Relations")],
                  current="relations.html")

    # ---------------------------------------------------------------------------------------
    # References
    # ---------------------------------------------------------------------------------------
    def sources_html(self, sources, heading: str = "References") -> str:
        if not sources:
            return ""
        items = []
        for k, s in enumerate(sources):
            b = self.cat.bib.get(s["key"], {})
            cite = cite_text(b) if b else esc(s["key"])
            flag = ('<span class="flag ok" title="the location was checked against the printed '
                    'source">checked</span>' if s.get("checked") else
                    '<span class="flag" title="the location is not yet checked against the '
                    'printed source">location not checked</span>')
            bid = anchor(f"bib-{s['key']}-{k}")
            raw = b.get("raw", "")
            bib = (f'<details class="bibtex"><summary>BibTeX</summary>'
                   f'<div class="code-block"><pre id="{bid}">{esc(raw)}</pre>'
                   f'{copy_button("#" + bid, "Copy", "btn btn-sm code-copy")}</div></details>'
                   if raw else "")
            items.append(f'<li><div class="ref-cite">{cite}</div>'
                         f'<div class="ref-loc">{esc(s["loc"])} {flag}</div>{bib}</li>')
        return f'<h2 id="references">{esc(heading)}</h2><ol class="refs">{"".join(items)}</ol>'

    # ---------------------------------------------------------------------------------------
    # Entry pages
    # ---------------------------------------------------------------------------------------
    def entry_url(self, label: str) -> str:
        return f"{self.site_url}entries/{label}.html"

    def entry_bibtex(self, label: str, e: dict, first_decl: str | None) -> str:
        author = " and ".join(f"{fam}, {giv}" for giv, fam in self.authors) or "Frick, Florian"
        title = e.get("title", "").replace("&", r"\&")
        lab = label.replace("_", r"\_")
        lines = [f"@misc{{TopBounds:{label},",
                 f"  author       = {{{author}}},",
                 f"  title        = {{{{Catalogue of Topological Bounds}}, entry "
                 f"\\texttt{{{lab}}}: {title}}},",
                 f"  year         = {{{self.year}}},",
                 f"  howpublished = {{\\url{{{self.entry_url(label)}}}}},"]
        if first_decl:
            lines.append(f"  note         = {{Lean: \\texttt{{{first_decl.replace('_', UNDERSCORE)}}}}},")
        lines.append("}")
        return "\n".join(lines)

    def entry_text_citation(self, label: str, e: dict) -> str:
        names = ", ".join(f"{giv} {fam}" for giv, fam in self.authors) or "Florian Frick"
        return (f"{names}, Catalogue of Topological Bounds, entry {label}: "
                f"{plain(e.get('title', ''))}. {self.entry_url(label)} ({self.year}).")

    def build_entry(self, label: str) -> None:
        cat = self.cat
        e = cat.entries[label]
        up = "../"
        space = cat.get("space").get(e.get("space"), {})
        fam = space.get("family", "")
        lean = [x for x in e.get("lean", []) or [] if not x.get("planned")]
        first = lean[0]["decl"] if lean else None
        first_rec = self.lean.get(first) if first else None

        # header ------------------------------------------------------------------------
        actions = []
        if first_rec:
            actions.append(f'<button type="button" class="btn btn-primary copy" '
                           f'data-copy="#sig-0">{ICON_COPY}<span>Copy Lean statement</span></button>')
        actions.append(f'<a class="btn" href="#cite">{ICON_COPY}<span>Cite</span></a>')
        if first_rec and self.source_url_of(first_rec):
            actions.append(f'<a class="btn" href="{esc(self.source_url_of(first_rec))}">'
                           f'<span>Lean source</span>{ICON_EXT}</a>')
        facts = [("Space", self.space_link(e.get("space"), up))]
        if e.get("target"):
            facts.append(("Target", self.space_link(e["target"], up)))
        facts += [("Action", self.action_html(e.get("action", "none"))),
                  ("Invariant", " ".join(self.inv_chip(i, up) for i in entry_invariants(e))),
                  ("Sharp", prose(e.get("sharp", "not known")))]
        if e.get("topology"):
            facts.append(("Topology", prose(e["topology"])))
        if e.get("withdrawn_by"):
            facts.append(("Replaced by", self.link_entry(e["withdrawn_by"], up)))
        facts_html = "".join(f"<dt>{k}</dt><dd>{v}</dd>" for k, v in facts)
        head = f"""<header class="entry-head">
<div class="entry-eyebrow"><code class="label">{esc(label)}</code>{badge(e.get("status", ""))}</div>
<h1 class="page-title">{prose(e.get("title", ""))}</h1>
<div class="bound-hero">{dm(self.bound_tex(e))}</div>
<div class="entry-actions">{"".join(actions)}</div>
</header>"""

        # body --------------------------------------------------------------------------
        main = [f'<section id="statement"><h2>Statement</h2>'
                f'<p class="statement">{prose(e.get("statement", ""))}</p>'
                f'<dl class="facts">{facts_html}</dl>']
        if e.get("parameters"):
            params = "".join(f"<dt>{im(k)}</dt><dd>{prose(v)}</dd>"
                             for k, v in e["parameters"].items())
            main.append(f'<h3 class="h-small">Parameters</h3><dl class="params">{params}</dl>')
        if e.get("notes"):
            main.append(f'<div class="note"><strong>Conventions.</strong> {prose(e["notes"])}</div>')
        main.append("</section>")
        if lean:
            decls = []
            for k, x in enumerate(lean):
                rec = self.lean.get(x["decl"])
                covers = f'<p class="covers">{prose(x["covers"])}</p>' if x.get("covers") else ""
                did = "lean-" + anchor(x["decl"])
                if rec:
                    src = self.source_link(rec)
                    axioms = ", ".join(rec.get("axioms") or []) or "none"
                    doc = f'<div class="docstring">{md(rec["doc"])}</div>' if rec.get("doc") else ""
                    decls.append(
                        f'<article class="decl-card" id="{did}">'
                        f'<div class="decl-top"><code class="decl">{esc(x["decl"])}</code>'
                        f'<span class="kind">{esc(rec.get("kind", ""))}</span></div>'
                        f'{covers}{doc}'
                        f'<div class="code-block"><pre class="lean" id="sig-{k}">'
                        f'{esc(rec["signature"])}</pre>'
                        f'{copy_button("#sig-" + str(k), "Copy", "btn btn-sm code-copy")}</div>'
                        f'<p class="decl-foot muted small">Module <code>{esc(rec["module"])}</code>'
                        f' · axioms: {esc(axioms)}{(" · " + src) if src else ""}</p></article>')
                else:
                    decls.append(f'<article class="decl-card" id="{did}"><div class="decl-top">'
                                 f'<code class="decl">{esc(x["decl"])}</code></div>{covers}'
                                 f'</article>')
            mod = first_rec.get("module") if first_rec else None
            use = (f'<p class="muted small">To use it: <code>import {esc(mod)}</code>, then '
                   f'<code>{esc(first)}</code>.</p>' if mod else "")
            main.append(f'<section id="lean"><h2>Lean</h2>{use}{"".join(decls)}</section>')
        der = self.derived(e)
        if der:
            items = []
            sp = self.space_tex(e.get("space", ""))
            for inv, r, b, chain in der:
                via = " ".join(f'<a class="chip chip-rel" href="../relations/{c}.html" '
                               f'title="{esc(plain(cat.get("relation")[c]["name"]))}">{c}</a>'
                               for c in chain)
                items.append(f'<li>{im(self.inv_on_space(inv, sp) + " " + RELATION_TEX[r] + " " + b)}'
                             f'<span class="via">by {via}</span></li>')
            main.append('<section id="derived"><h2>Derived bounds</h2>'
                        '<p class="muted small">From the bound of the entry by the implications '
                        'of the relations.</p>'
                        f'<ul class="derived">{"".join(items)}</ul></section>')
        main.append(f'<section>{self.sources_html(e.get("sources"))}</section>')
        bib = self.entry_bibtex(label, e, first)
        text = self.entry_text_citation(label, e)
        main.append(f"""<section id="cite"><h2>Cite this entry</h2>
<p class="muted small">The label <code>{esc(label)}</code> is permanent.</p>
<div class="cite-tabs" role="tablist">
<button type="button" role="tab" aria-selected="true" aria-controls="cite-text" id="tab-text">Text</button>
<button type="button" role="tab" aria-selected="false" aria-controls="cite-bib" id="tab-bib">BibTeX</button>
</div>
<div class="code-block" id="cite-text" role="tabpanel" aria-labelledby="tab-text"><pre class="nomath wrap" id="cite-text-pre">{esc(text)}</pre>{copy_button("#cite-text-pre", "Copy", "btn btn-sm code-copy")}</div>
<div class="code-block" id="cite-bib" role="tabpanel" aria-labelledby="tab-bib" hidden><pre class="nomath" id="cite-bib-pre">{esc(bib)}</pre>{copy_button("#cite-bib-pre", "Copy", "btn btn-sm code-copy")}</div>
</section>""")

        # aside -------------------------------------------------------------------------
        toc = [("statement", "Statement")]
        if lean:
            toc.append(("lean", "Lean"))
        if der:
            toc.append(("derived", "Derived bounds"))
        if e.get("sources"):
            toc.append(("references", "References"))
        toc.append(("cite", "Cite"))
        aside = ['<nav class="toc" aria-label="On this page"><p class="eyebrow">On this page</p><ul>'
                 + "".join(f'<li><a href="#{a}">{t}</a></li>' for a, t in toc) + "</ul></nav>"]
        apps = [a for a in e.get("applications") or [] if a in cat.get("application")]
        if apps:
            aside.append('<div class="aside-block"><p class="eyebrow">Applications</p><ul>'
                         + "".join(f'<li><a href="../entries.html?application={esc(a)}">'
                                   f'{esc(cat.get("application")[a]["name"])}</a></li>'
                                   for a in apps) + "</ul></div>")
        if e.get("related"):
            aside.append('<div class="aside-block"><p class="eyebrow">Related entries</p><ul>'
                         + "".join(f'<li>{self.link_entry(r, up)}<span class="muted small">'
                                   f'{prose(cat.entries.get(r, {}).get("title", ""))}</span></li>'
                                   for r in e["related"]) + "</ul></div>")
        if e.get("keywords"):
            aside.append('<div class="aside-block"><p class="eyebrow">Keywords</p><p class="chips">'
                         + "".join(f'<a class="chip" href="../entries.html?q={esc(k)}">{esc(k)}</a>'
                                   for k in e["keywords"]) + "</p></div>")
        aside.append('<div class="aside-block"><p class="eyebrow">Contributors</p><p class="small">'
                     + esc("; ".join(e.get("contributors", []))) + "</p></div>")
        aside.append(f'<div class="aside-block"><a class="btn btn-sm" '
                     f'href="../lookup.html?space={esc(e.get("space", ""))}">All bounds for '
                     f'this space →</a></div>')
        body = (head + '<div class="entry-layout"><article class="entry-main">' + "\n".join(main)
                + '</article><aside class="entry-aside">' + "".join(aside) + "</aside></div>")
        crumbs = [("entries.html", "Entries")]
        if fam:
            crumbs.append((f"families/{fam}.html", FAMILIES.get(fam, fam)))
        self.page(f"entries/{label}.html", e.get("title", label), body, bare=True,
                  plain_title=f"{label}: {plain(e.get('title', ''))}", current="entries.html",
                  description=plain(e.get("statement", ""))[:300],
                  head_extra="")
        # the breadcrumbs of a bare page
        crumb_html = ('<nav class="crumbs" aria-label="Breadcrumb"><ol>'
                      + "".join(f'<li><a href="{up}{h}">{esc(t)}</a></li>' for h, t in crumbs)
                      + f'<li aria-current="page"><code>{esc(label)}</code></li></ol></nav>')
        p = f"entries/{label}.html"
        self.pages[p] = self.pages[p].replace('<header class="entry-head">',
                                              crumb_html + '<header class="entry-head">', 1)

    # ---------------------------------------------------------------------------------------
    # Look up a space
    # ---------------------------------------------------------------------------------------
    def build_lookup(self) -> None:
        body = """<div class="lookup">
<form class="lookup-form card" id="lookup-form" onsubmit="return false">
<label class="field"><span>Space family</span><select id="lk-family"></select></label>
<label class="field"><span>Space</span><select id="lk-space"></select></label>
<fieldset class="lk-params" id="lk-params" hidden><legend>Parameters</legend>
<div id="lk-param-fields" class="param-fields"></div>
<p class="muted small">Optional: fill in values to evaluate the bounds that are explicit
formulas.</p></fieldset>
</form>
<div id="lk-result" class="lookup-result" aria-live="polite">
<noscript><p>The look-up needs JavaScript. The <a href="families.html">pages of the space
families</a> list the same bounds.</p></noscript>
<p class="muted">Loading the catalogue…</p>
</div>
</div>"""
        self.page("lookup.html", "Look up a space", body, scripts=("lookup.js",),
                  current="lookup.html",
                  lead="Choose a space to see every bound known for it: the entries about it, "
                       "and the bounds that follow from them by the relations, each linked to "
                       "its entry and its Lean statement.")

    # ---------------------------------------------------------------------------------------
    # Using a bound
    # ---------------------------------------------------------------------------------------
    def use_lemmas(self) -> list[tuple[int, str, str, list[tuple[str, dict]]]]:
        """The lemmas of use, from the notes "U1: …", "U4 (name): …", "U1, numerical form" of
        the Lean references of the data: (number, name, statement, [(declaration, reference)])."""
        found: dict[int, dict] = {}
        for kind, ident, d, x in catdata.lean_refs(self.cat):
            m = re.match(r"U(\d+)\b(.*)", x.get("note", "") or "")
            if not m or x.get("planned"):
                continue
            slot = found.setdefault(int(m.group(1)), {"name": "", "statement": "", "decls": []})
            mm = re.match(r"\s*(?:\(([^)]*)\))?\s*:\s*(.*)", m.group(2))
            if mm and not slot["statement"]:
                slot["name"], slot["statement"] = mm.group(1) or "", mm.group(2)
            slot["decls"].append((d, x))
        return [(n, v["name"], v["statement"], v["decls"]) for n, v in sorted(found.items())]

    def build_using(self) -> None:
        cat = self.cat
        lemmas = []
        for n, name, statement, decls in self.use_lemmas():
            items = []
            for d, x in decls:
                rec = self.refs.get(d)
                link = (" " + self.source_link(rec)) if rec else ""
                note = re.sub(r"^U\d+\b\s*(\([^)]*\))?\s*[:,]?\s*", "", x.get("note", ""))
                if note == statement:
                    note = ""
                items.append(f'<li><code class="decl">{esc(d)}</code>'
                             f'<span class="lean-note">{prose(note)}</span>{link}</li>')
            lemmas.append(f'<article class="card use-card"><div class="card-top">'
                          f'<span class="rel-id">U{n}</span>'
                          + (f'<span class="muted small">{esc(name)}</span>' if name else "")
                          + '</div>'
                          f'<p class="statement">{prose(statement)}</p>'
                          f'<ul class="lean-list">{"".join(items)}</ul></article>')

        def ent(label: str) -> str:
            return self.link_entry(label, "") if label in cat.entries else f"<code>{esc(label)}</code>"
        examples = f"""<article class="card example">
<h3>From Borsuk–Ulam to the ham sandwich theorem</h3>
<p>{ent("sphere.z2.ind")} gives {im(T.coind_Sd)}. By U2, every odd map
{im(T.Sd_to_Rd)} has a zero. For {im("d")} measures in {im(T.Rd)}, the map
that sends a unit vector {im(T.unit_vector)} to the differences of the measures of the two
sides of the hyperplane {im(T.hyperplane)} is odd; its zero is a
hyperplane that bisects all {im("d")} measures.</p>
</article>
<article class="card example">
<h3>The topological Tverberg theorem for prime powers</h3>
<p>{ent("deleted-join-simplex.sym.conn")} gives
{im(T.conn_deleted_join)}. For {im("N = (r-1)(d+1)")} this is
{im(T.volovikov_bound)} with {im("D = d + 1")}, so by U5 (Volovikov), for {im("r")} a prime power,
every {im(T.Sr)}-map {im(T.tverberg_test_map)} has a
zero: the test map of the topological Tverberg problem, entry {ent("tverberg-test.sym.ozaydin")}.</p>
</article>
<article class="card example">
<h3>Chromatic numbers from box complexes</h3>
<p>U6 turns a lower bound for the coindex or the height of the box complex {im("B_0(G)")} into
a lower bound {im(T.chi_ge_coind)} for the chromatic number.
{ent("box-complex.z2.chain")} places this in the chain
{im(T.box_chain)};
for Kneser hypergraphs see {ent("kneser-hypergraph.sym")}.</p>
</article>"""
        body = f"""<div class="prose">
<p>The invariants of the catalogue bound what equivariant maps can do. A bound becomes a
statement about maps, zeros and covers through a few lemmas of <code>TopComb</code>
(<code>TopComb.Index.Use</code>), here U1–U{max((u[0] for u in self.use_lemmas()), default=0)},
each with its Lean declarations. For a free {im(T.Z2)}-space {im("X")}:</p>
<div class="formula-block">{dm(T.chain)}</div>
<p>so a lower bound on the connectivity, the coindex or the height can be fed into U1–U4, and an
upper bound on the index of a target space into U1. The <a href="relations.html">relations</a>
make these steps; the <a href="lookup.html">look-up</a> collects, for one space, the bounds that
follow.</p>
</div>
<h2>The lemmas</h2>
<div class="card-grid use-grid">{"".join(lemmas)}</div>
<h2>Worked examples</h2>
<div class="card-grid">{examples}</div>"""
        self.page("using.html", "How to use a bound", body, current="using.html",
                  lead="From a bound in the catalogue to a theorem about maps, zeros and "
                       "covers.")

    # ---------------------------------------------------------------------------------------
    # Downloads and about
    # ---------------------------------------------------------------------------------------
    def catalogue_json(self) -> dict:
        cat = self.cat
        entries = []
        for label in sorted(cat.entries):
            e = dict(cat.entries[label])
            lean = []
            for x in e.get("lean", []) or []:
                if x.get("planned"):
                    continue
                rec = self.lean.get(x["decl"], {})
                y = dict(x, **{k: v for k, v in rec.items()
                               if k in ("kind", "module", "file", "lines", "signature", "type",
                                        "axioms")})
                if self.source_url_of(rec):
                    y["url"] = self.source_url_of(rec)
                lean.append(y)
            e["lean"] = lean
            e["bound_display"] = self.bound_tex(e)
            e["bounds"] = [{"invariant": i, "relation": r, "bound": b}
                           for i, r, b in entry_bounds(cat.entries[label])]
            e["derived"] = [{"invariant": i, "relation": r, "bound": b, "via": c}
                            for i, r, b, c in self.derived(cat.entries[label])]
            entries.append(e)
        return {
            "name": TITLE,
            "license": "CC-BY-4.0",
            "formulas": "TeX: prose fields between $…$; bound (eq, le, ge), bound_display, "
                        "symbol_tex and group_tex in math mode",
            "lean": self.export.get("lean"),
            "families": FAMILIES,
            "statuses": STATUSES,
            "entries": entries,
            "spaces": cat.get("space"),
            "invariants": cat.get("invariant"),
            "actions": cat.get("action"),
            "relations": cat.get("relation"),
            "applications": cat.get("application"),
        }

    def search_index(self) -> list[dict]:
        cat = self.cat
        out = []
        for label in sorted(cat.entries):
            e = cat.entries[label]
            out.append({"kind": "entry", "title": e.get("title", ""), "label": label,
                        "status": e.get("status"), "url": f"entries/{label}.html",
                        "text": self.entry_search_text(label)})
        for sid, s in sorted(cat.get("space").items()):
            out.append({"kind": "space", "title": s["name"], "label": s.get("symbol_tex", ""),
                        "url": f"lookup.html?space={sid}",
                        "text": " ".join([sid, plain(s["name"]), plain(s["definition"]),
                                          tex_plain(s.get("symbol_tex", ""))]).lower()})
        for i, v in sorted(cat.get("invariant").items()):
            out.append({"kind": "invariant", "title": v["name"],
                        "label": v.get("symbol_tex", ""), "url": f"invariants/{i}.html",
                        "text": " ".join([i, plain(v["name"]), v["symbol"],
                                          plain(v["definition"])]).lower()})
        for rid in self.relation_ids():
            R = cat.get("relation")[rid]
            out.append({"kind": "relation", "title": R["name"], "label": rid,
                        "url": f"relations/{rid}.html",
                        "text": " ".join([rid, plain(R["name"]), plain(R["statement"])]).lower()})
        return out

    def build_downloads(self) -> None:
        body = """<div class="card-grid">
<a class="card dl-card" href="catalogue.json"><span class="dl-name">catalogue.json</span>
<span>Every entry with its Lean declarations (kind, type, axioms, source lines), its displayed bound
and derived bounds, and the spaces, invariants, actions, relations and applications. Formulas are
TeX.</span></a>
<a class="card dl-card" href="catalogue-data.zip"><span class="dl-name">catalogue-data.zip</span>
<span>The YAML data files and their JSON Schemas.</span></a>
<a class="card dl-card" href="references.bib"><span class="dl-name">references.bib</span>
<span>The sources, as BibTeX.</span></a>
<a class="card dl-card" href="search.json"><span class="dl-name">search.json</span>
<span>The search index of this site.</span></a>
</div>
<p class="muted">The data and the text are licensed under CC BY 4.0, the code under the Apache
License 2.0.</p>"""
        self.page("downloads.html", "Downloads", body)

    def build_about(self) -> None:
        statuses = "".join(f"<tr><td>{badge(s)}</td><td>{esc(t)}</td></tr>"
                           for s, t in STATUSES.items())
        names = ", ".join(f"{g} {f}" for g, f in self.authors) or "Florian Frick"
        author = " and ".join(f"{f}, {g}" for g, f in self.authors) or "Frick, Florian"
        bib = (f"@misc{{TopBounds,\n  author       = {{{author}}},\n"
               f"  title        = {{Catalogue of Topological Bounds}},\n"
               f"  year         = {{{self.year}}},\n"
               f"  howpublished = {{\\url{{{self.site_url}}}}}\n}}")
        n_lean, kernel_ok = self.lean_stats()
        body = f"""<div class="prose">
<p>The catalogue collects bounds for the spaces that topological combinatorics uses as
configuration spaces and test spaces, in terms of the {im(T.Z2)}-index and coindex, the
Stiefel–Whitney height, connectivity, the genus, further equivariant invariants, and the existence
of equivariant maps. Each entry records the bound with its conventions, sources and status, and,
where it has one, a Lean statement checked against the library <code>TopComb</code>.</p>

<h2>Labels and statuses</h2>
<p>Each entry has a permanent label <code>space.action.invariant</code> (the action left out when
there is none). A withdrawn entry keeps its label and points to its replacement. The status says
how far an entry is checked by Lean:</p>
<div class="table-wrap"><table class="table"><tbody>{statuses}</tbody></table></div>

<h2 id="lean">Lean</h2>
<p>Lean statements are tagged <code>@[topbounds "label"]</code> in the Lake package
<code>topBounds</code>. A check compares the data with the tagged declarations in both directions
and verifies that the theorems depend only on the axioms <code>propext</code>,
<code>Classical.choice</code> and <code>Quot.sound</code>; the modules are replayed through Lean's
kernel. {"This build lists " + str(n_lean) + " declarations" + (", all with the standard axioms only." if kernel_ok else ".")}
Derived bounds follow from an entry by the implications of the relations; each is shown with the
relations used.</p>

<h2>Related resources</h2>
<p>The catalogue borrows from three community databases: from the <a href="https://www.lmfdb.org">LMFDB</a>
its permanent labels, definitions stated once and linked everywhere, status flags and downloads;
from the <a href="https://oeis.org">OEIS</a> one record per object with references,
cross-references, keywords and contributors, and withdrawn entries that keep their number; from
<a href="https://topology.pi-base.org">π-Base</a> its data model of spaces, properties and
theorems, with deductions shown together with the theorems they use. Unlike π-Base, the
properties here are numerical bounds, and the deductions are the derived bounds.</p>

<h2 id="cite">Citing the catalogue</h2>
<p>Cite an entry by its label (each entry page has a citation to copy); cite the catalogue as:</p>
<div class="code-block"><pre class="nomath" id="cite-cat">{esc(bib)}</pre>{copy_button("#cite-cat", "Copy", "btn btn-sm code-copy")}</div>

<h2>How it was made</h2>
<p>The Lean code was written by AI coding agents under the direction of {esc(names)}. The website
is generated from the data by <code>scripts/site.py</code>; formulas are typeset by
<a href="https://katex.org">KaTeX</a> (MIT License), which the site bundles.</p>
</div>"""
        self.page("about.html", "About the catalogue", body, current="about.html")

    # ---------------------------------------------------------------------------------------
    def write(self) -> None:
        if self.out.exists():
            shutil.rmtree(self.out)
        self.out.mkdir(parents=True)
        for path, text in self.pages.items():
            p = self.out / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
        (self.out / "catalogue.json").write_text(
            json.dumps(self.catalogue_json(), indent=1, ensure_ascii=False) + "\n",
            encoding="utf-8")
        (self.out / "search.json").write_text(
            json.dumps(self.search_index(), ensure_ascii=False, separators=(",", ":")) + "\n",
            encoding="utf-8")
        shutil.copy(ROOT / "data" / "references.bib", self.out / "references.bib")
        shutil.copytree(ASSETS, self.out / "assets")
        (self.out / ".nojekyll").write_text("", encoding="utf-8")
        with zipfile.ZipFile(self.out / "catalogue-data.zip", "w", zipfile.ZIP_DEFLATED) as z:
            for sub in ("data", "schema"):
                for f in sorted((ROOT / sub).rglob("*")):
                    if f.is_file():
                        z.write(f, f.relative_to(ROOT).as_posix())
            for f in ("LICENSE-DATA",):
                if (ROOT / f).is_file():
                    z.write(ROOT / f, f)


# --------------------------------------------------------------------------------------------
# Geometry of the diagram
# --------------------------------------------------------------------------------------------
def border_point(c: tuple[float, float], toward: tuple[float, float], hw: float,
                 hh: float) -> tuple[float, float]:
    """Where the ray from the centre `c` of a box of half-sizes `hw`, `hh` toward `toward`
    leaves the box."""
    dx, dy = toward[0] - c[0], toward[1] - c[1]
    if dx == 0 and dy == 0:
        return c
    t = min(hw / abs(dx) if dx else math.inf, hh / abs(dy) if dy else math.inf)
    return c[0] + t * dx, c[1] + t * dy


def curve_hits(p0, p1, bend: float, rects: list[tuple[float, float, float, float]]) -> bool:
    """Whether the quadratic curve from `p0` to `p1` with the given bend passes through one of
    the boxes (with a margin)."""
    dx, dy = p1[0] - p0[0], p1[1] - p0[1]
    ln = math.hypot(dx, dy) or 1
    cx = (p0[0] + p1[0]) / 2 - dy / ln * bend
    cy = (p0[1] + p1[1]) / 2 + dx / ln * bend
    for k in range(1, 40):
        t = k / 40
        x = (1 - t) ** 2 * p0[0] + 2 * (1 - t) * t * cx + t * t * p1[0]
        y = (1 - t) ** 2 * p0[1] + 2 * (1 - t) * t * cy + t * t * p1[1]
        for x0, y0, x1, y1 in rects:
            if x0 - 12 <= x <= x1 + 12 and y0 - 12 <= y <= y1 + 12:
                return True
    return False


# --------------------------------------------------------------------------------------------
def combine(template: str, bound: str) -> str:
    """Fill a bound (TeX) into the template of an implication ("{b} + 1"), adding integer
    constants where the bound ends in one ("n - 1" and "{b} + 1" give "n")."""
    m = re.fullmatch(r"\{b\}\s*([+−-])\s*(\d+)", template.strip())
    if not m:
        return template.replace("{b}", bound)
    shift = int(m.group(2)) * (1 if m.group(1) == "+" else -1)
    bm = re.fullmatch(r"(.*?)\s*([+−-])\s*(\d+)", bound.strip())
    if bm and bm.group(1):
        total = int(bm.group(3)) * (1 if bm.group(2) == "+" else -1) + shift
        base = bm.group(1)
    elif re.fullmatch(r"-?\d+", bound.strip()):
        return str(int(bound) + shift)
    else:
        total, base = shift, bound.strip()
        if not re.fullmatch(r"[\w′']+", base):
            base = f"({base})"
    if total == 0:
        return base
    return f"{base} {'+' if total > 0 else '-'} {abs(total)}"


def citation_authors() -> list[tuple[str, str]]:
    """The authors of CITATION.cff: (given names, family names)."""
    f = ROOT / "CITATION.cff"
    if not f.is_file():
        return []
    try:
        import yaml
        data = yaml.safe_load(f.read_text(encoding="utf-8")) or {}
    except Exception:  # noqa: BLE001
        return []
    return [(a.get("given-names", ""), a.get("family-names", ""))
            for a in data.get("authors", []) or [] if isinstance(a, dict)]


def cite_text(b: dict) -> str:
    authors = b.get("author", "")
    names = []
    for a in authors.split(" and "):
        a = a.strip()
        if not a:
            continue
        last = a.split(",")[0] if "," in a else a.split()[-1]
        names.append(detex(last))
    title = detex(b.get("title", ""))
    year = b.get("year", "")
    venue = detex(b.get("journal", "") or b.get("publisher", "") or b.get("booktitle", ""))
    link = ""
    if b.get("eprint"):
        link = f' <a href="https://arxiv.org/abs/{esc(b["eprint"])}">arXiv:{esc(b["eprint"])}</a>'
    elif b.get("doi"):
        link = f' <a href="https://doi.org/{esc(b["doi"])}">doi:{esc(b["doi"])}</a>'
    venue_html = f", {esc(venue)}" if venue else ""
    return (f'<span class="ref-authors">{esc(", ".join(names))}</span>, '
            f'<i>{esc(title)}</i>{venue_html} ({esc(year)}).{link}')


TEX_ACCENTS = {'"': "̈", "'": "́", "`": "̀", "v": "̌", "^": "̂",
               "~": "̃", "c": "̧"}


def detex(s: str) -> str:
    import unicodedata

    def acc(m: re.Match) -> str:
        return unicodedata.normalize("NFC", m.group(2).replace("\\", "") + TEX_ACCENTS[m.group(1)])
    s = re.sub(r"\{?\\([\"'`v^~c])\{?\\?([A-Za-z])\}?\}?", acc, s)
    s = s.replace("--", "–").replace("\\&", "&").replace("{", "").replace("}", "").replace("$", "")
    return s


def check_links(out: Path) -> list[str]:
    bad = []
    href = re.compile(r'(?:href|src)="([^"]+)"')
    for f in sorted(out.rglob("*.html")):
        text = f.read_text(encoding="utf-8")
        ids = set(re.findall(r'id="([^"]+)"', text))
        for target in href.findall(text):
            if re.match(r"^[a-z]+:", target):
                continue
            target = html.unescape(target)
            path, _, frag = target.partition("#")
            path = path.partition("?")[0]
            dest = (f.parent / path).resolve() if path else f
            if not dest.is_file():
                bad.append(f"{f.relative_to(out)}: dangling link {target}")
            elif frag and dest.suffix == ".html":
                dest_ids = ids if dest == f else set(
                    re.findall(r'id="([^"]+)"', dest.read_text(encoding="utf-8")))
                if frag not in dest_ids:
                    bad.append(f"{f.relative_to(out)}: missing anchor {target}")
    # the assets that the scripts fetch
    for name in ("catalogue.json", "search.json", "assets/site.js", "assets/lookup.js",
                 "assets/diagram.js", "assets/search.js"):
        if not (out / name).is_file():
            bad.append(f"missing {name}")
    return bad


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 epilog=__doc__.split("\n\n", 1)[1],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--export", type=Path, metavar="FILE",
                    help="the JSON of `lake exe topbounds-export`")
    ap.add_argument("--out", type=Path, default=ROOT / "_site", metavar="DIR")
    ap.add_argument("--source-url", default=DEFAULT_SOURCE_URL, metavar="URL")
    ap.add_argument("--site-url", default=DEFAULT_SITE_URL, metavar="URL")
    ap.add_argument("--check-links", action="store_true")
    args = ap.parse_args()
    cat = catdata.load()
    if cat.errors:
        for e in cat.errors:
            print(e)
        print("site: the data has errors (run scripts/check.py)")
        return 1
    export = catdata.load_export(args.export) if args.export else None
    site = Site(cat, export, args.out, args.source_url, args.site_url)
    site.build()
    site.write()
    print(f"site: {len(site.pages)} pages written to {args.out}")
    if args.check_links:
        bad = check_links(args.out)
        for b in bad:
            print(b)
        print(f"link check: {len(bad)} problem(s)")
        if bad:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

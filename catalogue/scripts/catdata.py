"""Loading the data of the Catalogue of Topological Bounds (used by check.py and site.py).

The data lives in `data/` of the catalogue package:

    data/entries/<label>.yaml       one entry each
    data/spaces/<id>.yaml           spaces
    data/invariants/<id>.yaml       invariants
    data/actions/<id>.yaml          group actions
    data/relations/<id>.yaml        relations between invariants (R1, R2, ...)
    data/applications/<id>.yaml     application areas
    data/references.bib             the sources

and is validated against `schema/<kind>.schema.json`.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
SCHEMA = ROOT / "schema"

# kind -> (directory, key of the identifier)
KINDS = {
    "entry": ("entries", "label"),
    "space": ("spaces", "id"),
    "invariant": ("invariants", "id"),
    "action": ("actions", "id"),
    "relation": ("relations", "id"),
    "application": ("applications", "id"),
}

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONTRIBUTOR_DEFAULT = "AI coding agents under the direction of Florian Frick"

FAMILIES = {
    "spheres": "Spheres, polytope boundaries, representation spheres",
    "sphere-products": "Products of spheres",
    "manifolds": "Projective spaces, Grassmannians, Stiefel manifolds, groups",
    "configuration": "Configuration spaces, deleted joins, chessboard complexes",
    "graphs": "Graph complexes",
    "metric": "Vietoris–Rips complexes and metric thickenings",
    "polytopes": "Polytopes",
}

STATUSES = {
    "formalized": "the whole statement has a Lean proof",
    "partial": "a stated range or special case has a Lean proof",
    "stated": "a Lean statement (a definition of a proposition), without proof",
    "literature": "recorded from the literature; no Lean statement",
    "withdrawn": "withdrawn; see the replacing entry",
}

RELATION_SYMBOLS = {"eq": "=", "le": "≤", "ge": "≥", "no-map": "no map", "map": "a map exists",
                    "zero": "every map has a zero"}


@dataclass
class Catalogue:
    """All data files, by kind and identifier, with the file each came from."""
    items: dict[str, dict[str, dict]] = field(default_factory=dict)
    files: dict[tuple[str, str], Path] = field(default_factory=dict)
    bib: dict[str, dict[str, str]] = field(default_factory=dict)
    errors: list[str] = field(default_factory=list)

    @property
    def entries(self) -> dict[str, dict]:
        return self.items["entry"]

    def get(self, kind: str) -> dict[str, dict]:
        return self.items[kind]


def entry_invariants(entry: dict) -> list[str]:
    inv = entry.get("invariant", [])
    return [inv] if isinstance(inv, str) else list(inv)


def entry_bounds(entry: dict) -> list[tuple[str, str, str]]:
    """The machine-readable bounds of an entry, as (invariant, relation, bound): its `bounds`
    when it has them, otherwise its `bound` for each of its invariants (only for the relations
    `eq`, `le` and `ge`)."""
    if entry.get("bounds"):
        return [(b["invariant"], b["relation"], b["bound"]) for b in entry["bounds"]]
    if entry.get("relation") not in ("eq", "le", "ge"):
        return []
    return [(inv, entry["relation"], entry.get("bound", "")) for inv in entry_invariants(entry)]


def rel(path: Path) -> str:
    try:
        return path.relative_to(ROOT).as_posix()
    except ValueError:
        return str(path)


BIB_ENTRY = re.compile(r"@(\w+)\s*\{\s*([^,\s]+)\s*,", re.M)
BIB_FIELD = re.compile(r"(\w+)\s*=\s*", re.M)


def parse_bib(text: str) -> dict[str, dict[str, str]]:
    """A small BibTeX reader: entry type, key and the fields of each entry (values with balanced
    braces or quotes). Enough for the catalogue's own file."""
    out: dict[str, dict[str, str]] = {}
    for m in BIB_ENTRY.finditer(text):
        typ, key = m.group(1).lower(), m.group(2)
        i = m.end()
        depth = 1
        j = i
        while j < len(text) and depth > 0:
            if text[j] == "{":
                depth += 1
            elif text[j] == "}":
                depth -= 1
            j += 1
        body = text[i:j - 1]
        fields: dict[str, str] = {"ENTRYTYPE": typ, "raw": text[m.start():j]}
        k = 0
        while True:
            fm = BIB_FIELD.search(body, k)
            if not fm:
                break
            name = fm.group(1).lower()
            p = fm.end()
            if p < len(body) and body[p] in "{\"":
                close = "}" if body[p] == "{" else "\""
                d, q = 1, p + 1
                while q < len(body) and d > 0:
                    if close == "}" and body[q] == "{":
                        d += 1
                    elif body[q] == close:
                        d -= 1
                    q += 1
                value = body[p + 1:q - 1]
                k = q
            else:
                q = body.find(",", p)
                q = len(body) if q < 0 else q
                value = body[p:q].strip()
                k = q
            fields[name] = " ".join(value.split())
        if key in out:
            out[key]["duplicate"] = "yes"
        else:
            out[key] = fields
    return out


def load(root: Path = ROOT) -> Catalogue:
    """Read every data file. Parse errors and identifier/file-name mismatches go to `errors`."""
    cat = Catalogue()
    data = root / "data"
    for kind, (sub, key) in KINDS.items():
        cat.items[kind] = {}
        d = data / sub
        if not d.is_dir():
            continue
        for f in sorted(d.iterdir()):
            if f.name.startswith("."):
                continue
            if f.suffix != ".yaml":
                cat.errors.append(f"{rel(f)}: not a .yaml file")
                continue
            try:
                obj = yaml.safe_load(f.read_text(encoding="utf-8"))
            except yaml.YAMLError as e:
                cat.errors.append(f"{rel(f)}: YAML error: {e}")
                continue
            if not isinstance(obj, dict):
                cat.errors.append(f"{rel(f)}: not a mapping")
                continue
            ident = obj.get(key)
            if ident != f.stem:
                cat.errors.append(f"{rel(f)}: {key} `{ident}` differs from the file name")
            if ident in cat.items[kind]:
                cat.errors.append(f"{rel(f)}: duplicate {key} `{ident}`")
                continue
            cat.items[kind][str(ident)] = obj
            cat.files[(kind, str(ident))] = f
    bib = data / "references.bib"
    if bib.is_file():
        cat.bib = parse_bib(bib.read_text(encoding="utf-8"))
        for k, v in cat.bib.items():
            if v.get("duplicate"):
                cat.errors.append(f"data/references.bib: duplicate key `{k}`")
    else:
        cat.errors.append("data/references.bib is missing")
    return cat


def load_export(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def lean_refs(cat: Catalogue) -> list[tuple[str, str, str, dict]]:
    """The Lean references of the spaces, invariants, actions and relations:
    (kind, id, declaration, record)."""
    out = []
    for kind in ("space", "invariant", "action", "relation"):
        for ident, obj in cat.get(kind).items():
            for r in obj.get("lean", []) or []:
                out.append((kind, ident, r["decl"], r))
    return out


def module_source(module: str) -> Path | None:
    """The source file of a module of the catalogue, of lib or of lib's vendored libraries, if
    it exists."""
    rel_path = Path(*module.split(".")).with_suffix(".lean")
    for base in (ROOT, ROOT.parent / "lib", ROOT.parent / "lib" / "Vendor"):
        if (base / rel_path).is_file():
            return base / rel_path
    return None

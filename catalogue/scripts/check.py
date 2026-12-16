#!/usr/bin/env python3
"""Check the data of the Catalogue of Topological Bounds, and the data against the Lean export.

Usage (from the catalogue directory):

    python3 scripts/check.py                              # the data alone, and Audit.lean
    python3 scripts/check.py --write-refs build/refs.txt  # the Lean references of the data
    lake build $(cat build/refs.modules.txt)              # their modules
    lake exe topbounds-export --refs build/refs.txt       # writes build/entries.json
    python3 scripts/check.py --export build/entries.json  # data against Lean, both directions
    python3 scripts/check.py --write-audit                # regenerate Audit.lean

The checks:

1. every data file against its JSON schema (`schema/`); labels and identifiers equal to the
   file names and unique; every reference to a space, action, invariant, relation, application,
   BibTeX key, related or replacing entry and invariant of a relation's edges resolves; formulas
   in prose fields are delimited by `$` in pairs; each status agrees with the Lean
   declarations named (`formalized` and `partial` name declarations, `stated` names a
   definition, `literature` names none);
2. `Audit.lean` equals the file generated from the data (a `#check` and an axiom guard for each
   declaration of a `formalized` or `partial` entry);
3. with `--export`: every declaration named by an entry is tagged in Lean with the entry's label,
   every tagged declaration is named by its entry; theorems of `formalized` and `partial` entries
   depend only on `propext`, `Classical.choice` and `Quot.sound`; `stated` entries name
   definitions of propositions; every Lean reference of the spaces, invariants, actions and
   relations exists (with the same axiom check for theorems).

A Lean declaration marked `planned: true` is one that is to be written: the check lists it and
does not fail on its absence (it warns once it exists, so that the mark is removed). Sources
whose `loc` is not marked `checked: true` are listed as warnings. `--strict` turns warnings into
errors. The exit status is 1 if there are errors.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catdata  # noqa: E402
from catdata import ALLOWED_AXIOMS, KINDS, ROOT, Catalogue, entry_invariants  # noqa: E402

AUDIT = ROOT / "Audit.lean"


class Report:
    def __init__(self) -> None:
        self.errors: list[str] = []
        self.warnings: list[str] = []
        self.planned: list[str] = []

    def error(self, msg: str) -> None:
        self.errors.append(msg)

    def warn(self, msg: str) -> None:
        self.warnings.append(msg)


def where(cat: Catalogue, kind: str, ident: str) -> str:
    f = cat.files.get((kind, ident))
    return catdata.rel(f) if f else f"{kind} {ident}"


# --------------------------------------------------------------------------------------------
# 1. The data
# --------------------------------------------------------------------------------------------
def check_schemas(cat: Catalogue, rep: Report) -> None:
    import json
    try:
        import jsonschema
    except ImportError:
        rep.error("the Python package jsonschema is missing (pip install jsonschema)")
        return
    for kind in KINDS:
        schema = json.loads((catdata.SCHEMA / f"{kind}.schema.json").read_text(encoding="utf-8"))
        validator = jsonschema.Draft202012Validator(schema)
        for ident, obj in cat.get(kind).items():
            for e in sorted(validator.iter_errors(obj), key=lambda e: list(e.absolute_path)):
                path = "/".join(str(p) for p in e.absolute_path) or "(top)"
                rep.error(f"{where(cat, kind, ident)}: {path}: {e.message}")


def check_sources(cat: Catalogue, rep: Report, kind: str, ident: str, sources, used: set) -> None:
    for s in sources or []:
        key = s.get("key")
        used.add(key)
        if key not in cat.bib:
            rep.error(f"{where(cat, kind, ident)}: source `{key}` is not in data/references.bib")
        if not s.get("checked", False):
            rep.warn(f"{where(cat, kind, ident)}: the location `{s.get('loc')}` in `{key}` "
                     "is not marked as checked against the printed source")


def check_references(cat: Catalogue, rep: Report) -> None:
    spaces, actions = cat.get("space"), cat.get("action")
    invariants, apps, entries = cat.get("invariant"), cat.get("application"), cat.entries
    used_bib: set[str] = set()
    for label, e in entries.items():
        w = where(cat, "entry", label)
        if e.get("space") not in spaces:
            rep.error(f"{w}: unknown space `{e.get('space')}`")
        if "target" in e and e["target"] not in spaces:
            rep.error(f"{w}: unknown target space `{e['target']}`")
        if e.get("action", "none") != "none" and e.get("action") not in actions:
            rep.error(f"{w}: unknown action `{e.get('action')}`")
        for inv in entry_invariants(e):
            if inv not in invariants:
                rep.error(f"{w}: unknown invariant `{inv}`")
        for b in e.get("bounds", []) or []:
            if b.get("invariant") not in entry_invariants(e):
                rep.error(f"{w}: bounds: `{b.get('invariant')}` is not an invariant of the entry")
        if e.get("bounds") and e.get("relation") not in ("eq", "le", "ge"):
            rep.error(f"{w}: `bounds` needs the relation `eq`, `le` or `ge`")
        for a in e.get("applications", []) or []:
            if a not in apps:
                rep.error(f"{w}: unknown application `{a}`")
        for r in e.get("related", []) or []:
            if r not in entries:
                rep.error(f"{w}: unknown related entry `{r}`")
            elif r == label:
                rep.error(f"{w}: an entry is not related to itself")
        status = e.get("status")
        if status == "withdrawn":
            if e.get("withdrawn_by") not in entries:
                rep.error(f"{w}: a withdrawn entry names its replacement in `withdrawn_by`")
        elif "withdrawn_by" in e:
            rep.error(f"{w}: `withdrawn_by` is only for withdrawn entries")
        lean = e.get("lean", []) or []
        proved = [x for x in lean if not x.get("planned")]
        if status in ("formalized", "partial", "stated") and not lean:
            rep.error(f"{w}: a `{status}` entry names its Lean declarations")
        if status in ("formalized", "partial") and lean and not proved:
            rep.error(f"{w}: a `{status}` entry names at least one declaration that exists")
        if status == "literature" and lean:
            rep.error(f"{w}: a `literature` entry names no Lean declaration")
        if status != "withdrawn" and not e.get("sources"):
            rep.error(f"{w}: an entry cites at least one source")
        decls = [x["decl"] for x in lean]
        if len(decls) != len(set(decls)):
            rep.error(f"{w}: a declaration is named twice")
        check_sources(cat, rep, "entry", label, e.get("sources"), used_bib)
    for kind in ("invariant", "relation"):
        for ident, obj in cat.get(kind).items():
            check_sources(cat, rep, kind, ident, obj.get("sources"), used_bib)
    for rid, r in cat.get("relation").items():
        for imp in r.get("implications", []) or []:
            for side in ("from", "to"):
                inv = imp.get(side, {}).get("invariant")
                if inv not in invariants:
                    rep.error(f"{where(cat, 'relation', rid)}: unknown invariant `{inv}`")
        for edge in r.get("edges", []) or []:
            for side in ("from", "to"):
                if edge.get(side) not in invariants:
                    rep.error(f"{where(cat, 'relation', rid)}: edges: unknown invariant "
                              f"`{edge.get(side)}`")
        if r.get("status") == "literature" and any(not x.get("planned") for x in r.get("lean", [])):
            rep.error(f"{where(cat, 'relation', rid)}: a `literature` relation names no "
                      "declaration that exists")
    check_formulas(cat, rep)
    seen: dict[str, str] = {}
    for label, e in entries.items():
        for x in e.get("lean", []) or []:
            if x["decl"] in seen and seen[x["decl"]] != label:
                rep.error(f"{where(cat, 'entry', label)}: `{x['decl']}` is also named by "
                          f"`{seen[x['decl']]}` (a declaration has one label)")
            seen[x["decl"]] = label
    for key in sorted(set(cat.bib) - used_bib):
        rep.warn(f"data/references.bib: `{key}` is cited nowhere")


def check_formulas(cat: Catalogue, rep: Report) -> None:
    """Prose fields write formulas in TeX between dollar signs: every string of the data has an
    even number of unescaped `$`, and no formula is empty."""
    def walk(kind: str, ident: str, x, path: str) -> None:
        if isinstance(x, dict):
            for k, v in x.items():
                walk(kind, ident, v, f"{path}/{k}" if path else str(k))
        elif isinstance(x, list):
            for i, v in enumerate(x):
                walk(kind, ident, v, f"{path}/{i}")
        elif isinstance(x, str):
            plain = x.replace("\\$", "")
            if plain.count("$") % 2 or "$$" in plain:
                rep.error(f"{where(cat, kind, ident)}: {path}: unbalanced `$` in {x!r}")
    for kind in KINDS:
        for ident, obj in cat.get(kind).items():
            walk(kind, ident, obj, "")


# --------------------------------------------------------------------------------------------
# 2. Audit.lean
# --------------------------------------------------------------------------------------------
AXIOMS_LINE = "[propext, Classical.choice, Quot.sound]"


def audit_text(cat: Catalogue) -> str:
    out = [
        "module",
        "",
        "import TopBounds",
        "",
        "/-!",
        "# Audit of the Catalogue of Topological Bounds",
        "",
        "For every declaration of an entry of status `formalized` or `partial`: its statement and",
        "a guard that it depends only on the axioms `propext`, `Classical.choice` and",
        "`Quot.sound`; for `stated` entries, the statement. Generated from the data by",
        "`python3 scripts/check.py --write-audit`; `scripts/check.py` checks that it is current.",
        "-/",
        "",
    ]
    for label in sorted(cat.entries):
        e = cat.entries[label]
        status = e.get("status")
        decls = [x["decl"] for x in e.get("lean", []) or [] if not x.get("planned")]
        if status not in ("formalized", "partial", "stated") or not decls:
            continue
        out += [f"-- {label} ({status})", ""]
        for d in decls:
            out.append(f"#check @{d}")
            if status != "stated":
                out += [f"/-- info: '{d}' depends on axioms:", f"{AXIOMS_LINE} -/",
                        "#guard_msgs (whitespace := lax) in",
                        f"#print axioms {d}"]
            out.append("")
    return "\n".join(out).rstrip("\n") + "\n"


def check_audit(cat: Catalogue, rep: Report) -> None:
    want = audit_text(cat)
    if not AUDIT.is_file():
        rep.error("Audit.lean is missing (python3 scripts/check.py --write-audit)")
    elif AUDIT.read_text(encoding="utf-8") != want:
        rep.error("Audit.lean is not the file generated from the data "
                  "(python3 scripts/check.py --write-audit)")


# --------------------------------------------------------------------------------------------
# 3. Data against the Lean export
# --------------------------------------------------------------------------------------------
def axioms_ok(rec: dict) -> bool:
    return set(rec.get("axioms", [])) <= ALLOWED_AXIOMS


def check_export(cat: Catalogue, export: dict, rep: Report) -> None:
    tagged = {r["decl"]: r for r in export.get("entries", [])}
    named: dict[str, str] = {}
    for label, e in sorted(cat.entries.items()):
        w = where(cat, "entry", label)
        status = e.get("status")
        for x in e.get("lean", []) or []:
            d = x["decl"]
            named[d] = label
            r = tagged.get(d)
            if x.get("planned"):
                if r is not None:
                    rep.warn(f"{w}: `{d}` is marked as planned but is tagged in Lean; "
                             "remove `planned`")
                else:
                    rep.planned.append(f"entry {label}: {d}")
                continue
            if r is None:
                rep.error(f"{w}: `{d}` is not tagged `@[topbounds \"{label}\"]` in the Lean "
                          "export (missing, renamed or untagged)")
                continue
            if r["label"] != label:
                rep.error(f"{w}: `{d}` is tagged with `{r['label']}` in Lean")
            if status in ("formalized", "partial"):
                if r["kind"] != "theorem":
                    rep.error(f"{w}: `{d}` is a {r['kind']}; a `{status}` entry names theorems")
                elif not axioms_ok(r):
                    rep.error(f"{w}: `{d}` depends on the axioms {r['axioms']}")
            elif status == "stated" and r["kind"] != "prop-def":
                rep.error(f"{w}: `{d}` is a {r['kind']}; a `stated` entry names definitions of "
                          "propositions")
            elif status in ("literature", "withdrawn"):
                rep.error(f"{w}: a `{status}` entry names no Lean declaration")
    for d, r in sorted(tagged.items()):
        if d not in named:
            loc = f"{r.get('file')}:{(r.get('lines') or {}).get('start', '?')}"
            if r["label"] in cat.entries:
                rep.error(f"{loc}: `{d}` is tagged `{r['label']}` but the entry does not name it")
            else:
                rep.error(f"{loc}: `{d}` is tagged with `{r['label']}`, which has no data file")
    # references of spaces, invariants, actions and relations
    found = {r["decl"]: r for r in export.get("references", [])}
    for kind, ident, d, x in catdata.lean_refs(cat):
        w = where(cat, kind, ident)
        r = found.get(d)
        if r is None:
            rep.error(f"{w}: `{d}` is not among the references of the export "
                      "(run the export with --refs, see --write-refs)")
            continue
        if not r.get("found"):
            if x.get("planned"):
                rep.planned.append(f"{kind} {ident}: {d} ({x['module']})")
            else:
                why = ("" if r.get("module_loaded")
                       else f"; module {x['module']} not built or missing")
                rep.error(f"{w}: `{d}` does not exist{why}")
            continue
        if x.get("planned"):
            rep.warn(f"{w}: `{d}` is marked as planned but exists; remove `planned`")
        if r.get("module") != x["module"]:
            rep.warn(f"{w}: `{d}` is declared in {r.get('module')}, not in {x['module']}")
        if r.get("kind") == "theorem" and not axioms_ok(r):
            rep.error(f"{w}: `{d}` depends on the axioms {r['axioms']}")


def write_refs(cat: Catalogue, path: Path) -> int:
    lines = ["# Lean references of the catalogue data (scripts/check.py --write-refs):",
             "# declaration and module, for `lake exe topbounds-export --refs`."]
    seen = set()
    for kind, ident, d, x in catdata.lean_refs(cat):
        if d not in seen:
            seen.add(d)
            lines.append(f"{d} {x['module']}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    # The modules of the references whose source files exist, for `lake build`.
    mods = sorted({x["module"] for _, _, _, x in catdata.lean_refs(cat)
                   if catdata.module_source(x["module"]) is not None})
    modules_file(path).write_text("".join(f"+{m}\n" for m in mods), encoding="utf-8")
    return len(seen)


def modules_file(refs: Path) -> Path:
    """The companion of a references file: the modules to build, one `+Module` per line."""
    return refs.with_name(refs.stem + ".modules" + refs.suffix)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 epilog=__doc__.split("\n\n", 1)[1],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--export", type=Path, metavar="FILE",
                    help="the JSON written by `lake exe topbounds-export`")
    ap.add_argument("--write-refs", type=Path, metavar="FILE",
                    help="write the Lean references of the data, for the export")
    ap.add_argument("--write-audit", action="store_true", help="regenerate Audit.lean")
    ap.add_argument("--strict", action="store_true", help="treat warnings as errors")
    ap.add_argument("--quiet", action="store_true", help="print only errors and the summary")
    args = ap.parse_args()

    cat = catdata.load()
    rep = Report()
    rep.errors += cat.errors
    check_schemas(cat, rep)
    check_references(cat, rep)
    if args.write_audit:
        AUDIT.write_text(audit_text(cat), encoding="utf-8")
        print(f"wrote {catdata.rel(AUDIT)}")
    check_audit(cat, rep)
    if args.write_refs:
        n = write_refs(cat, args.write_refs)
        print(f"wrote {n} references to {args.write_refs}, and the modules to build to "
              f"{modules_file(args.write_refs)}")
    if args.export:
        if not args.export.is_file():
            rep.error(f"{args.export} is missing (lake exe topbounds-export)")
        else:
            check_export(cat, catdata.load_export(args.export), rep)

    counts = {k: len(cat.get(k)) for k in KINDS}
    print("data: " + ", ".join(f"{n} {k} file(s)" for k, n in counts.items())
          + f", {len(cat.bib)} BibTeX entries")
    if rep.planned and not args.quiet:
        print(f"planned Lean declarations, not yet present ({len(rep.planned)}):")
        for p in rep.planned:
            print(f"  {p}")
    if rep.warnings and not args.quiet:
        print(f"warnings ({len(rep.warnings)}):")
        for w in rep.warnings:
            print(f"  {w}")
    if rep.errors:
        print(f"errors ({len(rep.errors)}):")
        for e in rep.errors:
            print(f"  {e}")
    failed = bool(rep.errors) or (args.strict and bool(rep.warnings))
    mode = "data and Lean export" if args.export else "data"
    print(f"check ({mode}): {len(rep.errors)} error(s), {len(rep.warnings)} warning(s), "
          f"{len(rep.planned)} planned declaration(s): {'FAILED' if failed else 'passed'}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

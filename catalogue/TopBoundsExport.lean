import TopBounds.Attr

/-!
# `lake exe topbounds-export`

Writes every declaration of the catalogue tagged with `@[topbounds "label"]` as JSON: its label,
name, module, source file and lines, kind (`theorem`, or `prop-def` for a definition of a
proposition), signature and type as Lean prints them, docstring, and the axioms it depends on.

Usage:

    lake exe topbounds-export [--out FILE] [--root MODULE] [--refs FILE]

* `--out FILE`: the output (default `build/entries.json`; `-` for standard output);
* `--root MODULE`: the module to load (default `TopBounds`, which imports every module of
  entries);
* `--refs FILE`: a list of further declarations, one per line as `Declaration Module`, such as the
  library lemmas named by the relations of the data (`scripts/check.py --write-refs` writes it).
  Each module whose compiled file exists is loaded too; the output records, for each
  declaration, whether it exists, and if so its kind, type and axioms, under `references`.

Build the catalogue (`lake build`) first: the executable loads the compiled modules.
-/

open Lean Meta

namespace TopBounds.Export

/-- The source file of a module, relative to the root of its package. -/
def sourceFile (mod : Name) : String :=
  "/".intercalate (mod.components.map (·.toString)) ++ ".lean"

/-- The module that declares a constant. -/
def moduleOf (env : Environment) (decl : Name) : Name :=
  (env.getModuleIdxFor? decl).map (env.header.moduleNames[·]!) |>.getD .anonymous

/-- The kind of a constant: `theorem`, `prop-def` (a definition of a proposition), `def`,
`inductive` or `other`. -/
def kindOf (info : ConstantInfo) : MetaM String := do
  match info with
  | .thmInfo _ => return "theorem"
  | .defnInfo d =>
    let isProp ← forallTelescopeReducing d.type fun _ body => return body.isProp
    return if isProp then "prop-def" else "def"
  | .inductInfo _ => return "inductive"
  | _ => return "other"

/-- The fields shared by tagged declarations and references: module, file, lines, kind,
signature, type, docstring and axioms. -/
def declFields (decl : Name) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let info ← getConstInfo decl
  let mod := moduleOf env decl
  let lines := match ← findDeclarationRanges? decl with
    | some r => Json.mkObj [("start", r.range.pos.line), ("end", r.range.endPos.line)]
    | none => Json.null
  let type := (← ppExpr info.type).pretty 100
  let sig := (← PrettyPrinter.ppSignature decl).fmt.pretty 100
  let doc ← findDocString? env decl
  let axioms := (← collectAxioms decl).qsort (·.toString < ·.toString)
  return [
    ("decl", decl.toString),
    ("module", mod.toString),
    ("file", sourceFile mod),
    ("lines", lines),
    ("kind", ← kindOf info),
    ("signature", sig),
    ("type", type),
    ("doc", match doc with | some d => Json.str d.trimAscii.copy | none => Json.null),
    ("axioms", Json.arr (axioms.map (Json.str ·.toString)))]

/-- The JSON record of one tagged declaration. -/
def entryJson (tag : Tag) : MetaM Json := do
  return Json.mkObj (("label", Json.str tag.label) :: (← declFields tag.declName))

/-- The JSON record of one reference `(declaration, module)`. -/
def refJson (ref : Name × Name) (loaded : Bool) : MetaM Json := do
  let (decl, mod) := ref
  if (← getEnv).contains decl then
    return Json.mkObj (("found", Json.bool true) :: ("requested_module", mod.toString) ::
      (← declFields decl))
  else
    return Json.mkObj [("decl", decl.toString), ("requested_module", mod.toString),
      ("found", false), ("module_loaded", loaded)]

/-- Options of the command line. -/
structure Options where
  /-- The output file, or `-`. -/
  out : String := "build/entries.json"
  /-- The module to load. -/
  root : Name := `TopBounds
  /-- The references file, if any. -/
  refs : Option String := none

/-- Parse the command line. -/
def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--out" :: f :: rest, o => parseArgs rest { o with out := f }
  | "--root" :: m :: rest, o => parseArgs rest { o with root := m.toName }
  | "--refs" :: f :: rest, o => parseArgs rest { o with refs := some f }
  | a :: _, _ => .error s!"unexpected argument `{a}`; usage: topbounds-export \
      [--out FILE] [--root MODULE] [--refs FILE]"

/-- Read a references file: lines `Declaration Module`; blank lines and `#` comments skipped. -/
def readRefs (file : String) : IO (Array (Name × Name)) := do
  let mut refs := #[]
  for line in ← IO.FS.lines file do
    let line := line.trimAscii.copy
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " " |>.filter (· ≠ "") with
    | [d, m] => refs := refs.push (d.toName, m.toName)
    | _ => throw <| IO.userError s!"{file}: expected `Declaration Module`, got `{line}`"
  return refs

end TopBounds.Export

open TopBounds TopBounds.Export in
/-- Load the compiled catalogue and write the JSON export. -/
unsafe def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  initSearchPath (← findSysroot)
  let refs ← match opts.refs with
    | some f => readRefs f
    | none => pure #[]
  -- the modules of the references whose compiled files exist
  let mut loaded : NameSet := {}
  for (_, m) in refs do
    if !loaded.contains m && m != opts.root then
      if ← (← findOLean m).pathExists then loaded := loaded.insert m
  let imports := #[{ module := opts.root : Import }] ++
    (loaded.toArray.qsort (·.toString < ·.toString)).map ({ module := · })
  enableInitializersExecution
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true) (leakEnv := true)
  let tags := (allTags env).qsort fun a b =>
    a.label < b.label || (a.label == b.label && a.declName.toString < b.declName.toString)
  let ctx : Core.Context := { fileName := "<topbounds-export>", fileMap := default }
  let ((entries, references), _) ← (MetaM.run' do
      let es ← tags.mapM entryJson
      let rs ← refs.mapM fun r => refJson r (r.2 == opts.root || loaded.contains r.2)
      return (es, rs)).toIO ctx { env }
  let json := Json.mkObj [
    ("format", 1),
    ("lean", Lean.versionString),
    ("root", opts.root.toString),
    ("entries", Json.arr entries),
    ("references", Json.arr references)]
  let text := json.pretty 100 ++ "\n"
  if opts.out == "-" then
    IO.print text
  else
    if let some dir := (System.FilePath.mk opts.out).parent then
      if dir.toString != "" then IO.FS.createDirAll dir
    IO.FS.writeFile opts.out text
    IO.println s!"topbounds-export: {entries.size} tagged declarations and {references.size} \
      references written to {opts.out}"
  return 0

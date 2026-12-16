module

public meta import Lean.Meta.Basic
public meta import Lean.Elab.Command

/-!
# The `topbounds` attribute

`@[topbounds "label"]` records that a declaration states (part of) the catalogue entry `label`,
the stable label of a file `data/entries/<label>.yaml`. The attribute stores the pair in the
environment extension `TopBounds.tagExt`; `lake exe topbounds-export` reads it from the compiled
catalogue and writes every tagged declaration with its statement and its axioms as JSON, which
`scripts/check.py` compares with the data files.

A label is a dot-separated sequence of words of lower-case letters, digits and hyphens, such as
`sphere.z2.ind` or `box-complex.kneser.z2`. A tagged declaration is a theorem or a definition of
a proposition (a statement without proof, for entries of status `stated`). One label can tag
several declarations, one declaration only one label.

The attribute follows the cross-reference attributes of Mathlib (`@[lmfdb]`, `@[oeis]`, …,
`Mathlib/Tactic/CrossRefAttribute.lean`).
-/

public meta section

open Lean Meta

namespace TopBounds

/-- A declaration tagged with a catalogue label. -/
structure Tag where
  /-- The tagged declaration. -/
  declName : Name
  /-- The label of its catalogue entry. -/
  label : String
  deriving Inhabited, BEq, Repr

/-- The tags of the catalogue, recorded by the `topbounds` attribute. The imported state is the
array of the entries of each imported module. -/
initialize tagExt : SimplePersistentEnvExtension Tag (Array (Array Tag)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun tags => tags
    addEntryFn := fun tags _ => tags
  }

/-- A word of a label: nonempty, lower-case letters, digits and inner hyphens. -/
def isLabelWord (w : String) : Bool :=
  !w.isEmpty && w.all (fun c => c.isLower || c.isDigit || c == '-') &&
    !w.startsWith "-" && !w.endsWith "-" && (w.splitOn "--").length == 1

/-- Whether a string is a well-formed catalogue label. -/
def isLabel (s : String) : Bool :=
  (s.splitOn ".").all isLabelWord

/-- Every tag of an environment: the tags of the imported modules and of the current one. -/
def allTags (env : Environment) : Array Tag :=
  (tagExt.getState env).flatten ++ (tagExt.getEntries env).toArray

/-- The label a declaration is tagged with, if any. -/
def labelOf? (env : Environment) (decl : Name) : Option String :=
  (allTags env).find? (·.declName == decl) |>.map (·.label)

/-- Whether a constant is a theorem or a definition whose type ends in `Prop`. Only the kind and
the type are read, which are known before the proof of a theorem is checked. -/
def isStatement (c : AsyncConstantInfo) : MetaM Bool := do
  match c.kind with
  | .thm => return true
  | .defn => forallTelescopeReducing c.sig.get.type fun _ body => return body.isProp
  | _ => return false

/-- `@[topbounds "label"]` tags a theorem, or a definition of a proposition, with the label of
its entry in the Catalogue of Topological Bounds. -/
syntax (name := topbounds) "topbounds " str : attr

initialize registerBuiltinAttribute {
  name := `topbounds
  descr := "Tag a declaration with the label of its entry in the Catalogue of Topological Bounds."
  add := fun decl stx kind => do
    unless kind == AttributeKind.global do
      throwError "the attribute `topbounds` must be global"
    let label ← match stx with
      | `(attr| topbounds $s:str) => pure s.getString
      | _ => Elab.throwUnsupportedSyntax
    unless isLabel label do
      throwError "`{label}` is not a catalogue label: dot-separated words of lower-case \
        letters, digits and inner hyphens, such as `sphere.z2.ind`"
    if isPrivateName decl then
      throwError "the attribute `topbounds` applies to public declarations; `{decl}` is private"
    if let some old := labelOf? (← getEnv) decl then
      throwError "`{decl}` is already tagged with the catalogue label `{old}`"
    -- In the exported view of a module, theorems appear as axioms; read the private view.
    let some c := ((← getEnv).setExporting false).findAsync? decl
      | throwError "unknown declaration `{decl}`"
    let ok ← (isStatement c).run'
    unless ok do
      throwError "the attribute `topbounds` applies to theorems and to definitions of \
        propositions; `{decl}` is neither"
    modifyEnv (tagExt.addEntry · { declName := decl, label })
}

end TopBounds

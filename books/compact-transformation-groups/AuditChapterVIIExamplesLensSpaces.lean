module

import CompactTransformationGroups.ChapterVII.ExamplesLensSpaces

/-!
# Axiom audit: Chapter VII, lens spaces as examples for Exercise VII.8

Run with `lake env lean -DwarningAsError=true AuditChapterVIIExamplesLensSpaces.lean`.
-/

#check CompactTransformationGroups.example_VII_8_lens
/-- info: 'CompactTransformationGroups.example_VII_8_lens' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_VII_8_lens

#check CompactTransformationGroups.example_VII_8_orbits
/-- info: 'CompactTransformationGroups.example_VII_8_orbits' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_VII_8_orbits

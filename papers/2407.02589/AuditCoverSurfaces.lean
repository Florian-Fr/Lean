import Youden.CoverSurfaces

/-! # Axiom audit: regions, orthants, surfaces with prescribed points, functions with three values

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true AuditCoverSurfaces.lean`.

Source: T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities
with applications in pattern recognition*, IEEE Trans. Electronic Computers EC-14 (1965),
326–334. -/

#check Youden.Cover.natCard_regions
#check Youden.Cover.subspaceGeneralPosition_iff
#check Youden.Cover.card_orthants
#check Youden.Cover.card_surfaceSeparations_of_mem
#check Youden.Cover.card_signFunctions
#check Youden.Cover.card_signFunctions_add_one
#check Youden.Cover.card_signFunctions_of_le
#check Youden.Cover.sum_card_extreme_div
#check Youden.Cover.card_strictSeparations_eq_separableCount

/-- info: 'Youden.Cover.natCard_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.natCard_regions

/-- info: 'Youden.Cover.subspaceGeneralPosition_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.subspaceGeneralPosition_iff

/-- info: 'Youden.Cover.card_orthants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_orthants

/-- info: 'Youden.Cover.card_surfaceSeparations_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_surfaceSeparations_of_mem

/-- info: 'Youden.Cover.card_signFunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_signFunctions

/-- info: 'Youden.Cover.card_signFunctions_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_signFunctions_add_one

/-- info: 'Youden.Cover.card_signFunctions_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_signFunctions_of_le

/-- info: 'Youden.Cover.sum_card_extreme_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.sum_card_extreme_div

/-- info: 'Youden.Cover.card_strictSeparations_eq_separableCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_strictSeparations_eq_separableCount

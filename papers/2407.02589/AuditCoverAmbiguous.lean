import Youden.CoverAmbiguous

/-! # Axiom audit: ambiguous and extreme vectors of separable dichotomies

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true AuditCoverAmbiguous.lean`.

Source: T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
applications in pattern recognition* (1965). -/

#check Youden.Cover.card_linearSeparations
#check Youden.Cover.card_surfaceSeparations
#check Youden.Cover.card_ambiguous
#check Youden.Cover.card_extreme
#check Youden.Cover.sum_card_extreme

/-- info: 'Youden.Cover.card_linearSeparations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_linearSeparations

/-- info: 'Youden.Cover.card_surfaceSeparations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_surfaceSeparations

/-- info: 'Youden.Cover.card_ambiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_ambiguous

/-- info: 'Youden.Cover.card_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.card_extreme

/-- info: 'Youden.Cover.sum_card_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Youden.Cover.sum_card_extreme

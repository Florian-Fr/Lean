module

import TopComb.PLTop.ProjCollar

/-! # Axiom audit of the library: PL collars from projective maps

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ProjCollar.lean`.
The file imports only the module of the results it checks, not the root `TopComb`.

The collar of `∂N` in which the radial cones of Weber's Step B are products (piece W1/W4 of
Step B of the PL Haefliger–Weber theorem, arXiv:2511.07636, row 77). -/

#check @TopComb.ProjCollar.projR_sum
/-- info: 'TopComb.ProjCollar.projR_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjCollar.projR_sum

#check @TopComb.ProjCollar.image_convexHull
/-- info: 'TopComb.ProjCollar.image_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjCollar.image_convexHull

#check @TopComb.ProjCollar.exists_projCollar
/-- info: 'TopComb.ProjCollar.exists_projCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjCollar.exists_projCollar

#check @TopComb.ProjCollar.exists_gaugeCollar
/-- info: 'TopComb.ProjCollar.exists_gaugeCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjCollar.exists_gaugeCollar

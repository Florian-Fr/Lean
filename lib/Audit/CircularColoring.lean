module

import TopComb.Index.BoxCone
import TopComb.Index.CircularColoring
import TopComb.Index.SimonyiTardos

/-! # Axiom audit of the library: circular colorings and the box complex of a cone

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CircularColoring.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:2106.14677 (Definitions 5.1 and 5.2, Theorems 7 and 8 and
Lemma 5.4). -/

#check TopComb.coneGraph
/-- info: 'TopComb.coneGraph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneGraph

#check TopComb.BoxComplex.coindexGE_cone
/-- info: 'TopComb.BoxComplex.coindexGE_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_cone

#check TopComb.CircularColoring.le_norm_coe_int_mul
/-- info: 'TopComb.CircularColoring.le_norm_coe_int_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircularColoring.le_norm_coe_int_mul

#check TopComb.CircularColoring.colorable_of_interval
/-- info: 'TopComb.CircularColoring.colorable_of_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircularColoring.colorable_of_interval

#check TopComb.isCircularColoring_of_coloring
/-- info: 'TopComb.isCircularColoring_of_coloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCircularColoring_of_coloring

#check TopComb.circularChromaticNumber_le_of_colorable
/-- info: 'TopComb.circularChromaticNumber_le_of_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_le_of_colorable

#check TopComb.two_le_of_isCircularColoring
/-- info: 'TopComb.two_le_of_isCircularColoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_le_of_isCircularColoring

#check TopComb.colorable_of_isCircularColoring_cone
/-- info: 'TopComb.colorable_of_isCircularColoring_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_of_isCircularColoring_cone

#check TopComb.colorable_cone
/-- info: 'TopComb.colorable_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_cone

#check TopComb.circularChromaticNumber_cone_eq
/-- info: 'TopComb.circularChromaticNumber_cone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_cone_eq

#check TopComb.le_circularChromaticNumber_cone
/-- info: 'TopComb.le_circularChromaticNumber_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_circularChromaticNumber_cone

#check TopComb.exists_convexHull_meet_of_odd
/-- info: 'TopComb.exists_convexHull_meet_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_convexHull_meet_of_odd

#check TopComb.BoxComplex.exists_complete_convexHull_meet
/-- info: 'TopComb.BoxComplex.exists_complete_convexHull_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.exists_complete_convexHull_meet

#check TopComb.SimonyiTardos.two_mul_card_mul_le_pi
/-- info: 'TopComb.SimonyiTardos.two_mul_card_mul_le_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimonyiTardos.two_mul_card_mul_le_pi

#check TopComb.two_mul_le_of_isCircularColoring
/-- info: 'TopComb.two_mul_le_of_isCircularColoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_le_of_isCircularColoring

#check TopComb.le_circularChromaticNumber_of_coindexGE
/-- info: 'TopComb.le_circularChromaticNumber_of_coindexGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_circularChromaticNumber_of_coindexGE

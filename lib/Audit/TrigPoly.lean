module

import TopComb.Circle.TrigPoly

/-! # Axiom audit of the library: homogeneous trigonometric polynomials and Gilbert–Smyth

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/TrigPoly.lean`.
The file imports only the module of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1410.4336 (Definitions 5.3, 5.5, Theorem 5.6, Corollary 5.7 and
Theorem 5.12).
-/

#check TopComb.Circle.trigMomentCurve

#check TopComb.Circle.homTrigPoly

#check TopComb.Circle.homTrigSpace

#check TopComb.Circle.mem_homTrigSpace_iff
/-- info: 'TopComb.Circle.mem_homTrigSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.mem_homTrigSpace_iff

#check TopComb.Circle.homTrigSpace_translate
/-- info: 'TopComb.Circle.homTrigSpace_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.homTrigSpace_translate

#check TopComb.Circle.sum_nodes_eq_zero
/-- info: 'TopComb.Circle.sum_nodes_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.sum_nodes_eq_zero

#check TopComb.Circle.not_forall_pos_homTrigPoly
/-- info: 'TopComb.Circle.not_forall_pos_homTrigPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.not_forall_pos_homTrigPoly

#check TopComb.Circle.exists_homTrigPoly_pos
/-- info: 'TopComb.Circle.exists_homTrigPoly_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.exists_homTrigPoly_pos

#check TopComb.Circle.exists_homTrigPoly_pos_Icc
/-- info: 'TopComb.Circle.exists_homTrigPoly_pos_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.exists_homTrigPoly_pos_Icc

#check TopComb.Circle.sub_le_of_ne_zero_on_Ioo
/-- info: 'TopComb.Circle.sub_le_of_ne_zero_on_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.sub_le_of_ne_zero_on_Ioo

#check TopComb.Circle.trigMomentCurve_add_nat
/-- info: 'TopComb.Circle.trigMomentCurve_add_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.trigMomentCurve_add_nat

import TopComb.RealAlg.Bezout
import TopComb.RealAlg.Nondegenerate
import TopComb.RealAlg.PolyDeriv
import TopComb.RealAlg.Corner
import TopComb.RealAlg.Components
import TopComb.RealAlg.Generic
import TopComb.RealAlg.Warren

/-! # Axiom audit of the library: sign patterns of real polynomials

Prints the main results of the library part written for Theorem 33 of arXiv:2604.01510
(F. Frick, K. Hosseini, A. Vasileuski, *A ℤ₂–Topological Framework for Sign-rank Lower Bounds*):
the Bézout bound for triangular systems over `ℝ`, the count of nondegenerate zeros of square
polynomial systems, the derivatives of polynomial maps, corner charts and Lagrange multipliers,
the count of components in generic position, the existence of generic data (Morse–Sard) and the
bound for strict sign patterns. Checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/RealAlg.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

#check TopComb.RealAlg.card_le_prod_of_lead

/-- info: 'TopComb.RealAlg.card_le_prod_of_lead' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.card_le_prod_of_lead

#check TopComb.RealAlg.range_evalOn

/-- info: 'TopComb.RealAlg.range_evalOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.range_evalOn

#check TopComb.RealAlg.eventually_exists_zero_add_smul

/-- info: 'TopComb.RealAlg.eventually_exists_zero_add_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.eventually_exists_zero_add_smul

#check TopComb.RealAlg.card_le_prod_of_nondegenerate

/-- info: 'TopComb.RealAlg.card_le_prod_of_nondegenerate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.card_le_prod_of_nondegenerate

#check TopComb.RealAlg.fderiv_eval_single

/-- info: 'TopComb.RealAlg.fderiv_eval_single' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.fderiv_eval_single

#check TopComb.RealAlg.degree_add_one_le_of_mem_support_pderiv

/-- info: 'TopComb.RealAlg.degree_add_one_le_of_mem_support_pderiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.degree_add_one_le_of_mem_support_pderiv

#check TopComb.RealAlg.exists_corner

/-- info: 'TopComb.RealAlg.exists_corner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.exists_corner

#check TopComb.RealAlg.exists_lagrange

/-- info: 'TopComb.RealAlg.exists_lagrange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.exists_lagrange

#check TopComb.RealAlg.mul_pos_of_mem_component

/-- info: 'TopComb.RealAlg.mul_pos_of_mem_component' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.mul_pos_of_mem_component

#check TopComb.RealAlg.card_le_of_generic

/-- info: 'TopComb.RealAlg.card_le_of_generic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.card_le_of_generic

#check TopComb.RealAlg.ae_comp_of_surjective

/-- info: 'TopComb.RealAlg.ae_comp_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.ae_comp_of_surjective

#check TopComb.RealAlg.ae_generic

/-- info: 'TopComb.RealAlg.ae_generic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.ae_generic

#check TopComb.RealAlg.exists_generic

/-- info: 'TopComb.RealAlg.exists_generic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.exists_generic

#check TopComb.RealAlg.card_le_of_strictSigns

/-- info: 'TopComb.RealAlg.card_le_of_strictSigns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.card_le_of_strictSigns

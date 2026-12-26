module

import TopComb.IndexClasses.AlmostFramed

/-! # Axiom audit of the library: index classes and almost framed manifolds with a nonzero index

Prints the main statements of `TopComb/IndexClasses/`, used for Corollary VI.9.5 of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/IndexClasses.lean`.

The main result is `TopComb.IndexClasses.exists_almostFramed_index_ne_zero`: for each `n > 0` there
is a closed connected smooth oriented manifold of dimension `4n` with a stable framing of the
complement of a finite subset and with a nonzero index. -/

#check TopComb.IndexClasses.IsAffineCopies.integ_eq_sum
/-- info: 'TopComb.IndexClasses.IsAffineCopies.integ_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsAffineCopies.integ_eq_sum

#check TopComb.IndexClasses.IsAffineCopies.exists_isGysin
/-- info: 'TopComb.IndexClasses.IsAffineCopies.exists_isGysin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsAffineCopies.exists_isGysin

#check TopComb.IndexClasses.exists_almostFramed_index_ne_zero
/-- info: 'TopComb.IndexClasses.exists_almostFramed_index_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_almostFramed_index_ne_zero

#check TopComb.IndexClasses.OrBundle
/-- info: 'TopComb.IndexClasses.OrBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle

#check TopComb.IndexClasses.OrBundle.pull
/-- info: 'TopComb.IndexClasses.OrBundle.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.pull

#check TopComb.IndexClasses.OrBundle.prod
/-- info: 'TopComb.IndexClasses.OrBundle.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.prod

#check TopComb.IndexClasses.OrBundle.thomMap
/-- info: 'TopComb.IndexClasses.OrBundle.thomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.thomMap

#check TopComb.IndexClasses.hasFraming_of_trivialization
/-- info: 'TopComb.IndexClasses.hasFraming_of_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.hasFraming_of_trivialization

#check TopComb.IndexClasses.OrBundle.eq_zero_of_lam
/-- info: 'TopComb.IndexClasses.OrBundle.eq_zero_of_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.eq_zero_of_lam

#check TopComb.IndexClasses.OrBundle.L
/-- info: 'TopComb.IndexClasses.OrBundle.L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.L

#check TopComb.IndexClasses.OrBundle.isIndexClass_L
/-- info: 'TopComb.IndexClasses.OrBundle.isIndexClass_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.isIndexClass_L

#check TopComb.IndexClasses.OrBundle.absPull_L
/-- info: 'TopComb.IndexClasses.OrBundle.absPull_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.absPull_L

#check TopComb.IndexClasses.OrBundle.L_zero
/-- info: 'TopComb.IndexClasses.OrBundle.L_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.L_zero

#check TopComb.IndexClasses.OrBundle.ofFrames
/-- info: 'TopComb.IndexClasses.OrBundle.ofFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.ofFrames

#check TopComb.IndexClasses.OrBundle.ofComplex
/-- info: 'TopComb.IndexClasses.OrBundle.ofComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.ofComplex

#check TopComb.IndexClasses.ccls
/-- info: 'TopComb.IndexClasses.ccls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.ccls

#check TopComb.IndexClasses.ccls_eq_of_iso
/-- info: 'TopComb.IndexClasses.ccls_eq_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.ccls_eq_of_iso

#check TopComb.IndexClasses.ccls_comp
/-- info: 'TopComb.IndexClasses.ccls_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.ccls_comp

#check TopComb.IndexClasses.ccls_add
/-- info: 'TopComb.IndexClasses.ccls_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.ccls_add

#check TopComb.IndexClasses.relCup_assoc
/-- info: 'TopComb.IndexClasses.relCup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.relCup_assoc

#check TopComb.IndexClasses.cross
/-- info: 'TopComb.IndexClasses.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cross

#check TopComb.IndexClasses.pairPull_cross
/-- info: 'TopComb.IndexClasses.pairPull_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.pairPull_cross

#check TopComb.IndexClasses.cross_assoc
/-- info: 'TopComb.IndexClasses.cross_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cross_assoc

#check TopComb.IndexClasses.cross_cupPull
/-- info: 'TopComb.IndexClasses.cross_cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cross_cupPull

#check TopComb.IndexClasses.exists_mul
/-- info: 'TopComb.IndexClasses.exists_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_mul

#check TopComb.IndexClasses.exists_inv
/-- info: 'TopComb.IndexClasses.exists_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_inv

#check TopComb.IndexClasses.IsCycle
/-- info: 'TopComb.IndexClasses.IsCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsCycle

#check TopComb.IndexClasses.OrBundle.lam
/-- info: 'TopComb.IndexClasses.OrBundle.lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.lam

#check TopComb.IndexClasses.OrBundle.idx
/-- info: 'TopComb.IndexClasses.OrBundle.idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.idx

#check TopComb.IndexClasses.OrBundle.IsCopies.idx_eq_sum
/-- info: 'TopComb.IndexClasses.OrBundle.IsCopies.idx_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.IsCopies.idx_eq_sum

#check TopComb.IndexClasses.OrBundle.IsCopies.lam_eq_sum
/-- info: 'TopComb.IndexClasses.OrBundle.IsCopies.lam_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.IsCopies.lam_eq_sum

#check TopComb.IndexClasses.OrBundle.euler
/-- info: 'TopComb.IndexClasses.OrBundle.euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.euler

#check TopComb.IndexClasses.OrBundle.euler_pull
/-- info: 'TopComb.IndexClasses.OrBundle.euler_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.euler_pull

#check TopComb.IndexClasses.OrBundle.euler_sum
/-- info: 'TopComb.IndexClasses.OrBundle.euler_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.euler_sum

#check TopComb.IndexClasses.OrBundle.lam_euler
/-- info: 'TopComb.IndexClasses.OrBundle.lam_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.lam_euler

#check TopComb.IndexClasses.exists_finite_fibre
/-- info: 'TopComb.IndexClasses.exists_finite_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_finite_fibre

#check TopComb.IndexClasses.exists_evalInt_hurewicz_eq
/-- info: 'TopComb.IndexClasses.exists_evalInt_hurewicz_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_evalInt_hurewicz_eq

#check TopComb.IndexClasses.exists_evalInt_eq
/-- info: 'TopComb.IndexClasses.exists_evalInt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_evalInt_eq

#check TopComb.IndexClasses.eq_zero_of_evalInt
/-- info: 'TopComb.IndexClasses.eq_zero_of_evalInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.eq_zero_of_evalInt

#check TopComb.IndexClasses.isOfFinAddOrder_of_hurewicz
/-- info: 'TopComb.IndexClasses.isOfFinAddOrder_of_hurewicz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.isOfFinAddOrder_of_hurewicz

#check TopComb.IndexClasses.exists_hurewicz_eq_zsmul
/-- info: 'TopComb.IndexClasses.exists_hurewicz_eq_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_hurewicz_eq_zsmul

#check TopComb.IndexClasses.integ
/-- info: 'TopComb.IndexClasses.integ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.integ

#check TopComb.IndexClasses.HasIntegral
/-- info: 'TopComb.IndexClasses.HasIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.HasIntegral

#check TopComb.IndexClasses.integ_widen
/-- info: 'TopComb.IndexClasses.integ_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.integ_widen

#check TopComb.IndexClasses.integ_affine
/-- info: 'TopComb.IndexClasses.integ_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.integ_affine

#check TopComb.IndexClasses.integ_cross
/-- info: 'TopComb.IndexClasses.integ_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.integ_cross

#check TopComb.IndexClasses.integ_eq_sum
/-- info: 'TopComb.IndexClasses.integ_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.integ_eq_sum

#check TopComb.IndexClasses.exists_koszulBundle
/-- info: 'TopComb.IndexClasses.exists_koszulBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_koszulBundle

#check TopComb.IndexClasses.koszul_involution
/-- info: 'TopComb.IndexClasses.koszul_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.koszul_involution

#check TopComb.IndexClasses.OrBundle.IsIndexClass
/-- info: 'TopComb.IndexClasses.OrBundle.IsIndexClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.IsIndexClass

#check TopComb.IndexClasses.OrBundle.evalInt_cls
/-- info: 'TopComb.IndexClasses.OrBundle.evalInt_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.evalInt_cls

#check TopComb.IndexClasses.OrBundle.idx_eq_of_hurewicz_eq
/-- info: 'TopComb.IndexClasses.OrBundle.idx_eq_of_hurewicz_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.idx_eq_of_hurewicz_eq

#check TopComb.IndexClasses.OrBundle.exists_isIndexClass
/-- info: 'TopComb.IndexClasses.OrBundle.exists_isIndexClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.exists_isIndexClass

#check TopComb.IndexClasses.exists_localDegree
/-- info: 'TopComb.IndexClasses.exists_localDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_localDegree

#check TopComb.IndexClasses.OrBundle.idx_eq_lam_one
/-- info: 'TopComb.IndexClasses.OrBundle.idx_eq_lam_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.idx_eq_lam_one

#check TopComb.IndexClasses.FibreIso
/-- info: 'TopComb.IndexClasses.FibreIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.FibreIso

#check TopComb.IndexClasses.OrBundle.back
/-- info: 'TopComb.IndexClasses.OrBundle.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.back

#check TopComb.IndexClasses.OrBundle.IsIndexClass.back
/-- info: 'TopComb.IndexClasses.OrBundle.IsIndexClass.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.IsIndexClass.back

#check TopComb.IndexClasses.OrBundle.IsIndexClass.withClass
/-- info: 'TopComb.IndexClasses.OrBundle.IsIndexClass.withClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.IsIndexClass.withClass

#check TopComb.IndexClasses.OrBundle.L_prod
/-- info: 'TopComb.IndexClasses.OrBundle.L_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.L_prod

#check TopComb.IndexClasses.OrBundle.L_sum
/-- info: 'TopComb.IndexClasses.OrBundle.L_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.L_sum

#check TopComb.IndexClasses.hasFraming_of_family
/-- info: 'TopComb.IndexClasses.hasFraming_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.hasFraming_of_family

#check TopComb.IndexClasses.exists_near
/-- info: 'TopComb.IndexClasses.exists_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_near

#check TopComb.IndexClasses.IsSmash
/-- info: 'TopComb.IndexClasses.IsSmash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsSmash

#check TopComb.IndexClasses.OrBundle.idx_eq_mul
/-- info: 'TopComb.IndexClasses.OrBundle.idx_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.idx_eq_mul

#check TopComb.IndexClasses.OrBundle.lam_crossCup
/-- info: 'TopComb.IndexClasses.OrBundle.lam_crossCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.lam_crossCup

#check TopComb.IndexClasses.quadIndex_eq_of_weights
/-- info: 'TopComb.IndexClasses.quadIndex_eq_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.quadIndex_eq_of_weights

#check TopComb.IndexClasses.quadIndex_basis_of_orthogonal
/-- info: 'TopComb.IndexClasses.quadIndex_basis_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.quadIndex_basis_of_orthogonal

#check TopComb.IndexClasses.quadIndex_basis_of_isAlt
/-- info: 'TopComb.IndexClasses.quadIndex_basis_of_isAlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.quadIndex_basis_of_isAlt

#check TopComb.IndexClasses.bijective_sum_crossCup
/-- info: 'TopComb.IndexClasses.bijective_sum_crossCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.bijective_sum_crossCup

#check TopComb.IndexClasses.cupIndex_prod
/-- info: 'TopComb.IndexClasses.cupIndex_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cupIndex_prod

#check TopComb.IndexClasses.cupIndex_prod_of_odd
/-- info: 'TopComb.IndexClasses.cupIndex_prod_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cupIndex_prod_of_odd

#check TopComb.IndexClasses.normalIso
/-- info: 'TopComb.IndexClasses.normalIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.normalIso

#check TopComb.IndexClasses.cls_normalR
/-- info: 'TopComb.IndexClasses.cls_normalR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.cls_normalR

#check TopComb.IndexClasses.hasSeries_famNormal
/-- info: 'TopComb.IndexClasses.hasSeries_famNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.hasSeries_famNormal

#check TopComb.IndexClasses.tautClass
/-- info: 'TopComb.IndexClasses.tautClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.tautClass

#check TopComb.IndexClasses.exists_isCarrier_lines
/-- info: 'TopComb.IndexClasses.exists_isCarrier_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_isCarrier_lines

#check TopComb.IndexClasses.exists_series
/-- info: 'TopComb.IndexClasses.exists_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_series

#check TopComb.IndexClasses.coeff_inv_pow_eq
/-- info: 'TopComb.IndexClasses.coeff_inv_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.coeff_inv_pow_eq

#check TopComb.IndexClasses.exists_isSmoothRetraction_lines
/-- info: 'TopComb.IndexClasses.exists_isSmoothRetraction_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_isSmoothRetraction_lines

#check TopComb.IndexClasses.exists_cycle_of_section
/-- info: 'TopComb.IndexClasses.exists_cycle_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_cycle_of_section

#check TopComb.IndexClasses.OrBundle.IsCarrier
/-- info: 'TopComb.IndexClasses.OrBundle.IsCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.IsCarrier

#check TopComb.IndexClasses.OrBundle.IsCarrier.cupIndex_lam
/-- info: 'TopComb.IndexClasses.OrBundle.IsCarrier.cupIndex_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.IsCarrier.cupIndex_lam

#check TopComb.IndexClasses.HasSeries
/-- info: 'TopComb.IndexClasses.HasSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.HasSeries

#check TopComb.IndexClasses.hasSeries_ccls_sum
/-- info: 'TopComb.IndexClasses.hasSeries_ccls_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.hasSeries_ccls_sum

#check TopComb.IndexClasses.hasSeries_ccls_inv
/-- info: 'TopComb.IndexClasses.hasSeries_ccls_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.hasSeries_ccls_inv

#check TopComb.IndexClasses.coeff_ode
/-- info: 'TopComb.IndexClasses.coeff_ode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.coeff_ode

#check TopComb.IndexClasses.coeff_altProd_ne_zero
/-- info: 'TopComb.IndexClasses.coeff_altProd_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.coeff_altProd_ne_zero

#check TopComb.IndexClasses.exists_isManifold_zeroSet
/-- info: 'TopComb.IndexClasses.exists_isManifold_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_isManifold_zeroSet

#check TopComb.IndexClasses.OrBundle.L_eq_of_iso
/-- info: 'TopComb.IndexClasses.OrBundle.L_eq_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.L_eq_of_iso

#check TopComb.IndexClasses.OrBundle.cls
/-- info: 'TopComb.IndexClasses.OrBundle.cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.cls

#check TopComb.IndexClasses.absPull_tensorLine
/-- info: 'TopComb.IndexClasses.absPull_tensorLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.absPull_tensorLine

#check TopComb.IndexClasses.OrBundle.thick
/-- info: 'TopComb.IndexClasses.OrBundle.thick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.thick

#check TopComb.IndexClasses.exists_isCubeCycle
/-- info: 'TopComb.IndexClasses.exists_isCubeCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_isCubeCycle

#check TopComb.IndexClasses.exists_smooth_section
/-- info: 'TopComb.IndexClasses.exists_smooth_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_smooth_section

#check TopComb.IndexClasses.IsSmoothRetraction.exists_isTransverseZeroSet
/-- info: 'TopComb.IndexClasses.IsSmoothRetraction.exists_isTransverseZeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsSmoothRetraction.exists_isTransverseZeroSet

#check TopComb.IndexClasses.IsUnitClass
/-- info: 'TopComb.IndexClasses.IsUnitClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsUnitClass

#check TopComb.IndexClasses.IsUnitClass.eq_or_eq_neg
/-- info: 'TopComb.IndexClasses.IsUnitClass.eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsUnitClass.eq_or_eq_neg

#check TopComb.IndexClasses.IsUnitClass.crossAt
/-- info: 'TopComb.IndexClasses.IsUnitClass.crossAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.IsUnitClass.crossAt

#check TopComb.IndexClasses.OrBundle.cls_pull
/-- info: 'TopComb.IndexClasses.OrBundle.cls_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.cls_pull

#check TopComb.IndexClasses.OrBundle.cls_eq_of_iso
/-- info: 'TopComb.IndexClasses.OrBundle.cls_eq_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.cls_eq_of_iso

#check TopComb.IndexClasses.OrBundle.cls_triv
/-- info: 'TopComb.IndexClasses.OrBundle.cls_triv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.cls_triv

#check TopComb.IndexClasses.OrBundle.cls_sum
/-- info: 'TopComb.IndexClasses.OrBundle.cls_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.cls_sum

#check TopComb.IndexClasses.exists_finite_hasFraming
/-- info: 'TopComb.IndexClasses.exists_finite_hasFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_finite_hasFraming

#check TopComb.IndexClasses.exists_component
/-- info: 'TopComb.IndexClasses.exists_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_component

#check TopComb.IndexClasses.exists_cycle
/-- info: 'TopComb.IndexClasses.exists_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_cycle

#check TopComb.IndexClasses.exists_trivialization
/-- info: 'TopComb.IndexClasses.exists_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_trivialization

#check TopComb.IndexClasses.exists_almostFramed_of_bundle
/-- info: 'TopComb.IndexClasses.exists_almostFramed_of_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.exists_almostFramed_of_bundle

#check TopComb.IndexClasses.OrBundle.isIndexClass_one
/-- info: 'TopComb.IndexClasses.OrBundle.isIndexClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexClasses.OrBundle.isIndexClass_one

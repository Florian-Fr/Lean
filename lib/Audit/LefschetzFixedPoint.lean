module

import TopComb.LefschetzFixedPoint.Overview

/-! # Axiom audit of the library: the Lefschetz fixed point theorem and fixed points in posets

Prints the Lefschetz fixed point theorem for compact Euclidean neighbourhood retracts and finite
complexes, the Hopf trace formula for simplicial maps, and the results on fixed points of maps of
posets and lattices, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/LefschetzFixedPoint.lean`. -/

#check TopComb.IsENR.lefschetzNumber_eq_zero
/-- info: 'TopComb.IsENR.lefschetzNumber_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.lefschetzNumber_eq_zero

#check TopComb.IsENR.exists_isFixedPt_of_lefschetzNumber_ne_zero
/-- info: 'TopComb.IsENR.exists_isFixedPt_of_lefschetzNumber_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_isFixedPt_of_lefschetzNumber_ne_zero

#check TopComb.IsENR.exists_isFixedPt_of_homotopic_const
/-- info: 'TopComb.IsENR.exists_isFixedPt_of_homotopic_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_isFixedPt_of_homotopic_const

#check TopComb.IsENR.exists_isFixedPt_of_homotopic_id
/-- info: 'TopComb.IsENR.exists_isFixedPt_of_homotopic_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_isFixedPt_of_homotopic_id

#check TopComb.IsENR.exists_isFixedPt_of_isSingularAcyclic
/-- info: 'TopComb.IsENR.exists_isFixedPt_of_isSingularAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_isFixedPt_of_isSingularAcyclic

#check TopComb.IsENR.exists_isFixedPt_of_contractibleSpace
/-- info: 'TopComb.IsENR.exists_isFixedPt_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_isFixedPt_of_contractibleSpace

#check TopComb.exists_isFixedPt_realization_of_lefschetzNumber_ne_zero
/-- info: 'TopComb.exists_isFixedPt_realization_of_lefschetzNumber_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFixedPt_realization_of_lefschetzNumber_ne_zero

#check TopComb.compactSpace_and_isENR_of_finite_cwComplex
/-- info: 'TopComb.compactSpace_and_isENR_of_finite_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_and_isENR_of_finite_cwComplex

#check TopComb.exists_isFixedPt_of_lefschetzNumber_ne_zero_of_cwComplex
/-- info: 'TopComb.exists_isFixedPt_of_lefschetzNumber_ne_zero_of_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFixedPt_of_lefschetzNumber_ne_zero_of_cwComplex

#check TopComb.faceSign
/-- info: 'TopComb.faceSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceSign

#check TopComb.SetChain.chainMap_single_apply_self
/-- info: 'TopComb.SetChain.chainMap_single_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.chainMap_single_apply_self

#check TopComb.SetChain.bd_chainMap_of_map
/-- info: 'TopComb.SetChain.bd_chainMap_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_chainMap_of_map

#check TopComb.SetChain.RedHom.simplicialMap
/-- info: 'TopComb.SetChain.RedHom.simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom.simplicialMap

#check TopComb.SetChain.RedHom.simplicialMap_eq_map
/-- info: 'TopComb.SetChain.RedHom.simplicialMap_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom.simplicialMap_eq_map

#check TopComb.sum_trace_simplicialMap_eq_neg_sum
/-- info: 'TopComb.sum_trace_simplicialMap_eq_neg_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_trace_simplicialMap_eq_neg_sum

#check TopComb.sum_trace_simplicialMap
/-- info: 'TopComb.sum_trace_simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_trace_simplicialMap

#check TopComb.finsum_faceSign_eq_eulerChar_fullSub
/-- info: 'TopComb.finsum_faceSign_eq_eulerChar_fullSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_faceSign_eq_eulerChar_fullSub

#check TopComb.sum_trace_simplicialMap_eq_reducedEulerChar
/-- info: 'TopComb.sum_trace_simplicialMap_eq_reducedEulerChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_trace_simplicialMap_eq_reducedEulerChar

#check TopComb.simplicialMappingCylinder
/-- info: 'TopComb.simplicialMappingCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialMappingCylinder

#check TopComb.homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous
/-- info: 'TopComb.homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous

#check TopComb.homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom
/-- info: 'TopComb.homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom

#check TopComb.lefschetzNumber_realizationMap_eq_finsum
/-- info: 'TopComb.lefschetzNumber_realizationMap_eq_finsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_realizationMap_eq_finsum

#check TopComb.lefschetzNumber_realizationMap_eq_one_add_sum_trace
/-- info: 'TopComb.lefschetzNumber_realizationMap_eq_one_add_sum_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_realizationMap_eq_one_add_sum_trace

#check TopComb.lefschetzNumber_realizationMap_eq_eulerChar
/-- info: 'TopComb.lefschetzNumber_realizationMap_eq_eulerChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_realizationMap_eq_eulerChar

#check TopComb.exists_face_image_eq_of_lefschetzNumber_ne_zero
/-- info: 'TopComb.exists_face_image_eq_of_lefschetzNumber_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_face_image_eq_of_lefschetzNumber_ne_zero

#check TopComb.finsum_faceSign_eq_one_of_isAcyclicBelow
/-- info: 'TopComb.finsum_faceSign_eq_one_of_isAcyclicBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_faceSign_eq_one_of_isAcyclicBelow

#check TopComb.mu_withBot_withTop_eq_reducedEulerChar
/-- info: 'TopComb.mu_withBot_withTop_eq_reducedEulerChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_withBot_withTop_eq_reducedEulerChar

#check TopComb.sum_trace_simplicialMap_eq_mu
/-- info: 'TopComb.sum_trace_simplicialMap_eq_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_trace_simplicialMap_eq_mu

#check TopComb.reducedEulerChar_fixedPoints_of_monotone
/-- info: 'TopComb.reducedEulerChar_fixedPoints_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_fixedPoints_of_monotone

#check TopComb.mu_fixedPoints_of_monotone
/-- info: 'TopComb.mu_fixedPoints_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_fixedPoints_of_monotone

#check TopComb.exists_apply_eq_of_monotone
/-- info: 'TopComb.exists_apply_eq_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_apply_eq_of_monotone

#check TopComb.finsum_faceSign_eq_eulerChar_lowerTwoCycles
/-- info: 'TopComb.finsum_faceSign_eq_eulerChar_lowerTwoCycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_faceSign_eq_eulerChar_lowerTwoCycles

#check TopComb.reducedEulerChar_lowerTwoCycles_of_antitone
/-- info: 'TopComb.reducedEulerChar_lowerTwoCycles_of_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_lowerTwoCycles_of_antitone

#check TopComb.mu_lowerTwoCycles_of_antitone
/-- info: 'TopComb.mu_lowerTwoCycles_of_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_lowerTwoCycles_of_antitone

#check TopComb.existsUnique_apply_eq_of_antitone
/-- info: 'TopComb.existsUnique_apply_eq_of_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_apply_eq_of_antitone

#check TopComb.exists_apply_eq_of_monotone_diff_isCompl
/-- info: 'TopComb.exists_apply_eq_of_monotone_diff_isCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_apply_eq_of_monotone_diff_isCompl

#check TopComb.exists_apply_eq_of_not_complementedLattice
/-- info: 'TopComb.exists_apply_eq_of_not_complementedLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_apply_eq_of_not_complementedLattice

#check TopComb.exists_apply_eq_of_monotone_booleanAlgebra_diff_singleton
/-- info: 'TopComb.exists_apply_eq_of_monotone_booleanAlgebra_diff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_apply_eq_of_monotone_booleanAlgebra_diff_singleton

#check TopComb.booleanProperPartEquiv
/-- info: 'TopComb.booleanProperPartEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.booleanProperPartEquiv

#check TopComb.card_fixedPointFree_orderIso_booleanProperPart
/-- info: 'TopComb.card_fixedPointFree_orderIso_booleanProperPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedPointFree_orderIso_booleanProperPart

#check TopComb.exists_isLUB_of_forall_exists_apply_eq
/-- info: 'TopComb.exists_isLUB_of_forall_exists_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLUB_of_forall_exists_apply_eq

#check TopComb.forall_exists_apply_eq_iff_forall_exists_isLUB
/-- info: 'TopComb.forall_exists_apply_eq_iff_forall_exists_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_exists_apply_eq_iff_forall_exists_isLUB

#check TopComb.lefschetzNumber_triangleBoundaryMap_swap
/-- info: 'TopComb.lefschetzNumber_triangleBoundaryMap_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_triangleBoundaryMap_swap

#check TopComb.lefschetzNumber_triangleBoundaryMap_finRotate
/-- info: 'TopComb.lefschetzNumber_triangleBoundaryMap_finRotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_triangleBoundaryMap_finRotate

#check TopComb.card_fixedPointFree_orderIso_booleanProperPart_fin_three
/-- info: 'TopComb.card_fixedPointFree_orderIso_booleanProperPart_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedPointFree_orderIso_booleanProperPart_fin_three

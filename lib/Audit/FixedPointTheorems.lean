import TopComb.FixedPointTheorems.Overview

/-! # Axiom audit of the library: fixed point and antipodality theorems

Prints the statements on the Lefschetz number on reduced homology, fixed points in finite posets,
Sperner's lemma for spheres and maps of finite order, and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. -/

#check @TopComb.trace_eq_trace_add_one
/--
info: 'TopComb.trace_eq_trace_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_eq_trace_add_one

#check @TopComb.reducedLefschetzNumber_eq_of_homotopic
/--
info: 'TopComb.reducedLefschetzNumber_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedLefschetzNumber_eq_of_homotopic

#check @TopComb.reducedLefschetzNumber_of_forall_isZero
/--
info: 'TopComb.reducedLefschetzNumber_of_forall_isZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedLefschetzNumber_of_forall_isZero

#check @TopComb.reducedLefschetzNumber_of_homotopic_const
/--
info: 'TopComb.reducedLefschetzNumber_of_homotopic_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedLefschetzNumber_of_homotopic_const

#check @TopComb.trace_reducedHomologyMap_succ
/--
info: 'TopComb.trace_reducedHomologyMap_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_reducedHomologyMap_succ

#check @TopComb.trace_singularHomologyMap_zero
/--
info: 'TopComb.trace_singularHomologyMap_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_singularHomologyMap_zero

#check @TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one
/--
info: 'TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one

#check @TauCeti.IsTriangulable.isENR
/--
info: 'TauCeti.IsTriangulable.isENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.IsTriangulable.isENR

#check @TauCeti.IsTriangulable.exists_isFixedPt_of_homotopic_const
/--
info: 'TauCeti.IsTriangulable.exists_isFixedPt_of_homotopic_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.IsTriangulable.exists_isFixedPt_of_homotopic_const

#check @TauCeti.IsTriangulable.exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one
/--
info: 'TauCeti.IsTriangulable.exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.IsTriangulable.exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one

#check @TauCeti.IsTriangulable.exists_isFixedPt_of_forall_isZero
/--
info: 'TauCeti.IsTriangulable.exists_isFixedPt_of_forall_isZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.IsTriangulable.exists_isFixedPt_of_forall_isZero

#check @TopComb.faceSign_eq_ite
/--
info: 'TopComb.faceSign_eq_ite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceSign_eq_ite

#check @TopComb.finsum_faceSign_eq_finsum_ncard
/--
info: 'TopComb.finsum_faceSign_eq_finsum_ncard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_faceSign_eq_finsum_ncard

#check @TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite
/--
info: 'TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one_of_finite

#check @TopComb.reducedLefschetzNumber_realizationMap_add_one
/--
info: 'TopComb.reducedLefschetzNumber_realizationMap_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedLefschetzNumber_realizationMap_add_one

#check @TopComb.reducedLefschetzNumber_realizationMap_eq_neg_one
/--
info: 'TopComb.reducedLefschetzNumber_realizationMap_eq_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedLefschetzNumber_realizationMap_eq_neg_one

#check @TopComb.reducedLefschetzNumber_realizationMap_eq_reducedEulerChar
/--
info: 'TopComb.reducedLefschetzNumber_realizationMap_eq_reducedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedLefschetzNumber_realizationMap_eq_reducedEulerChar

#check @TopComb.reducedLefschetzNumber_orderComplexMap
/--
info: 'TopComb.reducedLefschetzNumber_orderComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedLefschetzNumber_orderComplexMap

#check @TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere_succ
/--
info: 'TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere_succ

#check @TopComb.card_vertices_eq_two_of_homeomorph_sphere_zero
/--
info: 'TopComb.card_vertices_eq_two_of_homeomorph_sphere_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_vertices_eq_two_of_homeomorph_sphere_zero

#check @TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere
/--
info: 'TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_ncard_rainbowFacets_of_homeomorph_sphere

#check @TopComb.existsUnique_mem_of_isAntichain_of_reducedEulerChar_eq_zero
/--
info: 'TopComb.existsUnique_mem_of_isAntichain_of_reducedEulerChar_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_mem_of_isAntichain_of_reducedEulerChar_eq_zero

#check @TopComb.existsUnique_apply_eq_of_monotone_of_isAntichain
/--
info: 'TopComb.existsUnique_apply_eq_of_monotone_of_isAntichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_apply_eq_of_monotone_of_isAntichain

#check @TopComb.card_fixedPointFree_orderIso_congr
/--
info: 'TopComb.card_fixedPointFree_orderIso_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedPointFree_orderIso_congr

#check @TopComb.card_fixedPointFree_orderIso_booleanAlgebra
/--
info: 'TopComb.card_fixedPointFree_orderIso_booleanAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedPointFree_orderIso_booleanAlgebra

#check @TopComb.mulActionOfIterateEqId_smul
/--
info: 'TopComb.mulActionOfIterateEqId_smul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulActionOfIterateEqId_smul

#check @TopComb.continuousConstSMul_mulActionOfIterateEqId
/--
info: 'TopComb.continuousConstSMul_mulActionOfIterateEqId' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_mulActionOfIterateEqId

#check @TopComb.exists_forall_iterate_eq_of_isConnBelow
/--
info: 'TopComb.exists_forall_iterate_eq_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_iterate_eq_of_isConnBelow

#check @TopComb.not_exists_odd_map_of_forall_isZero_reducedSingularHomology
/--
info: 'TopComb.not_exists_odd_map_of_forall_isZero_reducedSingularHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_odd_map_of_forall_isZero_reducedSingularHomology

#check @TopComb.not_exists_odd_map_of_contractibleSpace
/--
info: 'TopComb.not_exists_odd_map_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_odd_map_of_contractibleSpace

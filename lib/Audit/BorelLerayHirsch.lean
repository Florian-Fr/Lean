module

import TopComb.Cohomology.LerayHirschCover
import TopComb.Cohomology.LerayHirschProduct
import TopComb.Cohomology.BorelLerayHirsch

/-!
# Axiom audit for the Leray–Hirsch theorem over an arbitrary base

`Cohomology/LerayHirschCover.lean`, `Cohomology/LerayHirschProduct.lean` and
`Cohomology/BorelLerayHirsch.lean` (tom Dieck, *Transformation Groups*, III.(1.14)). Every guarded
axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.pairLerayHirsch_naturality
/--
info: 'TopComb.pairLerayHirsch_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairLerayHirsch_naturality

#check TopComb.bijective_pairLerayHirsch_iff_of_isIso
/--
info: 'TopComb.bijective_pairLerayHirsch_iff_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_iff_of_isIso

#check TopComb.exact_lhMap
/--
info: 'TopComb.exact_lhMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_lhMap

#check TopComb.exact_lhMap_lhShift
/--
info: 'TopComb.exact_lhMap_lhShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_lhMap_lhShift

#check TopComb.exact_lhShift_lhMap
/--
info: 'TopComb.exact_lhShift_lhMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_lhShift_lhMap

#check TopComb.pairMayerVietorisδ_pullbackCup
/--
info: 'TopComb.pairMayerVietorisδ_pullbackCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairMayerVietorisδ_pullbackCup

#check TopComb.bijective_pairLerayHirsch_union
/--
info: 'TopComb.bijective_pairLerayHirsch_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_union

#check TopComb.bijective_pairLerayHirsch_of_union_eq_univ
/--
info: 'TopComb.bijective_pairLerayHirsch_of_union_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_union_eq_univ

#check TopComb.bijective_lerayHirschRestrict_union
/--
info: 'TopComb.bijective_lerayHirschRestrict_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_lerayHirschRestrict_union

#check TopComb.lerayHirschRestrict_naturality
/--
info: 'TopComb.lerayHirschRestrict_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lerayHirschRestrict_naturality

#check TopComb.bijective_lerayHirschRestrict_biUnion
/--
info: 'TopComb.bijective_lerayHirschRestrict_biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_lerayHirschRestrict_biUnion

#check TopComb.bijective_pairLerayHirsch_of_iUnion_field
/--
info: 'TopComb.bijective_pairLerayHirsch_of_iUnion_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_iUnion_field

#check TopComb.bijective_pairLerayHirsch_of_isOpenCover_field
/--
info: 'TopComb.bijective_pairLerayHirsch_of_isOpenCover_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_isOpenCover_field

#check TopComb.singularCohomologyπ_pairLerayHirsch
/--
info: 'TopComb.singularCohomologyπ_pairLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyπ_pairLerayHirsch

#check TopComb.bijective_absLerayHirsch_iff_of_isIso
/--
info: 'TopComb.bijective_absLerayHirsch_iff_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_absLerayHirsch_iff_of_isIso

#check TopComb.finite_singularHomology_of_finite_singularCohomology
/--
info: 'TopComb.finite_singularHomology_of_finite_singularCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_singularHomology_of_finite_singularCohomology

#check TopComb.bijective_absLerayHirsch_prod
/--
info: 'TopComb.bijective_absLerayHirsch_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_absLerayHirsch_prod

#check TopComb.bijective_lerayHirschRestrict_of_prod
/--
info: 'TopComb.bijective_lerayHirschRestrict_of_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_lerayHirschRestrict_of_prod

#check TopComb.bijective_absLerayHirsch_of_localProduct
/--
info: 'TopComb.bijective_absLerayHirsch_of_localProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_absLerayHirsch_of_localProduct

#check TopComb.injOn_classifyingSpaceProj_sheet
/--
info: 'TopComb.injOn_classifyingSpaceProj_sheet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_classifyingSpaceProj_sheet

#check TopComb.bijective_borelChartFun
/--
info: 'TopComb.bijective_borelChartFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelChartFun

#check TopComb.borelFiberInclAt_homotopic
/--
info: 'TopComb.borelFiberInclAt_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelFiberInclAt_homotopic

#check TopComb.bijective_borelLerayHirsch
/--
info: 'TopComb.bijective_borelLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelLerayHirsch

#check TopComb.bijective_tensorCoord
/--
info: 'TopComb.bijective_tensorCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_tensorCoord

#check TopComb.bijective_borelLerayHirschTensor
/--
info: 'TopComb.bijective_borelLerayHirschTensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelLerayHirschTensor

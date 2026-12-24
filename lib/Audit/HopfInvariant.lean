module

import TopComb.KTheory.HopfInvariant.SphereProductActions

/-! # Axiom audit of the library: maps of odd bidegree and actions on products of spheres

Prints the principal results on the mapping cone of the Hopf construction, on maps `Sⁿ × Sⁿ → Sⁿ`
with two odd degrees and on the actions of a group of order three on `Sⁿ × Sⁿ` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.9.1, p. 416, last assertion), and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HopfInvariant.lean`. -/

#check @TopComb.KTheory.reducedUnitEquiv
/-- info: 'TopComb.KTheory.reducedUnitEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.reducedUnitEquiv

#check @TopComb.KTheory.exists_pull_eq_of_isCollapse
/-- info: 'TopComb.KTheory.exists_pull_eq_of_isCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_pull_eq_of_isCollapse

#check @TopComb.KTheory.exists_smash_eq_mul
/-- info: 'TopComb.KTheory.exists_smash_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_smash_eq_mul

#check @TopComb.KTheory.pull_injective_of_evenSphere
/-- info: 'TopComb.KTheory.pull_injective_of_evenSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_injective_of_evenSphere

#check @TopComb.KTheory.pull_surjective_of_evenSphere
/-- info: 'TopComb.KTheory.pull_surjective_of_evenSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_surjective_of_evenSphere

#check @TopComb.KTheory.sphereBottK
/-- info: 'TopComb.KTheory.sphereBottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.sphereBottK

#check @TopComb.KTheory.rankAt_sphereBottK
/-- info: 'TopComb.KTheory.rankAt_sphereBottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rankAt_sphereBottK

#check @TopComb.KTheory.exists_eq_smul_sphereBottK
/-- info: 'TopComb.KTheory.exists_eq_smul_sphereBottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_smul_sphereBottK

#check @TopComb.KTheory.smul_sphereBottK_injective
/-- info: 'TopComb.KTheory.smul_sphereBottK_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.smul_sphereBottK_injective

#check @TopComb.KTheory.pull_sphereAdd_sphereBottK
/-- info: 'TopComb.KTheory.pull_sphereAdd_sphereBottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_sphereAdd_sphereBottK

#check @TopComb.KTheory.smul_mul_sphereBottK_injective
/-- info: 'TopComb.KTheory.smul_mul_sphereBottK_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.smul_mul_sphereBottK_injective

#check @TopComb.KTheory.pull_radialMap_sphereBottK
/-- info: 'TopComb.KTheory.pull_radialMap_sphereBottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_radialMap_sphereBottK

#check @TopComb.KTheory.HopfSpace.isCollapse_proj
/-- info: 'TopComb.KTheory.HopfSpace.isCollapse_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.isCollapse_proj

#check @TopComb.KTheory.HopfSpace.exists_mul_self_eq
/-- info: 'TopComb.KTheory.HopfSpace.exists_mul_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.exists_mul_self_eq

#check @TopComb.KTheory.HopfSpace.exists_sq_eq
/-- info: 'TopComb.KTheory.HopfSpace.exists_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.HopfSpace.exists_sq_eq

#check @TopComb.KTheory.BiradialMap.finrank_eq_of_odd
/-- info: 'TopComb.KTheory.BiradialMap.finrank_eq_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BiradialMap.finrank_eq_of_odd

#check @TopComb.KTheory.BiradialMap.ofSphereMap
/-- info: 'TopComb.KTheory.BiradialMap.ofSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BiradialMap.ofSphereMap

#check @TopComb.KTheory.finrank_eq_of_odd_sphereDegree
/-- info: 'TopComb.KTheory.finrank_eq_of_odd_sphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.finrank_eq_of_odd_sphereDegree

#check @TopComb.KTheory.groupMap_eq_sphereDegree_smul
/-- info: 'TopComb.KTheory.groupMap_eq_sphereDegree_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_eq_sphereDegree_smul

#check @TopComb.KTheory.algHom_ext_of_surjective_crossMap
/-- info: 'TopComb.KTheory.algHom_ext_of_surjective_crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.algHom_ext_of_surjective_crossMap

#check @TopComb.KTheory.exists_eq_add_of_surjective_crossMap
/-- info: 'TopComb.KTheory.exists_eq_add_of_surjective_crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_add_of_surjective_crossMap

#check @TopComb.KTheory.groupMap_sphereProduct
/-- info: 'TopComb.KTheory.groupMap_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_sphereProduct

#check @TopComb.KTheory.eq_one_or_odd_of_cube_eq
/-- info: 'TopComb.KTheory.eq_one_or_odd_of_cube_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_one_or_odd_of_cube_eq

#check @TopComb.KTheory.groupMap_smul_eq_of_ne
/-- info: 'TopComb.KTheory.groupMap_smul_eq_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.groupMap_smul_eq_of_ne

#check @TopComb.KTheory.smulCohomologyMap_eq_id_of_ne
/-- info: 'TopComb.KTheory.smulCohomologyMap_eq_id_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.smulCohomologyMap_eq_id_of_ne

#check @TopComb.KTheory.eq_of_two_lt_evenRank
/-- info: 'TopComb.KTheory.eq_of_two_lt_evenRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_of_two_lt_evenRank

#check @TopComb.KTheory.eq_of_fixedPoints_projectivePlane
/-- info: 'TopComb.KTheory.eq_of_fixedPoints_projectivePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_of_fixedPoints_projectivePlane

#check @TopComb.KTheory.eq_of_fixedPoints_point_add_sphere
/-- info: 'TopComb.KTheory.eq_of_fixedPoints_point_add_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_of_fixedPoints_point_add_sphere

module

import TopComb.ConfigurationRestriction.CocycleCriterion
import TopComb.ConfigurationRestriction.PlaneKernel

/-! # Axiom audit of the library: the epicycle map for finite `d`

The map `Pe(ℝ^d, 2^m)/𝒮_m → F(ℝ^d, 2^m)/𝔖_{2^m}` in mod-2 cohomology: products of Stiefel–Whitney
classes, the kernel of the restriction to pairs of configurations, the criteria for injectivity and
the case `d = 2`.
Run with `lake env lean -DwarningAsError=true Audit/ConfigurationRestriction.lean`. -/

namespace TopComb.ConfigurationRestriction

#check @TopComb.ConfigurationRestriction.linearIndependent_dicksonMonomial
/--
info: 'TopComb.ConfigurationRestriction.linearIndependent_dicksonMonomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.linearIndependent_dicksonMonomial

#check @TopComb.ConfigurationRestriction.linearIndependent_swMonomial
/--
info: 'TopComb.ConfigurationRestriction.linearIndependent_swMonomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.linearIndependent_swMonomial

#check @TopComb.ConfigurationRestriction.homotopic_of_line
/--
info: 'TopComb.ConfigurationRestriction.homotopic_of_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.homotopic_of_line

#check @TopComb.ConfigurationRestriction.sw_configurationBundle_top
/--
info: 'TopComb.ConfigurationRestriction.sw_configurationBundle_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.sw_configurationBundle_top

#check @TopComb.ConfigurationRestriction.pull_spherePairAt_sw
/--
info: 'TopComb.ConfigurationRestriction.pull_spherePairAt_sw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.pull_spherePairAt_sw

#check @TopComb.ConfigurationRestriction.orbitSphereEpicycles_orbitProj
/--
info: 'TopComb.ConfigurationRestriction.orbitSphereEpicycles_orbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.orbitSphereEpicycles_orbitProj

#check @TopComb.ConfigurationRestriction.orbitSphereEpicycles_homotopic
/--
info: 'TopComb.ConfigurationRestriction.orbitSphereEpicycles_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.orbitSphereEpicycles_homotopic

#check @TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_sw
/--
info: 'TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_sw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_sw

#check @TopComb.ConfigurationRestriction.pull_halfMap_eq_zero
/--
info: 'TopComb.ConfigurationRestriction.pull_halfMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.pull_halfMap_eq_zero

#check @TopComb.ConfigurationRestriction.pull_halfMap_sw
/--
info: 'TopComb.ConfigurationRestriction.pull_halfMap_sw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.pull_halfMap_sw

#check @TopComb.ConfigurationRestriction.linearIndependent_configurationMonomial
/--
info: 'TopComb.ConfigurationRestriction.linearIndependent_configurationMonomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.linearIndependent_configurationMonomial

#check @TopComb.ConfigurationRestriction.choose_le_finrank_ker
/--
info: 'TopComb.ConfigurationRestriction.choose_le_finrank_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.choose_le_finrank_ker

#check @pull_orbitSphereEpicycles_injective_of_finrank_le
/--
info: 'TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_injective_of_finrank_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pull_orbitSphereEpicycles_injective_of_finrank_le

#check @TopComb.ConfigurationRestriction.subtypeVal_homotopic
/--
info: 'TopComb.ConfigurationRestriction.subtypeVal_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.subtypeVal_homotopic

#check @TopComb.ConfigurationRestriction.pull_separatedSet_eq_zero
/--
info: 'TopComb.ConfigurationRestriction.pull_separatedSet_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.pull_separatedSet_eq_zero

#check @TopComb.ConfigurationRestriction.exists_cellClassMap_eq_of_res
/--
info: 'TopComb.ConfigurationRestriction.exists_cellClassMap_eq_of_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.exists_cellClassMap_eq_of_res

#check @TopComb.ConfigurationRestriction.ker_cellClassMap
/--
info: 'TopComb.ConfigurationRestriction.ker_cellClassMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.ker_cellClassMap

#check @TopComb.ConfigurationRestriction.exists_cocycle_of_pull_eq_zero
/--
info: 'TopComb.ConfigurationRestriction.exists_cocycle_of_pull_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.exists_cocycle_of_pull_eq_zero

#check @TopComb.ConfigurationRestriction.finrank_ker_add_le
/--
info: 'TopComb.ConfigurationRestriction.finrank_ker_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.finrank_ker_add_le

#check @TopComb.ConfigurationRestriction.finrank_ker_pullLinear_splitMap_le
/--
info: 'TopComb.ConfigurationRestriction.finrank_ker_pullLinear_splitMap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.finrank_ker_pullLinear_splitMap_le

#check @pull_orbitSphereEpicycles_injective_of_cocycles
/--
info: 'TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_injective_of_cocycles'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pull_orbitSphereEpicycles_injective_of_cocycles

#check @TopComb.ConfigurationRestriction.exists_le_sum_eq_half
/--
info: 'TopComb.ConfigurationRestriction.exists_le_sum_eq_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.exists_le_sum_eq_half

#check @TopComb.ConfigurationRestriction.exists_binarySum_of_pull_eq_zero
/--
info: 'TopComb.ConfigurationRestriction.exists_binarySum_of_pull_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.exists_binarySum_of_pull_eq_zero

#check @TopComb.ConfigurationRestriction.finrank_ker_halfMap
/--
info: 'TopComb.ConfigurationRestriction.finrank_ker_halfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationRestriction.finrank_ker_halfMap

#check @pull_orbitSphereEpicycles_plane_injective
/--
info: 'TopComb.ConfigurationRestriction.pull_orbitSphereEpicycles_plane_injective'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pull_orbitSphereEpicycles_plane_injective

end TopComb.ConfigurationRestriction

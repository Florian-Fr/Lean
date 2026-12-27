module

import TopComb.Rigidity.EdgeContraction
import TopComb.Rigidity.Overview

/-! Rigidity of frameworks and graphs, the theorems of Gluck, Kalai and Fogelsanger, and the lower
bound theorem of Barnette with the characterization of equality. -/

#check TopComb.Rigidity.mem_stresses_iff
/--
info: 'TopComb.Rigidity.mem_stresses_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.mem_stresses_iff

#check TopComb.Rigidity.finrank_trivialMotions
/--
info: 'TopComb.Rigidity.finrank_trivialMotions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.finrank_trivialMotions

#check TopComb.Rigidity.isInfinitesimallyRigid_iff_rank_add
/--
info: 'TopComb.Rigidity.isInfinitesimallyRigid_iff_rank_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isInfinitesimallyRigid_iff_rank_add

#check TopComb.Rigidity.isInfinitesimallyRigid_top
/--
info: 'TopComb.Rigidity.isInfinitesimallyRigid_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isInfinitesimallyRigid_top

#check TopComb.Rigidity.IsInfinitesimallyRigid.finrank_stresses
/--
info: 'TopComb.Rigidity.IsInfinitesimallyRigid.finrank_stresses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.IsInfinitesimallyRigid.finrank_stresses

#check TopComb.Rigidity.IsRigidOn.union
/--
info: 'TopComb.Rigidity.IsRigidOn.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.IsRigidOn.union

#check TopComb.Rigidity.GenericallyRigid.union
/--
info: 'TopComb.Rigidity.GenericallyRigid.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.GenericallyRigid.union

#check TopComb.Rigidity.genericallyRigid_iff_eventually
/--
info: 'TopComb.Rigidity.genericallyRigid_iff_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_iff_eventually

#check TopComb.Rigidity.genericallyRigid_coneGraph_iff
/--
info: 'TopComb.Rigidity.genericallyRigid_coneGraph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_coneGraph_iff

#check TopComb.Rigidity.GenericallyRigid.vertexSplitting
/--
info: 'TopComb.Rigidity.GenericallyRigid.vertexSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.GenericallyRigid.vertexSplitting

#check TopComb.Rigidity.genericallyRigid_of_isMinimalChain
/--
info: 'TopComb.Rigidity.genericallyRigid_of_isMinimalChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_of_isMinimalChain

#check TopComb.Rigidity.IsMinimalCycle.genericallyRigid
/--
info: 'TopComb.Rigidity.IsMinimalCycle.genericallyRigid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.IsMinimalCycle.genericallyRigid

#check TopComb.Rigidity.genericallyRigid_oneSkeleton
/--
info: 'TopComb.Rigidity.genericallyRigid_oneSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_oneSkeleton

#check TopComb.Rigidity.genericallyRigid_of_isNormalPseudomanifold
/--
info: 'TopComb.Rigidity.genericallyRigid_of_isNormalPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_of_isNormalPseudomanifold

#check TopComb.Rigidity.genericallyRigid_of_homeomorph_sphere
/--
info: 'TopComb.Rigidity.genericallyRigid_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_of_homeomorph_sphere

#check TopComb.Rigidity.genericallyRigid_three_of_homeomorph_sphere
/--
info: 'TopComb.Rigidity.genericallyRigid_three_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_three_of_homeomorph_sphere

#check TopComb.Rigidity.mul_faceCount_zero_le
/--
info: 'TopComb.Rigidity.mul_faceCount_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.mul_faceCount_zero_le

#check TopComb.Rigidity.hNumber_one_le_hNumber_two
/--
info: 'TopComb.Rigidity.hNumber_one_le_hNumber_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.hNumber_one_le_hNumber_two

#check TopComb.Rigidity.choose_mul_faceCount_zero_le
/--
info: 'TopComb.Rigidity.choose_mul_faceCount_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.choose_mul_faceCount_zero_le

#check TopComb.Rigidity.mul_faceCount_zero_le_facets
/--
info: 'TopComb.Rigidity.mul_faceCount_zero_le_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.mul_faceCount_zero_le_facets

#check TopComb.Rigidity.lowerBound_of_homeomorph_sphere
/--
info: 'TopComb.Rigidity.lowerBound_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.lowerBound_of_homeomorph_sphere

#check TopComb.Rigidity.lowerBound_boundaryComplex
/--
info: 'TopComb.Rigidity.lowerBound_boundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.lowerBound_boundaryComplex

#check TopComb.Rigidity.faceCount_of_isStacked
/--
info: 'TopComb.Rigidity.faceCount_of_isStacked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.faceCount_of_isStacked

#check TopComb.Rigidity.faceCount_facets_of_isStacked
/--
info: 'TopComb.Rigidity.faceCount_facets_of_isStacked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.faceCount_facets_of_isStacked

#check TopComb.Rigidity.isDTree_of_isMinimalChain
/--
info: 'TopComb.Rigidity.isDTree_of_isMinimalChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isDTree_of_isMinimalChain

#check TopComb.Rigidity.isStacked_of_faceCount_one_eq
/--
info: 'TopComb.Rigidity.isStacked_of_faceCount_one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isStacked_of_faceCount_one_eq

#check TopComb.Rigidity.isStacked_iff_faceCount_one_eq
/--
info: 'TopComb.Rigidity.isStacked_iff_faceCount_one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isStacked_iff_faceCount_one_eq

#check TopComb.Rigidity.isStacked_iff_hNumber_eq
/--
info: 'TopComb.Rigidity.isStacked_iff_hNumber_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isStacked_iff_hNumber_eq

#check TopComb.Rigidity.isStacked_iff_faceCount_eq
/--
info: 'TopComb.Rigidity.isStacked_iff_faceCount_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isStacked_iff_faceCount_eq

#check TopComb.Rigidity.isStacked_iff_faceCount_facets_eq
/--
info: 'TopComb.Rigidity.isStacked_iff_faceCount_facets_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isStacked_iff_faceCount_facets_eq

#check TopComb.Rigidity.faceCount_le_of_homeomorph_three_sphere
/--
info: 'TopComb.Rigidity.faceCount_le_of_homeomorph_three_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.faceCount_le_of_homeomorph_three_sphere

#check TopComb.Rigidity.isNormalPseudomanifold_of_chartedSpace

/-- info: 'TopComb.Rigidity.isNormalPseudomanifold_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isNormalPseudomanifold_of_chartedSpace

#check TopComb.Rigidity.genericallyRigid_of_chartedSpace

/-- info: 'TopComb.Rigidity.genericallyRigid_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.genericallyRigid_of_chartedSpace

#check TopComb.Rigidity.lowerBound_of_chartedSpace

/-- info: 'TopComb.Rigidity.lowerBound_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.lowerBound_of_chartedSpace

#check TopComb.Rigidity.isStacked_of_chartedSpace

/-- info: 'TopComb.Rigidity.isStacked_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.isStacked_of_chartedSpace

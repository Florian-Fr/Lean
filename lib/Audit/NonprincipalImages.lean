module

import TopComb.TransformationGroups.NonprincipalImages.Dimension
import TopComb.TransformationGroups.NonprincipalImages.Resolution
import TopComb.TransformationGroups.NonprincipalImages.SlicePieces
import TopComb.TransformationGroups.NonprincipalImages.SphereImages

/-! The nonprincipal orbits of a smooth action as a smooth image of a closed manifold: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

-- TopComb.TransformationGroups.NonprincipalImages.SphereImages

#check TopComb.StandardSphere
/--
info: 'TopComb.StandardSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StandardSphere

#check TopComb.image_ball_subset_image_sphere
/--
info: 'TopComb.image_ball_subset_image_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_ball_subset_image_sphere

#check TopComb.exists_contMDiff_sphere_range_mem_nhds
/--
info: 'TopComb.exists_contMDiff_sphere_range_mem_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_sphere_range_mem_nhds

#check TopComb.SphereCovered
/--
info: 'TopComb.SphereCovered' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered

#check TopComb.SphereCovered.of_range
/--
info: 'TopComb.SphereCovered.of_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered.of_range

#check TopComb.SphereCovered.empty
/--
info: 'TopComb.SphereCovered.empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered.empty

#check TopComb.SphereCovered.mono
/--
info: 'TopComb.SphereCovered.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered.mono

#check TopComb.SphereCovered.union
/--
info: 'TopComb.SphereCovered.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered.union

#check TopComb.SphereCovered.biUnion
/--
info: 'TopComb.SphereCovered.biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered.biUnion

#check TopComb.SphereCovered.of_isCompact
/--
info: 'TopComb.SphereCovered.of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered.of_isCompact

#check TopComb.SphereCovered.exists_contMDiff_range_eq
/--
info: 'TopComb.SphereCovered.exists_contMDiff_range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCovered.exists_contMDiff_range_eq

-- TopComb.TransformationGroups.NonprincipalImages.SlicePieces

#check TopComb.exists_cosetParametrization
/--
info: 'TopComb.exists_cosetParametrization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cosetParametrization

#check TopComb.normalizerIn
/--
info: 'TopComb.normalizerIn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerIn

#check TopComb.smul_mem_fixedVectors_of_mem_normalizer
/--
info: 'TopComb.smul_mem_fixedVectors_of_mem_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_fixedVectors_of_mem_normalizer

#check TopComb.isClosed_normalizerIn
/--
info: 'TopComb.isClosed_normalizerIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_normalizerIn

#check TopComb.exists_sphere_piece
/--
info: 'TopComb.exists_sphere_piece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphere_piece

#check TopComb.sphereCovered_smul_fixedVectors
/--
info: 'TopComb.sphereCovered_smul_fixedVectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCovered_smul_fixedVectors

-- TopComb.TransformationGroups.NonprincipalImages.Dimension

#check TopComb.IsPrincipalOrbit.of_stabilizer_le
/--
info: 'TopComb.IsPrincipalOrbit.of_stabilizer_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalOrbit.of_stabilizer_le

#check TopComb.eventually_stabilizer_eq
/--
info: 'TopComb.eventually_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_stabilizer_eq

#check TopComb.finrank_add_finrank_le_of_coveringDim_le
/--
info: 'TopComb.finrank_add_finrank_le_of_coveringDim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_add_finrank_le_of_coveringDim_le

-- TopComb.TransformationGroups.NonprincipalImages.Resolution

#check TopComb.isOpen_principal
/--
info: 'TopComb.isOpen_principal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_principal

#check TopComb.isClosed_nonprincipal
/--
info: 'TopComb.isClosed_nonprincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_nonprincipal

#check TopComb.hasCoveringDimLE_nonprincipal
/--
info: 'TopComb.hasCoveringDimLE_nonprincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_nonprincipal

#check TopComb.sphereCovered_nonprincipal
/--
info: 'TopComb.sphereCovered_nonprincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCovered_nonprincipal

#check TopComb.exists_contMDiff_range_eq_nonprincipal
/--
info: 'TopComb.exists_contMDiff_range_eq_nonprincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_range_eq_nonprincipal

import TopComb.BorsukUlamBall
import TopComb.BorsukUlamLyusternikShnirelman
import TopComb.Necklace.Measures
import TopComb.Connectivity.Skeleton
import TopComb.Simplicial.Geometric
import TopComb.Simplicial.AffineExtension
import TopComb.MassPartition.MomentCurve.Crossing
import TopComb.Simplicial.MonotoneFaceMap
import TopComb.Kneser.GaleHemisphere
import TopComb.Simplicial.Tucker
import TopComb.Necklace.BeadRounding
import TopComb.Convex.HyperplaneTransversal
import TopComb.Convex.GeneralPositionBisection
import TopComb.Convex.RainbowPartition
import TopComb.Convex.TransversalCompact
import TopComb.Spaces.GeometricJoin

/-! # Axiom audit of the library: Chapters 1–4 of Matoušek's *Using the Borsuk–Ulam Theorem*

Prints the library results behind Chapters 1–4 of J. Matoušek, *Using the Borsuk–Ulam Theorem*
(geometric simplicial complexes, the Borsuk–Ulam theorem for the ball and the
Lyusternik–Shnirel'man covers, Tucker's lemma for triangulated balls, ham sandwich theorems,
necklaces, transversals, Gale's lemma, skeleta and the join of spaces) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/MatousekChapters1to4.lean`. -/

#check TopComb.BorsukUlam.not_exists_odd_on_boundary
/--
info: 'TopComb.BorsukUlam.not_exists_odd_on_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.not_exists_odd_on_boundary

#check TopComb.BorsukUlam.exists_antipodal_mem_of_closed_cover
/--
info: 'TopComb.BorsukUlam.exists_antipodal_mem_of_closed_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_antipodal_mem_of_closed_cover

#check TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover
/--
info: 'TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover

#check TopComb.Necklace.continuous_cdf_of_nullSingleton
/--
info: 'TopComb.Necklace.continuous_cdf_of_nullSingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.continuous_cdf_of_nullSingleton

#check TopComb.Necklace.measureReal_Icc_eq_cdf_sub
/--
info: 'TopComb.Necklace.measureReal_Icc_eq_cdf_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.measureReal_Icc_eq_cdf_sub

#check TopComb.Necklace.necklace_measures
/--
info: 'TopComb.Necklace.necklace_measures' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.necklace_measures

#check TopComb.Necklace.hobby_rice_measures
/--
info: 'TopComb.Necklace.hobby_rice_measures' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.hobby_rice_measures

#check TopComb.Necklace.necklace_unitInterval
/--
info: 'TopComb.Necklace.necklace_unitInterval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.necklace_unitInterval

#check TopComb.Necklace.hobby_rice_unitInterval
/--
info: 'TopComb.Necklace.hobby_rice_unitInterval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.hobby_rice_unitInterval

#check TopComb.isConnBelow_iff_of_isNConnected
/--
info: 'TopComb.isConnBelow_iff_of_isNConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_iff_of_isNConnected

#check TopComb.isConnBelow_realization_iff_skeleton
/--
info: 'TopComb.isConnBelow_realization_iff_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_realization_iff_skeleton

#check TopComb.Simplicial.affineIndependent_iff_linearIndependent_prod_one
/--
info: 'TopComb.Simplicial.affineIndependent_iff_linearIndependent_prod_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.affineIndependent_iff_linearIndependent_prod_one

#check TopComb.Simplicial.affineIndependent_fin_iff
/--
info: 'TopComb.Simplicial.affineIndependent_fin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.affineIndependent_fin_iff

#check TopComb.Simplicial.exists_simplicialComplex_faces_simplex
/--
info: 'TopComb.Simplicial.exists_simplicialComplex_faces_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.exists_simplicialComplex_faces_simplex

#check TopComb.Simplicial.exists_isGeometricRealization_of_affineIndependent
/--
info: 'TopComb.Simplicial.exists_isGeometricRealization_of_affineIndependent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.exists_isGeometricRealization_of_affineIndependent

#check TopComb.Simplicial.affineIndependent_momentPt
/--
info: 'TopComb.Simplicial.affineIndependent_momentPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.affineIndependent_momentPt

#check TopComb.Simplicial.exists_isGeometricRealization_euclidean
/--
info: 'TopComb.Simplicial.exists_isGeometricRealization_euclidean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.exists_isGeometricRealization_euclidean

#check TopComb.Simplicial.affineExtension_eq
/--
info: 'TopComb.Simplicial.affineExtension_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.affineExtension_eq

#check TopComb.Simplicial.affineExtension_mem_space
/--
info: 'TopComb.Simplicial.affineExtension_mem_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.affineExtension_mem_space

#check TopComb.Simplicial.continuousOn_affineExtension
/--
info: 'TopComb.Simplicial.continuousOn_affineExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.continuousOn_affineExtension

#check TopComb.Simplicial.injOn_affineExtension
/--
info: 'TopComb.Simplicial.injOn_affineExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.injOn_affineExtension

#check TopComb.Simplicial.exists_homeomorph_affineExtension
/--
info: 'TopComb.Simplicial.exists_homeomorph_affineExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.exists_homeomorph_affineExtension

#check TopComb.MassPartition.card_le_of_mem_hyperplane
/--
info: 'TopComb.MassPartition.card_le_of_mem_hyperplane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.card_le_of_mem_hyperplane

#check TopComb.MassPartition.crosses_of_card_eq
/--
info: 'TopComb.MassPartition.crosses_of_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.crosses_of_card_eq

#check TopComb.Simplicial.monotoneFaceMap_faceBarycenter
/--
info: 'TopComb.Simplicial.monotoneFaceMap_faceBarycenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.monotoneFaceMap_faceBarycenter

#check TopComb.exists_gale_configuration
/--
info: 'TopComb.exists_gale_configuration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gale_configuration

#check TopComb.galePoint_injective
/--
info: 'TopComb.galePoint_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.galePoint_injective

#check TopComb.BallTriangulation.not_exists_crossLabeling
/--
info: 'TopComb.BallTriangulation.not_exists_crossLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallTriangulation.not_exists_crossLabeling

#check TopComb.BallTriangulation.exists_complementary_edge
/--
info: 'TopComb.BallTriangulation.exists_complementary_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallTriangulation.exists_complementary_edge

#check TopComb.labelMap_ne_zero
/--
info: 'TopComb.labelMap_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.labelMap_ne_zero

#check TopComb.Necklace.exists_isSplitting_of_classIncr
/--
info: 'TopComb.Necklace.exists_isSplitting_of_classIncr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_isSplitting_of_classIncr

#check TopComb.Necklace.exists_isSplitting
/--
info: 'TopComb.Necklace.exists_isSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_isSplitting

#check TopComb.Transversal.exists_transversal_of_familyColorable
/--
info: 'TopComb.Transversal.exists_transversal_of_familyColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_transversal_of_familyColorable

#check TopComb.Transversal.exists_transversal_of_familyColorable_finset
/--
info: 'TopComb.Transversal.exists_transversal_of_familyColorable_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_transversal_of_familyColorable_finset

#check TopComb.Transversal.exists_common_transversal_polytopes
/--
info: 'TopComb.Transversal.exists_common_transversal_polytopes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_common_transversal_polytopes

#check TopComb.Transversal.exists_bisecting_hyperplane
/--
info: 'TopComb.Transversal.exists_bisecting_hyperplane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_bisecting_hyperplane

#check TopComb.Transversal.exists_bisecting_hyperplane_of_generalPosition
/--
info: 'TopComb.Transversal.exists_bisecting_hyperplane_of_generalPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_bisecting_hyperplane_of_generalPosition

#check TopComb.Transversal.inGeneralPosition_of_card_hyperplane_le
/--
info: 'TopComb.Transversal.inGeneralPosition_of_card_hyperplane_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.inGeneralPosition_of_card_hyperplane_le

#check TopComb.Transversal.exists_inner_add_eq
/--
info: 'TopComb.Transversal.exists_inner_add_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_inner_add_eq

#check TopComb.Transversal.exists_rainbowPartition_of_generalPosition
/--
info: 'TopComb.Transversal.exists_rainbowPartition_of_generalPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_rainbowPartition_of_generalPosition

#check TopComb.Transversal.exists_rainbowPartition
/--
info: 'TopComb.Transversal.exists_rainbowPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_rainbowPartition

#check TopComb.Transversal.exists_common_transversal_finite
/--
info: 'TopComb.Transversal.exists_common_transversal_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_common_transversal_finite

#check TopComb.Transversal.exists_common_transversal_compact
/--
info: 'TopComb.Transversal.exists_common_transversal_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Transversal.exists_common_transversal_compact

#check TopComb.IsSkewPair.eq_of_combination_eq
/--
info: 'TopComb.IsSkewPair.eq_of_combination_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSkewPair.eq_of_combination_eq

#check TopComb.exists_homeomorph_segmentJoin
/--
info: 'TopComb.exists_homeomorph_segmentJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_segmentJoin

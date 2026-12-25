module

import TopComb.Dimension.DifferentiableImages
import TopComb.Connectivity.DifferentiableImageComplement
import TopComb.Index.PrincipalGenus
import TopComb.Index.PrincipalGenusCategory
import TopComb.Index.PrincipalGenusBound
import TopComb.Index.SphereSubsetGenus
import TopComb.Geometry.SphericalCone
import TopComb.Index.SphericalConeChains

/-!
# Axiom checks for the genus of free parts of spheres

Checks of the modules on differentiable images and the connectivity of their complements, on the
genus of free actions of compact Lie groups, and on spherical cones and chains of saturated cones.
-/

-- TopComb.Dimension.DifferentiableImages

#check @TopComb.IsDiffImage
/-- info: 'TopComb.IsDiffImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage

#check @TopComb.IsDiffImage.image
/-- info: 'TopComb.IsDiffImage.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.image

#check @TopComb.IsDiffImage.prod
/-- info: 'TopComb.IsDiffImage.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.prod

#check @TopComb.IsDiffImage.dimH_le
/-- info: 'TopComb.IsDiffImage.dimH_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.dimH_le

#check @TopComb.IsDiffImage.dense_compl
/-- info: 'TopComb.IsDiffImage.dense_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.dense_compl

#check @TopComb.IsDiffImage.image_manifold_prod
/-- info: 'TopComb.IsDiffImage.image_manifold_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.image_manifold_prod

#check @TopComb.isDiffImage_range
/-- info: 'TopComb.isDiffImage_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDiffImage_range

-- TopComb.Connectivity.DifferentiableImageComplement

#check @TopComb.IsDiffImage.isConnBelow_compl
/-- info: 'TopComb.IsDiffImage.isConnBelow_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.isConnBelow_compl

#check @TopComb.linearCone
/-- info: 'TopComb.linearCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearCone

#check @TopComb.IsDiffImage.linearCone
/-- info: 'TopComb.IsDiffImage.linearCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.linearCone

#check @TopComb.complConeOverHomotopyEquiv
/-- info: 'TopComb.complConeOverHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complConeOverHomotopyEquiv

#check @TopComb.IsDiffImage.isConnBelow_sphere_compl
/-- info: 'TopComb.IsDiffImage.isConnBelow_sphere_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.isConnBelow_sphere_compl

-- TopComb.Index.PrincipalGenus

#check @TopComb.continuous_translationFunction_of_compactSpace
/-- info: 'TopComb.continuous_translationFunction_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_translationFunction_of_compactSpace

#check @TopComb.PrincipalGenus.IsTrivialOver
/-- info: 'TopComb.PrincipalGenus.IsTrivialOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.IsTrivialOver

#check @TopComb.PrincipalGenus.GenusLE
/-- info: 'TopComb.PrincipalGenus.GenusLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.GenusLE

#check @TopComb.PrincipalGenus.genus
/-- info: 'TopComb.PrincipalGenus.genus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus

#check @TopComb.PrincipalGenus.genus_le_iff
/-- info: 'TopComb.PrincipalGenus.genus_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_le_iff

#check @TopComb.PrincipalGenus.isTrivialOver_iff_exists_section
/-- info: 'TopComb.PrincipalGenus.isTrivialOver_iff_exists_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.isTrivialOver_iff_exists_section

#check @TopComb.PrincipalGenus.isTrivialOver_iff_exists_equivariant
/-- info: 'TopComb.PrincipalGenus.isTrivialOver_iff_exists_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.isTrivialOver_iff_exists_equivariant

#check @TopComb.PrincipalGenus.isTrivialOver_iff_exists_map
/-- info: 'TopComb.PrincipalGenus.isTrivialOver_iff_exists_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.isTrivialOver_iff_exists_map

#check @TopComb.PrincipalGenus.genusLE_iff_exists_invariant_cover
/-- info: 'TopComb.PrincipalGenus.genusLE_iff_exists_invariant_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genusLE_iff_exists_invariant_cover

#check @TopComb.PrincipalGenus.genus_le_of_map
/-- info: 'TopComb.PrincipalGenus.genus_le_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_le_of_map

#check @TopComb.PrincipalGenus.GenusLE.groupGenus
/-- info: 'TopComb.PrincipalGenus.GenusLE.groupGenus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.GenusLE.groupGenus

#check @TopComb.PrincipalGenus.genus_eq_groupGenus
/-- info: 'TopComb.PrincipalGenus.genus_eq_groupGenus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_eq_groupGenus

#check @TopComb.PrincipalGenus.genus_eq_one_of_subsingleton
/-- info: 'TopComb.PrincipalGenus.genus_eq_one_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_eq_one_of_subsingleton

-- TopComb.Index.PrincipalGenusCategory

#check @TopComb.PrincipalGenus.isHurewiczFibration_orbitMap
/-- info: 'TopComb.PrincipalGenus.isHurewiczFibration_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.isHurewiczFibration_orbitMap

#check @TopComb.PrincipalGenus.genus_eq_strictSectionalCategoryCount
/-- info: 'TopComb.PrincipalGenus.genus_eq_strictSectionalCategoryCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_eq_strictSectionalCategoryCount

#check @TopComb.PrincipalGenus.genus_eq_sectionalCategoryCount
/-- info: 'TopComb.PrincipalGenus.genus_eq_sectionalCategoryCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_eq_sectionalCategoryCount

#check @TopComb.PrincipalGenus.genus_le_lsCategoryCount
/-- info: 'TopComb.PrincipalGenus.genus_le_lsCategoryCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_le_lsCategoryCount

#check @TopComb.PrincipalGenus.genus_lt_top
/-- info: 'TopComb.PrincipalGenus.genus_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_lt_top

-- TopComb.Index.PrincipalGenusBound

#check @TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow
/-- info: 'TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow

#check @TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow_lie
/-- info: 'TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow_lie

-- TopComb.Index.SphereSubsetGenus

#check @TopComb.PrincipalGenus.GenusLE.finrank_le_of_sphere
/-- info: 'TopComb.PrincipalGenus.GenusLE.finrank_le_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.GenusLE.finrank_le_of_sphere

#check @TopComb.PrincipalGenus.finrank_le_genus_of_sphere
/-- info: 'TopComb.PrincipalGenus.finrank_le_genus_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.finrank_le_genus_of_sphere

#check @TopComb.PrincipalGenus.genus_le_lsCategoryCount_of_lieGroup
/-- info: 'TopComb.PrincipalGenus.genus_le_lsCategoryCount_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.genus_le_lsCategoryCount_of_lieGroup

#check @TopComb.PrincipalGenus.finrank_le_lsCategoryCount_of_sphere
/-- info: 'TopComb.PrincipalGenus.finrank_le_lsCategoryCount_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.finrank_le_lsCategoryCount_of_sphere

-- TopComb.Geometry.SphericalCone

#check @TopComb.stronglyLocallyContractibleSpace_iUnion_convex
/-- info: 'TopComb.stronglyLocallyContractibleSpace_iUnion_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stronglyLocallyContractibleSpace_iUnion_convex

#check @TopComb.exists_isCompact_starConvex_nhds
/-- info: 'TopComb.exists_isCompact_starConvex_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCompact_starConvex_nhds

#check @TopComb.sphericalCone
/-- info: 'TopComb.sphericalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphericalCone

#check @TopComb.sphericalCone_of_nonempty
/-- info: 'TopComb.sphericalCone_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphericalCone_of_nonempty

#check @TopComb.isCompact_sphericalCone
/-- info: 'TopComb.isCompact_sphericalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompact_sphericalCone

#check @TopComb.exists_contractible_nhds_sphericalCone
/-- info: 'TopComb.exists_contractible_nhds_sphericalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contractible_nhds_sphericalCone

-- TopComb.Index.SphericalConeChains

#check @TopComb.IsDiffImage.exists_vertex
/-- info: 'TopComb.IsDiffImage.exists_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.exists_vertex

#check @TopComb.IsDiffImage.sphericalCone
/-- info: 'TopComb.IsDiffImage.sphericalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.sphericalCone

#check @TopComb.IsDiffImage.saturation
/-- info: 'TopComb.IsDiffImage.saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiffImage.saturation

#check @TopComb.IsConeChain
/-- info: 'TopComb.IsConeChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeChain

#check @TopComb.IsConeChain.eq_zero_of_isPretransitive
/-- info: 'TopComb.IsConeChain.eq_zero_of_isPretransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeChain.eq_zero_of_isPretransitive

#check @TopComb.exists_isConeChain
/-- info: 'TopComb.exists_isConeChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isConeChain

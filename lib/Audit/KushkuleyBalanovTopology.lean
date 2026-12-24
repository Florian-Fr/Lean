import TopComb.Dimension.CechSeparation
import TopComb.Dimension.CompactFrontier
import TopComb.Dimension.DisjointRefinement
import TopComb.Dimension.EmptyInterior
import TopComb.Dimension.FiniteOrbit
import TopComb.Dimension.FiniteSections
import TopComb.Dimension.FreeTarget
import TopComb.Dimension.Hausdorff
import TopComb.Dimension.InductiveEquality
import TopComb.Dimension.Morita
import TopComb.Dimension.RegularImage
import TopComb.Dimension.RegularLevel
import TopComb.Dimension.RelativeExtension
import TopComb.Dimension.SeparableFrontier
import TopComb.Dimension.SimultaneousFrontier
import TopComb.Dimension.SmallFrontier
import TopComb.Dimension.Sphere
import TopComb.Dimension.StratifiedFrontier
import TopComb.Dimension.ZeroMesh
import TopComb.TransformationGroups.ArrangementDimension
import TopComb.TransformationGroups.ArrangementTube
import TopComb.TransformationGroups.CircleTranslation
import TopComb.TransformationGroups.CountableStrata
import TopComb.TransformationGroups.CylinderData
import TopComb.TransformationGroups.DenseChains
import TopComb.TransformationGroups.DenseSection
import TopComb.TransformationGroups.FiniteManifold
import TopComb.TransformationGroups.FiniteOrbitSlice
import TopComb.TransformationGroups.FinitePrincipal
import TopComb.TransformationGroups.FiniteSubgroupModulus
import TopComb.TransformationGroups.FreeCover
import TopComb.TransformationGroups.FreeOrbitDimension
import TopComb.TransformationGroups.FreePieces
import TopComb.TransformationGroups.GENRExtension
import TopComb.TransformationGroups.HomotopyDimension
import TopComb.TransformationGroups.HomotopyExpansion
import TopComb.TransformationGroups.InvariantFrontier
import TopComb.TransformationGroups.LargeFiniteSubgroups
import TopComb.TransformationGroups.MixedCover
import TopComb.TransformationGroups.MixedPieces
import TopComb.TransformationGroups.NormSqProduct
import TopComb.TransformationGroups.OrbitDivisor
import TopComb.TransformationGroups.OrbitTypeInduction
import TopComb.TransformationGroups.PadicAction
import TopComb.TransformationGroups.PartitionTrivialization
import TopComb.TransformationGroups.PrincipalPreimage
import TopComb.TransformationGroups.RationalDual
import TopComb.TransformationGroups.RegularSphereProduct
import TopComb.TransformationGroups.RelativeOrbitExtension
import TopComb.TransformationGroups.SaturationGlue
import TopComb.TransformationGroups.SectionDimension
import TopComb.TransformationGroups.SectionFrontier
import TopComb.TransformationGroups.SphereAction
import TopComb.TransformationGroups.SphereNormalChart
import TopComb.TransformationGroups.SphereTube
import TopComb.TransformationGroups.StratumSections
import TopComb.TransformationGroups.TorusPrimeSubgroups
import TopComb.TransformationGroups.TrivialFixed

/-! # Topology results for Kushkuley and Balanov. Statements and transitive axioms -/

-- TopComb.Dimension.CechSeparation

#check TopComb.Cech.evalZero

#check TopComb.Cech.isLocallyConstant_evalZero
/-- info: 'TopComb.Cech.isLocallyConstant_evalZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyConstant_evalZero

#check TopComb.Cech.evalZero_eq_zero_of_mem
/-- info: 'TopComb.Cech.evalZero_eq_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.evalZero_eq_zero_of_mem

#check TopComb.Cech.exists_isClopen_of_subsingleton_cohomology_one
/-- info: 'TopComb.Cech.exists_isClopen_of_subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isClopen_of_subsingleton_cohomology_one

#check TopComb.Cech.exists_nontrivial_cohomology_one
/-- info: 'TopComb.Cech.exists_nontrivial_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_nontrivial_cohomology_one

-- TopComb.Dimension.CompactFrontier

#check TopComb.hasCoveringDimLE_frontier_iUnion
/-- info: 'TopComb.hasCoveringDimLE_frontier_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_frontier_iUnion

#check TopComb.exists_open_small_frontier_of_isCompact
/-- info: 'TopComb.exists_open_small_frontier_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_small_frontier_of_isCompact

#check TopComb.exists_open_small_frontier_of_isClosed
/-- info: 'TopComb.exists_open_small_frontier_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_small_frontier_of_isClosed

-- TopComb.Dimension.DisjointRefinement

#check TopComb.exists_disjoint_refinement_of_small_frontiers
/-- info: 'TopComb.exists_disjoint_refinement_of_small_frontiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_refinement_of_small_frontiers

#check TopComb.exists_disjoint_refinement_of_locallyEuclidean
/-- info: 'TopComb.exists_disjoint_refinement_of_locallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_refinement_of_locallyEuclidean

-- TopComb.Dimension.EmptyInterior

#check TopComb.hasCoveringDimLE_of_interior_eq_empty_euclidean
/-- info: 'TopComb.hasCoveringDimLE_of_interior_eq_empty_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_interior_eq_empty_euclidean

#check TopComb.hasCoveringDimLE_of_interior_eq_empty
/-- info: 'TopComb.hasCoveringDimLE_of_interior_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_interior_eq_empty

-- TopComb.Dimension.FiniteOrbit

#check TopComb.locallyFinite_image_of_isProperMap
/-- info: 'TopComb.locallyFinite_image_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyFinite_image_of_isProperMap

#check TopComb.paracompactSpace_of_open_proper_surjection
/-- info: 'TopComb.paracompactSpace_of_open_proper_surjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_of_open_proper_surjection

#check TopComb.coveringDim_orbitRel_quotient_eq_of_finite_orbits
/-- info: 'TopComb.coveringDim_orbitRel_quotient_eq_of_finite_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbitRel_quotient_eq_of_finite_orbits

#check TopComb.coveringDim_orbitRel_quotient_eq_of_finite
/-- info: 'TopComb.coveringDim_orbitRel_quotient_eq_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbitRel_quotient_eq_of_finite

-- TopComb.Dimension.FiniteSections

#check TopComb.exists_finite_closed_sections
/-- info: 'TopComb.exists_finite_closed_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_closed_sections

-- TopComb.Dimension.FreeTarget

#check TopComb.GIndex.isEmpty_equivariantMap_of_hasCoveringDimLE_lie
/-- info: 'TopComb.GIndex.isEmpty_equivariantMap_of_hasCoveringDimLE_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.isEmpty_equivariantMap_of_hasCoveringDimLE_lie

#check TopComb.isUnit_of_isCoprime_finite_subgroup_card
/-- info: 'TopComb.isUnit_of_isCoprime_finite_subgroup_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_of_isCoprime_finite_subgroup_card

-- TopComb.Dimension.Hausdorff

#check TopComb.hasCoveringDimLE_of_dimH_lt
/-- info: 'TopComb.hasCoveringDimLE_of_dimH_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_dimH_lt

#check TopComb.hasCoveringDimLE_of_dimH_le
/-- info: 'TopComb.hasCoveringDimLE_of_dimH_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_dimH_le

-- TopComb.Dimension.InductiveEquality

#check TopComb.zeroDimensionalSpace_compl_iUnion_frontier
/-- info: 'TopComb.zeroDimensionalSpace_compl_iUnion_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroDimensionalSpace_compl_iUnion_frontier

#check TopComb.hasLargeInductiveDimensionLT_of_hasCoveringDimLT
/-- info: 'TopComb.hasLargeInductiveDimensionLT_of_hasCoveringDimLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasLargeInductiveDimensionLT_of_hasCoveringDimLT

#check TopComb.largeInductiveDimension_eq_coveringDim
/-- info: 'TopComb.largeInductiveDimension_eq_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.largeInductiveDimension_eq_coveringDim

#check TopComb.exists_zeroDimensional_cover_of_hasSmallInductiveDimensionLT
/-- info: 'TopComb.exists_zeroDimensional_cover_of_hasSmallInductiveDimensionLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_zeroDimensional_cover_of_hasSmallInductiveDimensionLT

#check TopComb.hasCoveringDimLT_of_hasSmallInductiveDimensionLT
/-- info: 'TopComb.hasCoveringDimLT_of_hasSmallInductiveDimensionLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLT_of_hasSmallInductiveDimensionLT

#check TopComb.hasCoveringDimLT_iff_exists_zeroDimensional_cover
/-- info: 'TopComb.hasCoveringDimLT_iff_exists_zeroDimensional_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLT_iff_exists_zeroDimensional_cover

#check TopComb.smallInductiveDimension_eq_coveringDim
/-- info: 'TopComb.smallInductiveDimension_eq_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallInductiveDimension_eq_coveringDim

#check TopComb.smallInductiveDimension_eq_largeInductiveDimension
/-- info: 'TopComb.smallInductiveDimension_eq_largeInductiveDimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallInductiveDimension_eq_largeInductiveDimension

-- TopComb.Dimension.Morita

#check TopComb.le_coveringDim_of_nontrivial_cohomology
/-- info: 'TopComb.le_coveringDim_of_nontrivial_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_coveringDim_of_nontrivial_cohomology

#check TopComb.le_coveringDim_prod_euclidean_of_nontrivial_cohomology
/-- info: 'TopComb.le_coveringDim_prod_euclidean_of_nontrivial_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_coveringDim_prod_euclidean_of_nontrivial_cohomology

#check TopComb.coveringDim_prod_euclidean_eq_of_nontrivial_cohomology
/-- info: 'TopComb.coveringDim_prod_euclidean_eq_of_nontrivial_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_prod_euclidean_eq_of_nontrivial_cohomology

#check TopComb.coveringDim_prod_euclidean_eq_of_dim_le_one
/-- info: 'TopComb.coveringDim_prod_euclidean_eq_of_dim_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_prod_euclidean_eq_of_dim_le_one

#check TopComb.coveringDim_prod_euclidean_eq_of_top
/-- info: 'TopComb.coveringDim_prod_euclidean_eq_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_prod_euclidean_eq_of_top

#check TopComb.hasCoveringDimLE_prod_euclidean_iff_zero
/-- info: 'TopComb.hasCoveringDimLE_prod_euclidean_iff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_prod_euclidean_iff_zero

-- TopComb.Dimension.RegularImage

#check TopComb.dimH_image_regular_level
/-- info: 'TopComb.dimH_image_regular_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dimH_image_regular_level

#check TopComb.dimH_image_regular_levels
/-- info: 'TopComb.dimH_image_regular_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dimH_image_regular_levels

#check TopComb.hasCoveringDimLE_image_regular_levels
/-- info: 'TopComb.hasCoveringDimLE_image_regular_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_image_regular_levels

-- TopComb.Dimension.RegularLevel

#check TopComb.hasCoveringDimLE_regular_level
/-- info: 'TopComb.hasCoveringDimLE_regular_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_regular_level

#check TopComb.coveringDim_regular_level_add_le
/-- info: 'TopComb.coveringDim_regular_level_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_regular_level_add_le

#check TopComb.hasCoveringDimLE_regular_levels
/-- info: 'TopComb.hasCoveringDimLE_regular_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_regular_levels

-- TopComb.Dimension.RelativeExtension

#check TopComb.exists_extension_of_extension_neighborhood
/-- info: 'TopComb.exists_extension_of_extension_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_extension_neighborhood

#check TopComb.exists_extension_neighborhood_of_retract
/-- info: 'TopComb.exists_extension_neighborhood_of_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_neighborhood_of_retract

#check TopComb.exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract

-- TopComb.Dimension.SeparableFrontier

#check TopComb.exists_open_separable_frontier_of_isCompact
/-- info: 'TopComb.exists_open_separable_frontier_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_separable_frontier_of_isCompact

#check TopComb.exists_disjoint_refinement_of_countable_small_frontiers
/-- info: 'TopComb.exists_disjoint_refinement_of_countable_small_frontiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_refinement_of_countable_small_frontiers

#check TopComb.exists_open_separable_frontier
/-- info: 'TopComb.exists_open_separable_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_separable_frontier

-- TopComb.Dimension.SimultaneousFrontier

#check TopComb.isOpen_setOf_hasSmallZeroCover
/-- info: 'TopComb.isOpen_setOf_hasSmallZeroCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_setOf_hasSmallZeroCover

#check TopComb.hasCoveringDimLE_of_forall_hasSmallZeroCover
/-- info: 'TopComb.hasCoveringDimLE_of_forall_hasSmallZeroCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_forall_hasSmallZeroCover

#check TopComb.dense_setOf_hasSmallZeroCover_restrict
/-- info: 'TopComb.dense_setOf_hasSmallZeroCover_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_setOf_hasSmallZeroCover_restrict

#check TopComb.dense_setOf_forall_hasSmallZeroCover
/-- info: 'TopComb.dense_setOf_forall_hasSmallZeroCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_setOf_forall_hasSmallZeroCover

#check TopComb.exists_open_simultaneous_frontier
/-- info: 'TopComb.exists_open_simultaneous_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_simultaneous_frontier

-- TopComb.Dimension.SmallFrontier

#check TopComb.isLocallyEuclideanAt_cylinder
/-- info: 'TopComb.isLocallyEuclideanAt_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_cylinder

#check TopComb.IsLocallyEuclideanAt.exists_open_small_frontier
/-- info: 'TopComb.IsLocallyEuclideanAt.exists_open_small_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.exists_open_small_frontier

-- TopComb.Dimension.Sphere

#check TopComb.isConnBelow_sphere_of_finrank
/-- info: 'TopComb.isConnBelow_sphere_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_sphere_of_finrank

#check TopComb.isEuclideanNeighborhoodRetract_sphere
/-- info: 'TopComb.isEuclideanNeighborhoodRetract_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEuclideanNeighborhoodRetract_sphere

-- TopComb.Dimension.StratifiedFrontier

#check TopComb.exists_open_frontier_avoiding
/-- info: 'TopComb.exists_open_frontier_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_frontier_avoiding

#check TopComb.exists_open_stratified_frontier
/-- info: 'TopComb.exists_open_stratified_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_stratified_frontier

-- TopComb.Dimension.ZeroMesh

#check TopComb.HasSmallZeroCover

#check TopComb.exists_approx_small_zero_cover
/-- info: 'TopComb.exists_approx_small_zero_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_approx_small_zero_cover

-- TopComb.TransformationGroups.ArrangementDimension

#check TopComb.ArrangementTube.dimH_image_deform_le
/-- info: 'TopComb.ArrangementTube.dimH_image_deform_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.dimH_image_deform_le

#check TopComb.ArrangementTube.dimH_image_homotopy_le
/-- info: 'TopComb.ArrangementTube.dimH_image_homotopy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.dimH_image_homotopy_le

-- TopComb.TransformationGroups.ArrangementTube

#check TopComb.ArrangementTube.gauge

#check TopComb.ArrangementTube.gauge_le
/-- info: 'TopComb.ArrangementTube.gauge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.gauge_le

#check TopComb.ArrangementTube.exists_min
/-- info: 'TopComb.ArrangementTube.exists_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.exists_min

#check TopComb.ArrangementTube.gauge_nonneg
/-- info: 'TopComb.ArrangementTube.gauge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.gauge_nonneg

#check TopComb.ArrangementTube.gauge_eq_zero_iff
/-- info: 'TopComb.ArrangementTube.gauge_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.gauge_eq_zero_iff

#check TopComb.ArrangementTube.continuous_gauge
/-- info: 'TopComb.ArrangementTube.continuous_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.continuous_gauge

#check TopComb.ArrangementTube.flat

#check TopComb.ArrangementTube.weight

#check TopComb.ArrangementTube.continuous_weight
/-- info: 'TopComb.ArrangementTube.continuous_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.continuous_weight

#check TopComb.ArrangementTube.weight_nonneg
/-- info: 'TopComb.ArrangementTube.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.weight_nonneg

#check TopComb.ArrangementTube.sum_weight_pos
/-- info: 'TopComb.ArrangementTube.sum_weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.sum_weight_pos

#check TopComb.ArrangementTube.coeff

#check TopComb.ArrangementTube.project

#check TopComb.ArrangementTube.project_eq_self
/-- info: 'TopComb.ArrangementTube.project_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.project_eq_self

#check TopComb.ArrangementTube.project_mem
/-- info: 'TopComb.ArrangementTube.project_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.project_mem

#check TopComb.ArrangementTube.continuous_project
/-- info: 'TopComb.ArrangementTube.continuous_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.continuous_project

#check TopComb.ArrangementTube.gauge_map
/-- info: 'TopComb.ArrangementTube.gauge_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.gauge_map

#check TopComb.ArrangementTube.project_map
/-- info: 'TopComb.ArrangementTube.project_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.project_map

#check TopComb.ArrangementTube.segment

#check TopComb.ArrangementTube.deform

#check TopComb.ArrangementTube.continuous_segment
/-- info: 'TopComb.ArrangementTube.continuous_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.continuous_segment

#check TopComb.ArrangementTube.segment_bound
/-- info: 'TopComb.ArrangementTube.segment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.segment_bound

#check TopComb.ArrangementTube.deform_norm
/-- info: 'TopComb.ArrangementTube.deform_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.deform_norm

#check TopComb.ArrangementTube.continuousAt_deform
/-- info: 'TopComb.ArrangementTube.continuousAt_deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.continuousAt_deform

#check TopComb.ArrangementTube.gauge_deform_le
/-- info: 'TopComb.ArrangementTube.gauge_deform_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.gauge_deform_le

#check TopComb.ArrangementTube.deform_zero
/-- info: 'TopComb.ArrangementTube.deform_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.deform_zero

#check TopComb.ArrangementTube.gauge_deform_one
/-- info: 'TopComb.ArrangementTube.gauge_deform_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.gauge_deform_one

#check TopComb.ArrangementTube.deform_fixed
/-- info: 'TopComb.ArrangementTube.deform_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.deform_fixed

#check TopComb.ArrangementTube.deform_map
/-- info: 'TopComb.ArrangementTube.deform_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.deform_map

#check TopComb.ArrangementTube.neighborhood

#check TopComb.ArrangementTube.isOpen_neighborhood
/-- info: 'TopComb.ArrangementTube.isOpen_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.isOpen_neighborhood

#check TopComb.ArrangementTube.exists_small_radius
/-- info: 'TopComb.ArrangementTube.exists_small_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.exists_small_radius

#check TopComb.ArrangementTube.gauge_deform_lt
/-- info: 'TopComb.ArrangementTube.gauge_deform_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.gauge_deform_lt

#check TopComb.ArrangementTube.mem_closure_neighborhood
/-- info: 'TopComb.ArrangementTube.mem_closure_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.mem_closure_neighborhood

#check TopComb.ArrangementTube.homotopy

#check TopComb.ArrangementTube.homotopy_apply
/-- info: 'TopComb.ArrangementTube.homotopy_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrangementTube.homotopy_apply

-- TopComb.TransformationGroups.CircleTranslation

#check TopComb.onePointTranslation_fixed_iff
/-- info: 'TopComb.onePointTranslation_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointTranslation_fixed_iff

#check TopComb.continuous_onePointTranslation_real
/-- info: 'TopComb.continuous_onePointTranslation_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_onePointTranslation_real

#check TopComb.not_continuous_onePointTranslation_of_compact
/-- info: 'TopComb.not_continuous_onePointTranslation_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_continuous_onePointTranslation_of_compact

#check TopComb.positiveRealLogEquiv

-- TopComb.TransformationGroups.CountableStrata

#check TopComb.countable_range_orbitTypeOf_of_secondCountableTopology
/-- info: 'TopComb.countable_range_orbitTypeOf_of_secondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.countable_range_orbitTypeOf_of_secondCountableTopology

#check TopComb.coveringDim_quotientPointsOfType_add_le_of_prod_euclidean
/-- info: 'TopComb.coveringDim_quotientPointsOfType_add_le_of_prod_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotientPointsOfType_add_le_of_prod_euclidean

#check TopComb.coveringDim_quotientPointsOfType_add_le_of_locallyEuclidean
/-- info: 'TopComb.coveringDim_quotientPointsOfType_add_le_of_locallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotientPointsOfType_add_le_of_locallyEuclidean

-- TopComb.TransformationGroups.CylinderData

#check TopComb.cylinderDataSet

#check TopComb.isClosed_cylinderDataSet
/-- info: 'TopComb.isClosed_cylinderDataSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_cylinderDataSet

#check TopComb.cylinderDataSet_invariant
/-- info: 'TopComb.cylinderDataSet_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderDataSet_invariant

#check TopComb.exists_cylinder_data
/-- info: 'TopComb.exists_cylinder_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinder_data

-- TopComb.TransformationGroups.DenseChains

#check TopComb.finite_range_stabilizer_of_locallySmooth
/-- info: 'TopComb.finite_range_stabilizer_of_locallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_stabilizer_of_locallySmooth

#check TopComb.eventually_fixedPoints_eq_of_dense_iUnion
/-- info: 'TopComb.eventually_fixedPoints_eq_of_dense_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_fixedPoints_eq_of_dense_iUnion

#check TopComb.eventually_le_index_stabilizer_of_dense_iUnion
/-- info: 'TopComb.eventually_le_index_stabilizer_of_dense_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_le_index_stabilizer_of_dense_iUnion

#check TopComb.eventually_pow_dvd_index_stabilizer_of_dense_iUnion
/-- info: 'TopComb.eventually_pow_dvd_index_stabilizer_of_dense_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_pow_dvd_index_stabilizer_of_dense_iUnion

#check TopComb.exists_dense_pGroup_chain_torus
/-- info: 'TopComb.exists_dense_pGroup_chain_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dense_pGroup_chain_torus

-- TopComb.TransformationGroups.DenseSection

#check TopComb.IsOpenSectionImage

#check TopComb.IsOpenSectionImage.isOpen
/-- info: 'TopComb.IsOpenSectionImage.isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenSectionImage.isOpen

#check TopComb.IsOpenSectionImage.isOpenEmbedding
/-- info: 'TopComb.IsOpenSectionImage.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenSectionImage.isOpenEmbedding

#check TopComb.exists_dense_open_section_of_local_sections
/-- info: 'TopComb.exists_dense_open_section_of_local_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dense_open_section_of_local_sections

#check TopComb.IsOpenSectionImage.closure_inter_preimage
/-- info: 'TopComb.IsOpenSectionImage.closure_inter_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenSectionImage.closure_inter_preimage

-- TopComb.TransformationGroups.FiniteManifold

#check TopComb.interior_fixedPoints_smul_eq_empty
/-- info: 'TopComb.interior_fixedPoints_smul_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interior_fixedPoints_smul_eq_empty

#check TopComb.dense_stabilizer_eq_actionKernel
/-- info: 'TopComb.dense_stabilizer_eq_actionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_stabilizer_eq_actionKernel

#check TopComb.interior_ne_actionKernel_eq_empty
/-- info: 'TopComb.interior_ne_actionKernel_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interior_ne_actionKernel_eq_empty

#check TopComb.isPrincipalIsotropy_actionKernel_topological
/-- info: 'TopComb.isPrincipalIsotropy_actionKernel_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_actionKernel_topological

#check TopComb.IsPrincipalIsotropy.eq_actionKernel_topological
/-- info: 'TopComb.IsPrincipalIsotropy.eq_actionKernel_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.eq_actionKernel_topological

#check TopComb.hasCoveringDimLE_ne_actionKernel_topological
/-- info: 'TopComb.hasCoveringDimLE_ne_actionKernel_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_ne_actionKernel_topological

-- TopComb.TransformationGroups.FiniteOrbitSlice

#check TopComb.exists_isSlice_of_finite_orbit
/-- info: 'TopComb.exists_isSlice_of_finite_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSlice_of_finite_orbit

-- TopComb.TransformationGroups.FinitePrincipal

#check TopComb.isClosed_ne_actionKernel
/-- info: 'TopComb.isClosed_ne_actionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_ne_actionKernel

#check TopComb.stabilizer_smul_ne_actionKernel
/-- info: 'TopComb.stabilizer_smul_ne_actionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_smul_ne_actionKernel

#check TopComb.IsPrincipalIsotropy.eq_actionKernel
/-- info: 'TopComb.IsPrincipalIsotropy.eq_actionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.eq_actionKernel

#check TopComb.isPrincipalIsotropy_actionKernel
/-- info: 'TopComb.isPrincipalIsotropy_actionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_actionKernel

#check TopComb.hasCoveringDimLE_ne_actionKernel
/-- info: 'TopComb.hasCoveringDimLE_ne_actionKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_ne_actionKernel

-- TopComb.TransformationGroups.FiniteSubgroupModulus

#check TopComb.finiteSubgroupModulus

#check TopComb.finiteSubgroupModulus_dvd_iff
/-- info: 'TopComb.finiteSubgroupModulus_dvd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteSubgroupModulus_dvd_iff

#check TopComb.finiteSubgroupModulus_dvd_nat_iff
/-- info: 'TopComb.finiteSubgroupModulus_dvd_nat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteSubgroupModulus_dvd_nat_iff

#check TopComb.finiteSubgroupModulus_eq_card
/-- info: 'TopComb.finiteSubgroupModulus_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteSubgroupModulus_eq_card

#check TopComb.finiteSubgroupModulus_eq_zero_iff
/-- info: 'TopComb.finiteSubgroupModulus_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteSubgroupModulus_eq_zero_iff

#check TopComb.finiteSubgroupModulus_dvd_of_injective
/-- info: 'TopComb.finiteSubgroupModulus_dvd_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteSubgroupModulus_dvd_of_injective

#check TopComb.finiteSubgroupModulus_congr
/-- info: 'TopComb.finiteSubgroupModulus_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteSubgroupModulus_congr

-- TopComb.TransformationGroups.FreeCover

#check TopComb.exists_free_neighborhood_of_finite
/-- info: 'TopComb.exists_free_neighborhood_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_free_neighborhood_of_finite

#check TopComb.closed_dim_saturation_iUnion
/-- info: 'TopComb.closed_dim_saturation_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closed_dim_saturation_iUnion

#check TopComb.exists_free_cover_small_frontier
/-- info: 'TopComb.exists_free_cover_small_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_free_cover_small_frontier

-- TopComb.TransformationGroups.FreeOrbitDimension

#check TopComb.BundleChart.preimageHomeomorph

#check TopComb.coveringDim_preimage_le_add_of_bundleCharts
/-- info: 'TopComb.coveringDim_preimage_le_add_of_bundleCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_le_add_of_bundleCharts

#check TopComb.isLocallyEuclideanAt_preimage_of_bundleCharts
/-- info: 'TopComb.isLocallyEuclideanAt_preimage_of_bundleCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_preimage_of_bundleCharts

#check TopComb.coveringDim_preimage_eq_prod_of_bundleCharts
/-- info: 'TopComb.coveringDim_preimage_eq_prod_of_bundleCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_eq_prod_of_bundleCharts

#check TopComb.coveringDim_add_le_prod_of_locallyEuclidean
/-- info: 'TopComb.coveringDim_add_le_prod_of_locallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_prod_of_locallyEuclidean

#check TopComb.coveringDim_add_le_prod_of_locallyClosed_cover
/-- info: 'TopComb.coveringDim_add_le_prod_of_locallyClosed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_prod_of_locallyClosed_cover

#check TopComb.coveringDim_prod_eq_prod_euclidean_of_locallyEuclidean
/-- info: 'TopComb.coveringDim_prod_eq_prod_euclidean_of_locallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_prod_eq_prod_euclidean_of_locallyEuclidean

#check TopComb.exists_bundleChart_orbitRel_of_oneType
/-- info: 'TopComb.exists_bundleChart_orbitRel_of_oneType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bundleChart_orbitRel_of_oneType

#check TopComb.hasCoveringDimLE_preimage_orbitRel_of_oneType
/-- info: 'TopComb.hasCoveringDimLE_preimage_orbitRel_of_oneType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_preimage_orbitRel_of_oneType

#check TopComb.hasCoveringDimLE_preimage_orbitRel_of_free
/-- info: 'TopComb.hasCoveringDimLE_preimage_orbitRel_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_preimage_orbitRel_of_free

#check TopComb.exists_isLocallyEuclideanAt_group
/-- info: 'TopComb.exists_isLocallyEuclideanAt_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_group

#check TopComb.exists_coveringDim_group_eq
/-- info: 'TopComb.exists_coveringDim_group_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_group_eq

#check TopComb.exists_bundleChart_orbitRel_of_free
/-- info: 'TopComb.exists_bundleChart_orbitRel_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bundleChart_orbitRel_of_free

#check TopComb.coveringDim_preimage_orbitRel_eq_prod_of_free
/-- info: 'TopComb.coveringDim_preimage_orbitRel_eq_prod_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_orbitRel_eq_prod_of_free

#check TopComb.coveringDim_preimage_orbitRel_le_add_of_free
/-- info: 'TopComb.coveringDim_preimage_orbitRel_le_add_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_orbitRel_le_add_of_free

#check TopComb.coveringDim_preimage_orbitRel_eq_add_of_free
/-- info: 'TopComb.coveringDim_preimage_orbitRel_eq_add_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_orbitRel_eq_add_of_free

#check TopComb.hasCoveringDimLE_orbitRel_of_free_infinite
/-- info: 'TopComb.hasCoveringDimLE_orbitRel_of_free_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_orbitRel_of_free_infinite

-- TopComb.TransformationGroups.FreePieces

#check TopComb.exists_compact_orbit_representatives
/-- info: 'TopComb.exists_compact_orbit_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_compact_orbit_representatives

#check TopComb.exists_compact_free_pieces
/-- info: 'TopComb.exists_compact_free_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_compact_free_pieces

-- TopComb.TransformationGroups.GENRExtension

#check TopComb.fixedBasis_repr_orthogonalOp
/-- info: 'TopComb.fixedBasis_repr_orthogonalOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBasis_repr_orthogonalOp

#check TopComb.exists_fixed_equivariant_retraction
/-- info: 'TopComb.exists_fixed_equivariant_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixed_equivariant_retraction

-- TopComb.TransformationGroups.HomotopyDimension

#check TopComb.stabilizer_homotopyAction
/-- info: 'TopComb.stabilizer_homotopyAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_homotopyAction

#check TopComb.finite_orbitType_homotopyDomain
/-- info: 'TopComb.finite_orbitType_homotopyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbitType_homotopyDomain

#check TopComb.orbitHomotopyHomeomorph

#check TopComb.hasCoveringDimLE_homotopyDomain
/-- info: 'TopComb.hasCoveringDimLE_homotopyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_homotopyDomain

-- TopComb.TransformationGroups.HomotopyExpansion

#check TopComb.homotopyAction

#check TopComb.continuousSMul_homotopyAction
/-- info: 'TopComb.continuousSMul_homotopyAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_homotopyAction

#check TopComb.homotopyDomain

#check TopComb.isClosed_homotopyDomain
/-- info: 'TopComb.isClosed_homotopyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_homotopyDomain

#check TopComb.smul_mem_homotopyDomain
/-- info: 'TopComb.smul_mem_homotopyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_homotopyDomain

#check TopComb.exists_equivariant_homotopy_data
/-- info: 'TopComb.exists_equivariant_homotopy_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_homotopy_data

#check TopComb.exists_invariant_tube_of_homotopyDomain
/-- info: 'TopComb.exists_invariant_tube_of_homotopyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_tube_of_homotopyDomain

#check TopComb.exists_invariant_cutoff
/-- info: 'TopComb.exists_invariant_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_cutoff

#check TopComb.exists_equivariant_homotopy_expansion
/-- info: 'TopComb.exists_equivariant_homotopy_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_homotopy_expansion

-- TopComb.TransformationGroups.InvariantFrontier

#check TopComb.closure_saturation_finite
/-- info: 'TopComb.closure_saturation_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closure_saturation_finite

#check TopComb.frontier_saturation_subset
/-- info: 'TopComb.frontier_saturation_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frontier_saturation_subset

#check TopComb.exists_invariant_open_of_small_frontier
/-- info: 'TopComb.exists_invariant_open_of_small_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_open_of_small_frontier

-- TopComb.TransformationGroups.LargeFiniteSubgroups

#check TopComb.exists_orderOf_circle_eq
/-- info: 'TopComb.exists_orderOf_circle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orderOf_circle_eq

#check TopComb.exists_orderOf_eq_of_infinite_compactLieGroup
/-- info: 'TopComb.exists_orderOf_eq_of_infinite_compactLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orderOf_eq_of_infinite_compactLieGroup

#check TopComb.exists_large_finite_subgroup
/-- info: 'TopComb.exists_large_finite_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_large_finite_subgroup

#check TopComb.eq_zero_of_forall_finite_subgroup_card_dvd
/-- info: 'TopComb.eq_zero_of_forall_finite_subgroup_card_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_forall_finite_subgroup_card_dvd

-- TopComb.TransformationGroups.MixedCover

#check TopComb.hasCoveringDimLE_inter_of_subset_saturation
/-- info: 'TopComb.hasCoveringDimLE_inter_of_subset_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_inter_of_subset_saturation

#check TopComb.exists_mixed_cover_small_frontier
/-- info: 'TopComb.exists_mixed_cover_small_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mixed_cover_small_frontier

-- TopComb.TransformationGroups.MixedPieces

#check TopComb.exists_compact_coset_pieces
/-- info: 'TopComb.exists_compact_coset_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_compact_coset_pieces

-- TopComb.TransformationGroups.NormSqProduct

#check TopComb.normSqProduct

#check TopComb.normSqProduct_nonneg
/-- info: 'TopComb.normSqProduct_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSqProduct_nonneg

#check TopComb.normSqProduct_eq_zero_iff
/-- info: 'TopComb.normSqProduct_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSqProduct_eq_zero_iff

#check TopComb.contDiff_normSqProduct
/-- info: 'TopComb.contDiff_normSqProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_normSqProduct

#check TopComb.fderiv_normSqProduct_of_eq
/-- info: 'TopComb.fderiv_normSqProduct_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_normSqProduct_of_eq

#check TopComb.fderiv_normSqProduct_self
/-- info: 'TopComb.fderiv_normSqProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_normSqProduct_self

#check TopComb.eventually_fderiv_normSqProduct_pos
/-- info: 'TopComb.eventually_fderiv_normSqProduct_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_fderiv_normSqProduct_pos

#check TopComb.exists_regular_levels_normSqProduct
/-- info: 'TopComb.exists_regular_levels_normSqProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_regular_levels_normSqProduct

-- TopComb.TransformationGroups.OrbitDivisor

#check TopComb.card_dvd_stabilizer_index_of_free_subgroup
/-- info: 'TopComb.card_dvd_stabilizer_index_of_free_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_dvd_stabilizer_index_of_free_subgroup

#check TopComb.card_dvd_gcd_stabilizer_index_of_free_subgroup
/-- info: 'TopComb.card_dvd_gcd_stabilizer_index_of_free_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_dvd_gcd_stabilizer_index_of_free_subgroup

-- TopComb.TransformationGroups.OrbitTypeInduction

#check TopComb.orbitType_induction_maximal
/-- info: 'TopComb.orbitType_induction_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_induction_maximal

#check TopComb.orbitType_induction
/-- info: 'TopComb.orbitType_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_induction

-- TopComb.TransformationGroups.PadicAction

#check TopComb.exists_injective_padic_ratLinearMap_real
/-- info: 'TopComb.exists_injective_padic_ratLinearMap_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_padic_ratLinearMap_real

#check TopComb.exists_injective_padicInt_addMonoidHom_real
/-- info: 'TopComb.exists_injective_padicInt_addMonoidHom_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_padicInt_addMonoidHom_real

#check TopComb.onePointTranslation

#check TopComb.onePointTranslation_injective
/-- info: 'TopComb.onePointTranslation_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointTranslation_injective

#check TopComb.exists_injective_padicInt_homeomorph_sphere
/-- info: 'TopComb.exists_injective_padicInt_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_padicInt_homeomorph_sphere

-- TopComb.TransformationGroups.PartitionTrivialization

#check TopComb.BundleChart.exists_homeomorph_of_partition
/-- info: 'TopComb.BundleChart.exists_homeomorph_of_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleChart.exists_homeomorph_of_partition

-- TopComb.TransformationGroups.PrincipalPreimage

#check TopComb.coveringDim_preimage_orbitRel_inter_pointsOfType_le
/-- info: 'TopComb.coveringDim_preimage_orbitRel_inter_pointsOfType_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_orbitRel_inter_pointsOfType_le

#check TopComb.coveringDim_preimage_orbitRel_le_of_locallySmooth
/-- info: 'TopComb.coveringDim_preimage_orbitRel_le_of_locallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_orbitRel_le_of_locallySmooth

#check TopComb.coveringDim_preimage_orbitRel_le_of_isPrincipalIsotropy
/-- info: 'TopComb.coveringDim_preimage_orbitRel_le_of_isPrincipalIsotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_preimage_orbitRel_le_of_isPrincipalIsotropy

-- TopComb.TransformationGroups.RationalDual

#check TopComb.rationalDual

#check TopComb.isClosed_rationalDual
/-- info: 'TopComb.isClosed_rationalDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_rationalDual

#check TopComb.rationalCharacter

#check TopComb.not_totallyDisconnectedSpace_rationalDual
/-- info: 'TopComb.not_totallyDisconnectedSpace_rationalDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_totallyDisconnectedSpace_rationalDual

#check TopComb.rationalDual_eq_one_of_pow_eq_one
/-- info: 'TopComb.rationalDual_eq_one_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rationalDual_eq_one_of_pow_eq_one

#check TopComb.rationalDual_finite_subgroup_eq_bot
/-- info: 'TopComb.rationalDual_finite_subgroup_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rationalDual_finite_subgroup_eq_bot

#check TopComb.exists_compact_not_totallyDisconnected_only_trivial_finite_subgroups
/-- info: 'TopComb.exists_compact_not_totallyDisconnected_only_trivial_finite_subgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_compact_not_totallyDisconnected_only_trivial_finite_subgroups

-- TopComb.TransformationGroups.RegularSphereProduct

#check TopComb.eventually_fderiv_normSqProduct_comp_pos
/-- info: 'TopComb.eventually_fderiv_normSqProduct_comp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_fderiv_normSqProduct_comp_pos

#check TopComb.exists_mvfderiv_sphere_pos
/-- info: 'TopComb.exists_mvfderiv_sphere_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mvfderiv_sphere_pos

#check TopComb.exists_regular_levels_normSqProduct_comp
/-- info: 'TopComb.exists_regular_levels_normSqProduct_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_regular_levels_normSqProduct_comp

#check TopComb.frontier_lt_eq_of_mfderiv_ne_zero
/-- info: 'TopComb.frontier_lt_eq_of_mfderiv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frontier_lt_eq_of_mfderiv_ne_zero

#check TopComb.exists_smoothEmbedding_frontier_lt
/-- info: 'TopComb.exists_smoothEmbedding_frontier_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smoothEmbedding_frontier_lt

-- TopComb.TransformationGroups.RelativeOrbitExtension

#check TopComb.ExtendsOnSections

#check TopComb.HasExtensionNear

#check TopComb.HasExtensionNear.adjoin_section
/-- info: 'TopComb.HasExtensionNear.adjoin_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasExtensionNear.adjoin_section

#check TopComb.hasExtensionNear_of_finite_orbitTypes
/-- info: 'TopComb.hasExtensionNear_of_finite_orbitTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasExtensionNear_of_finite_orbitTypes

-- TopComb.TransformationGroups.SaturationGlue

#check TopComb.exists_extension_union_saturation
/-- info: 'TopComb.exists_extension_union_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_union_saturation

-- TopComb.TransformationGroups.SectionDimension

#check TopComb.exists_nat_coveringDim_eq
/-- info: 'TopComb.exists_nat_coveringDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nat_coveringDim_eq

#check TopComb.coveringDim_open_eq_of_small_compl
/-- info: 'TopComb.coveringDim_open_eq_of_small_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_open_eq_of_small_compl

#check TopComb.IsOpenSectionImage.coveringDim_eq
/-- info: 'TopComb.IsOpenSectionImage.coveringDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenSectionImage.coveringDim_eq

-- TopComb.TransformationGroups.SectionFrontier

#check TopComb.isOpenSectionImage_iUnion_of_disjoint
/-- info: 'TopComb.isOpenSectionImage_iUnion_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenSectionImage_iUnion_of_disjoint

#check TopComb.exists_global_section_of_disjoint
/-- info: 'TopComb.exists_global_section_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_global_section_of_disjoint

#check TopComb.hasCoveringDimLE_of_subset_section_ranges
/-- info: 'TopComb.hasCoveringDimLE_of_subset_section_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_subset_section_ranges

#check TopComb.exists_dense_section_small_frontier
/-- info: 'TopComb.exists_dense_section_small_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dense_section_small_frontier

-- TopComb.TransformationGroups.SphereAction

#check TopComb.sphereActionHom

#check TopComb.sphereActionHom_apply
/-- info: 'TopComb.sphereActionHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereActionHom_apply

#check TopComb.continuous_sphereActionHom
/-- info: 'TopComb.continuous_sphereActionHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sphereActionHom

#check TopComb.contMDiff_sphereActionHom
/-- info: 'TopComb.contMDiff_sphereActionHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_sphereActionHom

-- TopComb.TransformationGroups.SphereNormalChart

#check TopComb.SphereTube.orthogonal_sum_ne_zero
/-- info: 'TopComb.SphereTube.orthogonal_sum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.orthogonal_sum_ne_zero

#check TopComb.SphereTube.normalChart

#check TopComb.SphereTube.normalChart_zero
/-- info: 'TopComb.SphereTube.normalChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.normalChart_zero

#check TopComb.SphereTube.normalChart_fst
/-- info: 'TopComb.SphereTube.normalChart_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.normalChart_fst

#check TopComb.SphereTube.normalChart_snd
/-- info: 'TopComb.SphereTube.normalChart_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.normalChart_snd

#check TopComb.SphereTube.normalChart_projection_ne_zero
/-- info: 'TopComb.SphereTube.normalChart_projection_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.normalChart_projection_ne_zero

#check TopComb.SphereTube.normalChartIn

#check TopComb.SphereTube.normalChartInv

#check TopComb.SphereTube.normalChartHomeomorph

#check TopComb.SphereTube.isOpenEmbedding_normalChart
/-- info: 'TopComb.SphereTube.isOpenEmbedding_normalChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.isOpenEmbedding_normalChart

-- TopComb.TransformationGroups.SphereTube

#check TopComb.SphereTube.radius

#check TopComb.SphereTube.base

#check TopComb.SphereTube.arc

#check TopComb.SphereTube.punctured

#check TopComb.SphereTube.level

#check TopComb.SphereTube.tube

#check TopComb.SphereTube.continuous_radius
/-- info: 'TopComb.SphereTube.continuous_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.continuous_radius

#check TopComb.SphereTube.radius_zero_iff
/-- info: 'TopComb.SphereTube.radius_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.radius_zero_iff

#check TopComb.SphereTube.base_mem
/-- info: 'TopComb.SphereTube.base_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.base_mem

#check TopComb.SphereTube.base_eq_self
/-- info: 'TopComb.SphereTube.base_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.base_eq_self

#check TopComb.SphereTube.pythagoras
/-- info: 'TopComb.SphereTube.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.pythagoras

#check TopComb.SphereTube.projection_ne_zero
/-- info: 'TopComb.SphereTube.projection_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.projection_ne_zero

#check TopComb.SphereTube.base_norm
/-- info: 'TopComb.SphereTube.base_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.base_norm

#check TopComb.SphereTube.contDiffAt_base
/-- info: 'TopComb.SphereTube.contDiffAt_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.contDiffAt_base

#check TopComb.SphereTube.arc_zero
/-- info: 'TopComb.SphereTube.arc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.arc_zero

#check TopComb.SphereTube.arc_self
/-- info: 'TopComb.SphereTube.arc_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.arc_self

#check TopComb.SphereTube.arc_fst
/-- info: 'TopComb.SphereTube.arc_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.arc_fst

#check TopComb.SphereTube.arc_snd
/-- info: 'TopComb.SphereTube.arc_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.arc_snd

#check TopComb.SphereTube.radius_arc
/-- info: 'TopComb.SphereTube.radius_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.radius_arc

#check TopComb.SphereTube.arc_norm
/-- info: 'TopComb.SphereTube.arc_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.arc_norm

#check TopComb.SphereTube.base_arc
/-- info: 'TopComb.SphereTube.base_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.base_arc

#check TopComb.SphereTube.arc_arc
/-- info: 'TopComb.SphereTube.arc_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.arc_arc

#check TopComb.SphereTube.contDiffAt_arc
/-- info: 'TopComb.SphereTube.contDiffAt_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.contDiffAt_arc

#check TopComb.SphereTube.point

#check TopComb.SphereTube.continuous_arc
/-- info: 'TopComb.SphereTube.continuous_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.continuous_arc

#check TopComb.SphereTube.collar

#check TopComb.SphereTube.isOpen_tube
/-- info: 'TopComb.SphereTube.isOpen_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.isOpen_tube

#check TopComb.SphereTube.frontier_tube
/-- info: 'TopComb.SphereTube.frontier_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.frontier_tube

#check TopComb.SphereTube.contDiff_radius_sq
/-- info: 'TopComb.SphereTube.contDiff_radius_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.contDiff_radius_sq

#check TopComb.SphereTube.exists_fderiv_radius_sq_pos
/-- info: 'TopComb.SphereTube.exists_fderiv_radius_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.exists_fderiv_radius_sq_pos

#check TopComb.SphereTube.mfderiv_radius_sq_ne_zero
/-- info: 'TopComb.SphereTube.mfderiv_radius_sq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.mfderiv_radius_sq_ne_zero

#check TopComb.SphereTube.smoothEmbedding_frontier_tube
/-- info: 'TopComb.SphereTube.smoothEmbedding_frontier_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.smoothEmbedding_frontier_tube

#check TopComb.SphereTube.mem_closure_tube_iff
/-- info: 'TopComb.SphereTube.mem_closure_tube_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.mem_closure_tube_iff

#check TopComb.SphereTube.radialFamily

#check TopComb.SphereTube.radialFamily_apply
/-- info: 'TopComb.SphereTube.radialFamily_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.radialFamily_apply

#check TopComb.SphereTube.radialFamily_endpoints
/-- info: 'TopComb.SphereTube.radialFamily_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.radialFamily_endpoints

#check TopComb.SphereTube.deriv_arc_ne_zero
/-- info: 'TopComb.SphereTube.deriv_arc_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.deriv_arc_ne_zero

#check TopComb.SphereTube.contMDiffOn_base
/-- info: 'TopComb.SphereTube.contMDiffOn_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.contMDiffOn_base

#check TopComb.SphereTube.collar_symm_apply
/-- info: 'TopComb.SphereTube.collar_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.collar_symm_apply

#check TopComb.SphereTube.contDiffAt_arc_prod
/-- info: 'TopComb.SphereTube.contDiffAt_arc_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.contDiffAt_arc_prod

#check TopComb.SphereTube.contDiffAt_collar_inverse
/-- info: 'TopComb.SphereTube.contDiffAt_collar_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTube.contDiffAt_collar_inverse

-- TopComb.TransformationGroups.StratumSections

#check TopComb.isEmbedding_orbitRel_mk_on_of_isClosed
/-- info: 'TopComb.isEmbedding_orbitRel_mk_on_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_orbitRel_mk_on_of_isClosed

#check TopComb.exists_local_fixed_section_of_stratum
/-- info: 'TopComb.exists_local_fixed_section_of_stratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_fixed_section_of_stratum

#check TopComb.hasCoveringDimLE_orbit_image_of_fixedSubMulAction
/-- info: 'TopComb.hasCoveringDimLE_orbit_image_of_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_orbit_image_of_fixedSubMulAction

#check TopComb.closure_range_section_inter
/-- info: 'TopComb.closure_range_section_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closure_range_section_inter

#check TopComb.stabilizer_eq_of_isOrbitOfType_of_fixed
/-- info: 'TopComb.stabilizer_eq_of_isOrbitOfType_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_isOrbitOfType_of_fixed

#check TopComb.exists_closed_stratum_sections
/-- info: 'TopComb.exists_closed_stratum_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_closed_stratum_sections

-- TopComb.TransformationGroups.TorusPrimeSubgroups

#check TopComb.dense_torus_large_prime_grid
/-- info: 'TopComb.dense_torus_large_prime_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_torus_large_prime_grid

#check TopComb.exists_prime_subgroup_free_on
/-- info: 'TopComb.exists_prime_subgroup_free_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prime_subgroup_free_on

-- TopComb.TransformationGroups.TrivialFixed

#check TopComb.fixedSubMulActionHomeomorphOfTrivial

#check TopComb.fixedSubMulActionBotHomeomorph

#check TopComb.fixedSubMulActionBotHomeomorph_apply
/-- info: 'TopComb.fixedSubMulActionBotHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSubMulActionBotHomeomorph_apply

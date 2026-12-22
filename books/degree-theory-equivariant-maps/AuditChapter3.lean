import KushkuleyBalanov.Chapter3.ArrangementPosition
import KushkuleyBalanov.Chapter3.ArrangementTube
import KushkuleyBalanov.Chapter3.Cap
import KushkuleyBalanov.Chapter3.Chain
import KushkuleyBalanov.Chapter3.Comparison
import KushkuleyBalanov.Chapter3.CylinderPosition
import KushkuleyBalanov.Chapter3.EqualTypes
import KushkuleyBalanov.Chapter3.Euler
import KushkuleyBalanov.Chapter3.FreeComplement
import KushkuleyBalanov.Chapter3.GeneralPosition
import KushkuleyBalanov.Chapter3.JoinComparison
import KushkuleyBalanov.Chapter3.LinearThom
import KushkuleyBalanov.Chapter3.LocalTubeCap
import KushkuleyBalanov.Chapter3.NormalDegree
import KushkuleyBalanov.Chapter3.NormalDisc
import KushkuleyBalanov.Chapter3.NormalSlice
import KushkuleyBalanov.Chapter3.Normalizer
import KushkuleyBalanov.Chapter3.Product
import KushkuleyBalanov.Chapter3.ProductCap
import KushkuleyBalanov.Chapter3.RegularDimension
import KushkuleyBalanov.Chapter3.RelativePosition
import KushkuleyBalanov.Chapter3.Semifree
import KushkuleyBalanov.Chapter3.SphereTube
import KushkuleyBalanov.Chapter3.StratumExtension
import KushkuleyBalanov.Chapter3.StratumProduct
import KushkuleyBalanov.Chapter3.ThomBundle
import KushkuleyBalanov.Chapter3.ThomProduct
import KushkuleyBalanov.Chapter3.ThomTube
import KushkuleyBalanov.Chapter3.Torus
import KushkuleyBalanov.Chapter3.TubeCap
import KushkuleyBalanov.Chapter3.TubeDimension

/-! # Kushkuley and Balanov, Chapter 3. Statements and transitive axioms -/

-- KushkuleyBalanov.Chapter3.ArrangementPosition

#check KushkuleyBalanov.GeneralPositionInDim.deform
/-- info: 'KushkuleyBalanov.GeneralPositionInDim.deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.GeneralPositionInDim.deform

#check KushkuleyBalanov.lemma_B_arrangement
/-- info: 'KushkuleyBalanov.lemma_B_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_arrangement

-- KushkuleyBalanov.Chapter3.ArrangementTube

#check KushkuleyBalanov.outsideDisplacement

#check KushkuleyBalanov.outsideDisplacement_conj
/-- info: 'KushkuleyBalanov.outsideDisplacement_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.outsideDisplacement_conj

#check KushkuleyBalanov.gauge_outsideDisplacement_zero
/-- info: 'KushkuleyBalanov.gauge_outsideDisplacement_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.gauge_outsideDisplacement_zero

#check KushkuleyBalanov.exists_outsideDisplacement_deformation
/-- info: 'KushkuleyBalanov.exists_outsideDisplacement_deformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_outsideDisplacement_deformation

#check KushkuleyBalanov.exists_nonprincipal_strong_deformation
/-- info: 'KushkuleyBalanov.exists_nonprincipal_strong_deformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_nonprincipal_strong_deformation

#check KushkuleyBalanov.exists_higherIsotropy_strong_deformation
/-- info: 'KushkuleyBalanov.exists_higherIsotropy_strong_deformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_higherIsotropy_strong_deformation

-- KushkuleyBalanov.Chapter3.Cap

#check KushkuleyBalanov.lemma_3_1
/-- info: 'KushkuleyBalanov.lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_1

#check KushkuleyBalanov.triadCap_map_eq_zero_of_pullback_eq_zero
/-- info: 'KushkuleyBalanov.triadCap_map_eq_zero_of_pullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.triadCap_map_eq_zero_of_pullback_eq_zero

#check KushkuleyBalanov.lemma_3_2_point
/-- info: 'KushkuleyBalanov.lemma_3_2_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2_point

#check KushkuleyBalanov.fibrePairMap

#check KushkuleyBalanov.kronecker_pullback_eq_localDegree
/-- info: 'KushkuleyBalanov.kronecker_pullback_eq_localDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.kronecker_pullback_eq_localDegree

#check KushkuleyBalanov.lemma_3_3_point
/-- info: 'KushkuleyBalanov.lemma_3_3_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_3_point

#check KushkuleyBalanov.lemma_3_4_point
/-- info: 'KushkuleyBalanov.lemma_3_4_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_4_point

#check KushkuleyBalanov.capLocalOrientation

#check KushkuleyBalanov.localDegree_smul_capLocalOrientation_eq_zero
/-- info: 'KushkuleyBalanov.localDegree_smul_capLocalOrientation_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.localDegree_smul_capLocalOrientation_eq_zero

#check KushkuleyBalanov.localDegree_eq_zero_of_detected_cap
/-- info: 'KushkuleyBalanov.localDegree_eq_zero_of_detected_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.localDegree_eq_zero_of_detected_cap

#check KushkuleyBalanov.localDegree_eq_zero_of_subsingleton_of_detected_cap
/-- info: 'KushkuleyBalanov.localDegree_eq_zero_of_subsingleton_of_detected_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.localDegree_eq_zero_of_subsingleton_of_detected_cap

-- KushkuleyBalanov.Chapter3.Chain

#check KushkuleyBalanov.degree_difference_free_block
/-- info: 'KushkuleyBalanov.degree_difference_free_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_difference_free_block

#check KushkuleyBalanov.theorem_3_1_three_types
/-- info: 'KushkuleyBalanov.theorem_3_1_three_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_3_1_three_types

-- KushkuleyBalanov.Chapter3.Comparison

#check KushkuleyBalanov.exists_homotopy_on_of_fixed
/-- info: 'KushkuleyBalanov.exists_homotopy_on_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_homotopy_on_of_fixed

#check KushkuleyBalanov.degree_modEq_of_equal_dimensions
/-- info: 'KushkuleyBalanov.degree_modEq_of_equal_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_modEq_of_equal_dimensions

#check KushkuleyBalanov.corollary_3_2_a
/-- info: 'KushkuleyBalanov.corollary_3_2_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_2_a

#check KushkuleyBalanov.theorem_3_1_bottom_single
/-- info: 'KushkuleyBalanov.theorem_3_1_bottom_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_3_1_bottom_single

#check KushkuleyBalanov.theorem_3_1_bottom_of_dvd
/-- info: 'KushkuleyBalanov.theorem_3_1_bottom_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_3_1_bottom_of_dvd

#check KushkuleyBalanov.exists_degree_difference_sum_of_equal_dimensions
/-- info: 'KushkuleyBalanov.exists_degree_difference_sum_of_equal_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_degree_difference_sum_of_equal_dimensions

#check KushkuleyBalanov.theorem_3_1_bottom_of_coprime
/-- info: 'KushkuleyBalanov.theorem_3_1_bottom_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_3_1_bottom_of_coprime

#check KushkuleyBalanov.exists_rank_bounds_of_fixed_dimensions
/-- info: 'KushkuleyBalanov.exists_rank_bounds_of_fixed_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_rank_bounds_of_fixed_dimensions

#check KushkuleyBalanov.degree_modEq_of_coveringDim
/-- info: 'KushkuleyBalanov.degree_modEq_of_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_modEq_of_coveringDim

#check KushkuleyBalanov.corollary_3_2_a_of_coveringDim
/-- info: 'KushkuleyBalanov.corollary_3_2_a_of_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_2_a_of_coveringDim

#check KushkuleyBalanov.theorem_3_1_bottom_of_coveringDim
/-- info: 'KushkuleyBalanov.theorem_3_1_bottom_of_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_3_1_bottom_of_coveringDim

-- KushkuleyBalanov.Chapter3.CylinderPosition

#check KushkuleyBalanov.cylinderPerm

#check KushkuleyBalanov.cylinderIncl

#check KushkuleyBalanov.lemma_B_cylinder_approx
/-- info: 'KushkuleyBalanov.lemma_B_cylinder_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_cylinder_approx

#check KushkuleyBalanov.lemma_3_8_cylinder_free_complement
/-- info: 'KushkuleyBalanov.lemma_3_8_cylinder_free_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_cylinder_free_complement

#check KushkuleyBalanov.lemma_3_8_cylinder_regions
/-- info: 'KushkuleyBalanov.lemma_3_8_cylinder_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_cylinder_regions

#check KushkuleyBalanov.lemma_3_8_cylinder_on
/-- info: 'KushkuleyBalanov.lemma_3_8_cylinder_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_cylinder_on

#check KushkuleyBalanov.lemma_3_8_cylinder_relative
/-- info: 'KushkuleyBalanov.lemma_3_8_cylinder_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_cylinder_relative

#check KushkuleyBalanov.lemma_3_8_cylinder_regular
/-- info: 'KushkuleyBalanov.lemma_3_8_cylinder_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_cylinder_regular

#check KushkuleyBalanov.lemma_3_8_cylinder_ends
/-- info: 'KushkuleyBalanov.lemma_3_8_cylinder_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_cylinder_ends

-- KushkuleyBalanov.Chapter3.EqualTypes

#check KushkuleyBalanov.coveringDim_fixed_of_orbitType_eq
/-- info: 'KushkuleyBalanov.coveringDim_fixed_of_orbitType_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.coveringDim_fixed_of_orbitType_eq

#check KushkuleyBalanov.equalDimensionTypes

#check KushkuleyBalanov.equalDimensionTypesBetween

#check KushkuleyBalanov.equalDimensionTypes_congr
/-- info: 'KushkuleyBalanov.equalDimensionTypes_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.equalDimensionTypes_congr

#check KushkuleyBalanov.equalDimensionTypesBetween_mono
/-- info: 'KushkuleyBalanov.equalDimensionTypesBetween_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.equalDimensionTypesBetween_mono

#check KushkuleyBalanov.mem_equalDimensionTypes_iff
/-- info: 'KushkuleyBalanov.mem_equalDimensionTypes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_equalDimensionTypes_iff

#check KushkuleyBalanov.equalDimensionTypes_finite_of_finite_range
/-- info: 'KushkuleyBalanov.equalDimensionTypes_finite_of_finite_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.equalDimensionTypes_finite_of_finite_range

#check KushkuleyBalanov.equalDimensionTypes_finite
/-- info: 'KushkuleyBalanov.equalDimensionTypes_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.equalDimensionTypes_finite

#check KushkuleyBalanov.equalDimensionTypesFinset

#check KushkuleyBalanov.mem_equalDimensionTypesFinset
/-- info: 'KushkuleyBalanov.mem_equalDimensionTypesFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_equalDimensionTypesFinset

#check KushkuleyBalanov.orbitTypeOf_mem_equalDimensionTypesFinset
/-- info: 'KushkuleyBalanov.orbitTypeOf_mem_equalDimensionTypesFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitTypeOf_mem_equalDimensionTypesFinset

#check KushkuleyBalanov.equalDimensionModulus

#check KushkuleyBalanov.dvd_equalDimensionModulus_iff
/-- info: 'KushkuleyBalanov.dvd_equalDimensionModulus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.dvd_equalDimensionModulus_iff

#check KushkuleyBalanov.card_orbitType_out_mk
/-- info: 'KushkuleyBalanov.card_orbitType_out_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.card_orbitType_out_mk

#check KushkuleyBalanov.bot_mem_equalDimensionTypesFinset
/-- info: 'KushkuleyBalanov.bot_mem_equalDimensionTypesFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.bot_mem_equalDimensionTypesFinset

#check KushkuleyBalanov.corollary_3_12_of_coveringDim
/-- info: 'KushkuleyBalanov.corollary_3_12_of_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_12_of_coveringDim

#check KushkuleyBalanov.corollary_3_2_a_of_notMem_equalDimensionTypes
/-- info: 'KushkuleyBalanov.corollary_3_2_a_of_notMem_equalDimensionTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_2_a_of_notMem_equalDimensionTypes

#check KushkuleyBalanov.exists_degree_difference_sum_equal_types
/-- info: 'KushkuleyBalanov.exists_degree_difference_sum_equal_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_degree_difference_sum_equal_types

#check KushkuleyBalanov.theorem_3_1_bottom_equal_types
/-- info: 'KushkuleyBalanov.theorem_3_1_bottom_equal_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_3_1_bottom_equal_types

-- KushkuleyBalanov.Chapter3.Euler

#check KushkuleyBalanov.isLocalHomeomorph_intermediate_projection
/-- info: 'KushkuleyBalanov.isLocalHomeomorph_intermediate_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isLocalHomeomorph_intermediate_projection

#check KushkuleyBalanov.isClosed_intermediate_subgroup
/-- info: 'KushkuleyBalanov.isClosed_intermediate_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isClosed_intermediate_subgroup

#check KushkuleyBalanov.isClosed_of_le_normalizer_of_isMaximalTorus
/-- info: 'KushkuleyBalanov.isClosed_of_le_normalizer_of_isMaximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isClosed_of_le_normalizer_of_isMaximalTorus

#check KushkuleyBalanov.isCoveringMap_quotientMapOfLE_intermediate
/-- info: 'KushkuleyBalanov.isCoveringMap_quotientMapOfLE_intermediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isCoveringMap_quotientMapOfLE_intermediate

#check KushkuleyBalanov.lemma_3_9_of_le_normalizer
/-- info: 'KushkuleyBalanov.lemma_3_9_of_le_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_9_of_le_normalizer

#check KushkuleyBalanov.lemma_3_9_of_finiteIndex
/-- info: 'KushkuleyBalanov.lemma_3_9_of_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_9_of_finiteIndex

#check KushkuleyBalanov.finiteCWType_flag_fiber
/-- info: 'KushkuleyBalanov.finiteCWType_flag_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.finiteCWType_flag_fiber

#check KushkuleyBalanov.eulerChar_flag_fiber
/-- info: 'KushkuleyBalanov.eulerChar_flag_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.eulerChar_flag_fiber

#check KushkuleyBalanov.lemma_3_9_iff_multiplicativity
/-- info: 'KushkuleyBalanov.lemma_3_9_iff_multiplicativity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_9_iff_multiplicativity

-- KushkuleyBalanov.Chapter3.FreeComplement

#check KushkuleyBalanov.lemma_B_free_complement
/-- info: 'KushkuleyBalanov.lemma_B_free_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_free_complement

-- KushkuleyBalanov.Chapter3.GeneralPosition

#check KushkuleyBalanov.subspaceTrace

#check KushkuleyBalanov.GeneralPositionBound

#check KushkuleyBalanov.GeneralPositionInDim

#check KushkuleyBalanov.generalPositionInDim_iff_generalPositionBound
/-- info: 'KushkuleyBalanov.generalPositionInDim_iff_generalPositionBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.generalPositionInDim_iff_generalPositionBound

#check KushkuleyBalanov.GeneralPositionInDim.of_eq_dim
/-- info: 'KushkuleyBalanov.GeneralPositionInDim.of_eq_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.GeneralPositionInDim.of_eq_dim

#check KushkuleyBalanov.GeneralPositionInDim.of_embedding
/-- info: 'KushkuleyBalanov.GeneralPositionInDim.of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.GeneralPositionInDim.of_embedding

#check KushkuleyBalanov.subspaceTrace_eq_quotient_zeros
/-- info: 'KushkuleyBalanov.subspaceTrace_eq_quotient_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.subspaceTrace_eq_quotient_zeros

#check KushkuleyBalanov.lemma_B_approx_transverse
/-- info: 'KushkuleyBalanov.lemma_B_approx_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_approx_transverse

#check KushkuleyBalanov.generalPositionInDim_of_transverse
/-- info: 'KushkuleyBalanov.generalPositionInDim_of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.generalPositionInDim_of_transverse

#check KushkuleyBalanov.lemma_B_approx_in_dim_supported
/-- info: 'KushkuleyBalanov.lemma_B_approx_in_dim_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_approx_in_dim_supported

#check KushkuleyBalanov.lemma_B_approx_in_dim
/-- info: 'KushkuleyBalanov.lemma_B_approx_in_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_approx_in_dim

#check KushkuleyBalanov.lemma_B_approx
/-- info: 'KushkuleyBalanov.lemma_B_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_approx

#check KushkuleyBalanov.lemma_B
/-- info: 'KushkuleyBalanov.lemma_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B

#check KushkuleyBalanov.subspaceTrace_eq_preimage
/-- info: 'KushkuleyBalanov.subspaceTrace_eq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.subspaceTrace_eq_preimage

-- KushkuleyBalanov.Chapter3.JoinComparison

#check KushkuleyBalanov.joinFace

#check KushkuleyBalanov.joinFace_injective
/-- info: 'KushkuleyBalanov.joinFace_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.joinFace_injective

#check KushkuleyBalanov.joinFace_equivariant
/-- info: 'KushkuleyBalanov.joinFace_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.joinFace_equivariant

#check KushkuleyBalanov.nonfreeSet_subset_joinFace
/-- info: 'KushkuleyBalanov.nonfreeSet_subset_joinFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.nonfreeSet_subset_joinFace

#check KushkuleyBalanov.fixed_join_eq_range
/-- info: 'KushkuleyBalanov.fixed_join_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.fixed_join_eq_range

#check KushkuleyBalanov.existsUnique_joinFace_restriction
/-- info: 'KushkuleyBalanov.existsUnique_joinFace_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.existsUnique_joinFace_restriction

#check KushkuleyBalanov.corollary_3_7_join
/-- info: 'KushkuleyBalanov.corollary_3_7_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_7_join

-- KushkuleyBalanov.Chapter3.LinearThom

#check KushkuleyBalanov.pullback_pointCup_eq_zero
/-- info: 'KushkuleyBalanov.pullback_pointCup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.pullback_pointCup_eq_zero

#check KushkuleyBalanov.localDegree_eq_zero_of_pullback_of_eval_one
/-- info: 'KushkuleyBalanov.localDegree_eq_zero_of_pullback_of_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.localDegree_eq_zero_of_pullback_of_eval_one

#check KushkuleyBalanov.lemma_3_3_product
/-- info: 'KushkuleyBalanov.lemma_3_3_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_3_product

#check KushkuleyBalanov.lemma_3_4_product
/-- info: 'KushkuleyBalanov.lemma_3_4_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_4_product

#check KushkuleyBalanov.localDegree_eq_zero_of_chart
/-- info: 'KushkuleyBalanov.localDegree_eq_zero_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.localDegree_eq_zero_of_chart

#check KushkuleyBalanov.lemma_3_3_linear
/-- info: 'KushkuleyBalanov.lemma_3_3_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_3_linear

#check KushkuleyBalanov.lemma_3_4_linear
/-- info: 'KushkuleyBalanov.lemma_3_4_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_4_linear

#check KushkuleyBalanov.normalPairMap

#check KushkuleyBalanov.linearThom

#check KushkuleyBalanov.linearNormalFibre

#check KushkuleyBalanov.linearThom_restrict
/-- info: 'KushkuleyBalanov.linearThom_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.linearThom_restrict

#check KushkuleyBalanov.lemma_3_3_submodule
/-- info: 'KushkuleyBalanov.lemma_3_3_submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_3_submodule

#check KushkuleyBalanov.lemma_3_4_submodule
/-- info: 'KushkuleyBalanov.lemma_3_4_submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_4_submodule

-- KushkuleyBalanov.Chapter3.LocalTubeCap

#check KushkuleyBalanov.tube_mapsTo_compl
/-- info: 'KushkuleyBalanov.tube_mapsTo_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.tube_mapsTo_compl

#check KushkuleyBalanov.retractPointCapProj_orientation
/-- info: 'KushkuleyBalanov.retractPointCapProj_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.retractPointCapProj_orientation

-- KushkuleyBalanov.Chapter3.NormalDegree

#check KushkuleyBalanov.exists_normal_sphere_map_lie
/-- info: 'KushkuleyBalanov.exists_normal_sphere_map_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_normal_sphere_map_lie

#check KushkuleyBalanov.normal_degree_eq
/-- info: 'KushkuleyBalanov.normal_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.normal_degree_eq

#check KushkuleyBalanov.corollary_3_7_sign
/-- info: 'KushkuleyBalanov.corollary_3_7_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_7_sign

#check KushkuleyBalanov.corollary_3_2_b_of_two_rows
/-- info: 'KushkuleyBalanov.corollary_3_2_b_of_two_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_2_b_of_two_rows

-- KushkuleyBalanov.Chapter3.NormalDisc

#check KushkuleyBalanov.tubeNormalMap

#check KushkuleyBalanov.lemma_3_5_a_tube
/-- info: 'KushkuleyBalanov.lemma_3_5_a_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_5_a_tube

#check KushkuleyBalanov.localDegree_normalSlice_ne_zero
/-- info: 'KushkuleyBalanov.localDegree_normalSlice_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.localDegree_normalSlice_ne_zero

#check KushkuleyBalanov.lemma_3_5_b_tube
/-- info: 'KushkuleyBalanov.lemma_3_5_b_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_5_b_tube

#check KushkuleyBalanov.tubeNormalMap_eq_zero_iff
/-- info: 'KushkuleyBalanov.tubeNormalMap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.tubeNormalMap_eq_zero_iff

-- KushkuleyBalanov.Chapter3.NormalSlice

#check KushkuleyBalanov.singularCohomologyMap_compl_zero_of_localDegree_eq_zero
/-- info: 'KushkuleyBalanov.singularCohomologyMap_compl_zero_of_localDegree_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.singularCohomologyMap_compl_zero_of_localDegree_eq_zero

#check KushkuleyBalanov.normalSlice

#check KushkuleyBalanov.subsingleton_singularCohomology_normalSlice
/-- info: 'KushkuleyBalanov.subsingleton_singularCohomology_normalSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.subsingleton_singularCohomology_normalSlice

#check KushkuleyBalanov.singularCohomologyMap_eq_zero_of_localDegree_normalSlice_eq_zero
/-- info: 'KushkuleyBalanov.singularCohomologyMap_eq_zero_of_localDegree_normalSlice_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.singularCohomologyMap_eq_zero_of_localDegree_normalSlice_eq_zero

-- KushkuleyBalanov.Chapter3.Normalizer

#check KushkuleyBalanov.normalizerCosets

#check KushkuleyBalanov.relativeWeyl

#check KushkuleyBalanov.card_normalizerCosets
/-- info: 'KushkuleyBalanov.card_normalizerCosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.card_normalizerCosets

#check KushkuleyBalanov.card_relativeWeyl_mul
/-- info: 'KushkuleyBalanov.card_relativeWeyl_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.card_relativeWeyl_mul

#check KushkuleyBalanov.remark_3_1
/-- info: 'KushkuleyBalanov.remark_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_1

#check KushkuleyBalanov.card_normalizerCosets_bot
/-- info: 'KushkuleyBalanov.card_normalizerCosets_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.card_normalizerCosets_bot

#check KushkuleyBalanov.normalizerCosetMap

#check KushkuleyBalanov.normalizerCosetMap_injective
/-- info: 'KushkuleyBalanov.normalizerCosetMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.normalizerCosetMap_injective

#check KushkuleyBalanov.range_normalizerCosetMap_subset
/-- info: 'KushkuleyBalanov.range_normalizerCosetMap_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.range_normalizerCosetMap_subset

#check KushkuleyBalanov.range_normalizerCosetMap_maximalTorus
/-- info: 'KushkuleyBalanov.range_normalizerCosetMap_maximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.range_normalizerCosetMap_maximalTorus

#check KushkuleyBalanov.lemma_3_9_fixed_cosets
/-- info: 'KushkuleyBalanov.lemma_3_9_fixed_cosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_9_fixed_cosets

#check KushkuleyBalanov.remark_3_1_maximalRank
/-- info: 'KushkuleyBalanov.remark_3_1_maximalRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_1_maximalRank

-- KushkuleyBalanov.Chapter3.Product

#check KushkuleyBalanov.displacementIndices

#check KushkuleyBalanov.mem_displacementIndices
/-- info: 'KushkuleyBalanov.mem_displacementIndices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_displacementIndices

#check KushkuleyBalanov.displacement

#check KushkuleyBalanov.displacement_apply
/-- info: 'KushkuleyBalanov.displacement_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.displacement_apply

#check KushkuleyBalanov.displacementProduct

#check KushkuleyBalanov.displacementProduct_apply
/-- info: 'KushkuleyBalanov.displacementProduct_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.displacementProduct_apply

#check KushkuleyBalanov.displacementProduct_eq_zero_iff
/-- info: 'KushkuleyBalanov.displacementProduct_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.displacementProduct_eq_zero_iff

#check KushkuleyBalanov.displacementProduct_invariant
/-- info: 'KushkuleyBalanov.displacementProduct_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.displacementProduct_invariant

#check KushkuleyBalanov.lemma_3_7_orthogonal
/-- info: 'KushkuleyBalanov.lemma_3_7_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_7_orthogonal

#check KushkuleyBalanov.orthogonalSphereMap

#check KushkuleyBalanov.orthogonalSphereMulAction

#check KushkuleyBalanov.isPrincipalOrbit_orthogonalSphere_iff
/-- info: 'KushkuleyBalanov.isPrincipalOrbit_orthogonalSphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isPrincipalOrbit_orthogonalSphere_iff

#check KushkuleyBalanov.contMDiff_orthogonalSphereMap
/-- info: 'KushkuleyBalanov.contMDiff_orthogonalSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.contMDiff_orthogonalSphereMap

#check KushkuleyBalanov.lemma_3_6_orthogonal_sphere
/-- info: 'KushkuleyBalanov.lemma_3_6_orthogonal_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_6_orthogonal_sphere

#check KushkuleyBalanov.lemma_3_6_orthogonal_principal
/-- info: 'KushkuleyBalanov.lemma_3_6_orthogonal_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_6_orthogonal_principal

-- KushkuleyBalanov.Chapter3.ProductCap

#check KushkuleyBalanov.project_productCap_fundamentalClassOn
/-- info: 'KushkuleyBalanov.project_productCap_fundamentalClassOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.project_productCap_fundamentalClassOn

#check KushkuleyBalanov.lemma_3_2_product_of_point
/-- info: 'KushkuleyBalanov.lemma_3_2_product_of_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2_product_of_point

-- KushkuleyBalanov.Chapter3.RegularDimension

#check KushkuleyBalanov.isRegularPoint_comp_iff_sup_ker_eq_top
/-- info: 'KushkuleyBalanov.isRegularPoint_comp_iff_sup_ker_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isRegularPoint_comp_iff_sup_ker_eq_top

#check KushkuleyBalanov.lemma_B_dimension_single
/-- info: 'KushkuleyBalanov.lemma_B_dimension_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_dimension_single

#check KushkuleyBalanov.isRegularPoint_translate_iff
/-- info: 'KushkuleyBalanov.isRegularPoint_translate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isRegularPoint_translate_iff

#check KushkuleyBalanov.lemma_B_dimension_on
/-- info: 'KushkuleyBalanov.lemma_B_dimension_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_dimension_on

#check KushkuleyBalanov.lemma_B_dimension
/-- info: 'KushkuleyBalanov.lemma_B_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_dimension

#check KushkuleyBalanov.lemma_B_dimension_of_transverse
/-- info: 'KushkuleyBalanov.lemma_B_dimension_of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_dimension_of_transverse

#check KushkuleyBalanov.lemma_B_finite
/-- info: 'KushkuleyBalanov.lemma_B_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_finite

#check KushkuleyBalanov.lemma_B_avoidance
/-- info: 'KushkuleyBalanov.lemma_B_avoidance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_avoidance

-- KushkuleyBalanov.Chapter3.RelativePosition

#check KushkuleyBalanov.lemma_B_relative
/-- info: 'KushkuleyBalanov.lemma_B_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_relative

-- KushkuleyBalanov.Chapter3.Semifree

#check KushkuleyBalanov.exists_normal_sphere_map
/-- info: 'KushkuleyBalanov.exists_normal_sphere_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_normal_sphere_map

#check KushkuleyBalanov.normal_degree_modEq
/-- info: 'KushkuleyBalanov.normal_degree_modEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.normal_degree_modEq

#check KushkuleyBalanov.corollary_3_7_coprime
/-- info: 'KushkuleyBalanov.corollary_3_7_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_7_coprime

#check KushkuleyBalanov.corollary_3_1_free_block
/-- info: 'KushkuleyBalanov.corollary_3_1_free_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_1_free_block

#check KushkuleyBalanov.theorem_3_1_semifree
/-- info: 'KushkuleyBalanov.theorem_3_1_semifree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_3_1_semifree

-- KushkuleyBalanov.Chapter3.SphereTube

#check KushkuleyBalanov.sphereFixedSpace

#check KushkuleyBalanov.nonprincipal_iff_mem_fixed
/-- info: 'KushkuleyBalanov.nonprincipal_iff_mem_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.nonprincipal_iff_mem_fixed

#check KushkuleyBalanov.sphereFixedSpace_project
/-- info: 'KushkuleyBalanov.sphereFixedSpace_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.sphereFixedSpace_project

#check KushkuleyBalanov.sphereFixedSpace_normal
/-- info: 'KushkuleyBalanov.sphereFixedSpace_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.sphereFixedSpace_normal

#check KushkuleyBalanov.sphereTube_radius_invariant
/-- info: 'KushkuleyBalanov.sphereTube_radius_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.sphereTube_radius_invariant

#check KushkuleyBalanov.sphereTube_base_equivariant
/-- info: 'KushkuleyBalanov.sphereTube_base_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.sphereTube_base_equivariant

#check KushkuleyBalanov.sphereTube_arc_equivariant
/-- info: 'KushkuleyBalanov.sphereTube_arc_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.sphereTube_arc_equivariant

#check KushkuleyBalanov.lemma_A_orthogonal
/-- info: 'KushkuleyBalanov.lemma_A_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_A_orthogonal

#check KushkuleyBalanov.remark_3_2_orthogonal
/-- info: 'KushkuleyBalanov.remark_3_2_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_2_orthogonal

#check KushkuleyBalanov.exists_small_sphereTube
/-- info: 'KushkuleyBalanov.exists_small_sphereTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_small_sphereTube

#check KushkuleyBalanov.sphereTube_strong_deformation
/-- info: 'KushkuleyBalanov.sphereTube_strong_deformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.sphereTube_strong_deformation

-- KushkuleyBalanov.Chapter3.StratumExtension

#check KushkuleyBalanov.stratumStage

#check KushkuleyBalanov.stratumStage_invariant
/-- info: 'KushkuleyBalanov.stratumStage_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumStage_invariant

#check KushkuleyBalanov.stabilizer_eq_of_outside_stage
/-- info: 'KushkuleyBalanov.stabilizer_eq_of_outside_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stabilizer_eq_of_outside_stage

#check KushkuleyBalanov.mem_normalizer_of_outside_stage
/-- info: 'KushkuleyBalanov.mem_normalizer_of_outside_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_normalizer_of_outside_stage

#check KushkuleyBalanov.orbitTypeOf_stratumStage
/-- info: 'KushkuleyBalanov.orbitTypeOf_stratumStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitTypeOf_stratumStage

#check KushkuleyBalanov.IsStratumExtension

#check KushkuleyBalanov.IsStratumExtension.fixed
/-- info: 'KushkuleyBalanov.IsStratumExtension.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.fixed

#check KushkuleyBalanov.IsStratumExtension.unique
/-- info: 'KushkuleyBalanov.IsStratumExtension.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.unique

#check KushkuleyBalanov.isClosed_stratumStage
/-- info: 'KushkuleyBalanov.isClosed_stratumStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isClosed_stratumStage

#check KushkuleyBalanov.existsUnique_stratumExtension
/-- info: 'KushkuleyBalanov.existsUnique_stratumExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.existsUnique_stratumExtension

#check KushkuleyBalanov.partialMapTrace

#check KushkuleyBalanov.newFixedTrace

#check KushkuleyBalanov.IsStratumExtension.trace_inter_old
/-- info: 'KushkuleyBalanov.IsStratumExtension.trace_inter_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.trace_inter_old

#check KushkuleyBalanov.IsStratumExtension.trace_sdiff_old
/-- info: 'KushkuleyBalanov.IsStratumExtension.trace_sdiff_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.trace_sdiff_old

#check KushkuleyBalanov.IsStratumExtension.zeroSet_eq
/-- info: 'KushkuleyBalanov.IsStratumExtension.zeroSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.zeroSet_eq

#check KushkuleyBalanov.fixedOrbitInclusion

#check KushkuleyBalanov.IsStratumExtension.bijOn_newTrace
/-- info: 'KushkuleyBalanov.IsStratumExtension.bijOn_newTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.bijOn_newTrace

#check KushkuleyBalanov.IsStratumExtension.finite_newTrace
/-- info: 'KushkuleyBalanov.IsStratumExtension.finite_newTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.finite_newTrace

#check KushkuleyBalanov.IsStratumExtension.ncard_orbits
/-- info: 'KushkuleyBalanov.IsStratumExtension.ncard_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.ncard_orbits

#check KushkuleyBalanov.stratumStage_inter_eq
/-- info: 'KushkuleyBalanov.stratumStage_inter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumStage_inter_eq

#check KushkuleyBalanov.IsStratumExtension.existsUnique_next
/-- info: 'KushkuleyBalanov.IsStratumExtension.existsUnique_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.existsUnique_next

#check KushkuleyBalanov.IsStratumExtension.comm
/-- info: 'KushkuleyBalanov.IsStratumExtension.comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsStratumExtension.comm

#check KushkuleyBalanov.HasFiniteTraceSteps

#check KushkuleyBalanov.exists_extension_of_finiteTraceSteps
/-- info: 'KushkuleyBalanov.exists_extension_of_finiteTraceSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_extension_of_finiteTraceSteps

#check KushkuleyBalanov.stratumStage_cylinderDataSet
/-- info: 'KushkuleyBalanov.stratumStage_cylinderDataSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumStage_cylinderDataSet

#check KushkuleyBalanov.StratumStageFrom.cylinder
/-- info: 'KushkuleyBalanov.StratumStageFrom.cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.StratumStageFrom.cylinder

#check KushkuleyBalanov.lemma_3_8_cylinder_of_finiteTraceSteps
/-- info: 'KushkuleyBalanov.lemma_3_8_cylinder_of_finiteTraceSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_cylinder_of_finiteTraceSteps

-- KushkuleyBalanov.Chapter3.StratumProduct

#check KushkuleyBalanov.orthogonalLinearRep

#check KushkuleyBalanov.orthogonalFixed

#check KushkuleyBalanov.orthogonalFixedSphere

#check KushkuleyBalanov.orthogonalFixedSphereHomeomorph

#check KushkuleyBalanov.outsideSubgroupIndices

#check KushkuleyBalanov.mem_outsideSubgroupIndices
/-- info: 'KushkuleyBalanov.mem_outsideSubgroupIndices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_outsideSubgroupIndices

#check KushkuleyBalanov.stratumProduct

#check KushkuleyBalanov.stratumProduct_apply
/-- info: 'KushkuleyBalanov.stratumProduct_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumProduct_apply

#check KushkuleyBalanov.stratumProduct_nonneg
/-- info: 'KushkuleyBalanov.stratumProduct_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumProduct_nonneg

#check KushkuleyBalanov.continuous_stratumProduct
/-- info: 'KushkuleyBalanov.continuous_stratumProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.continuous_stratumProduct

#check KushkuleyBalanov.stratumProduct_eq_zero_iff
/-- info: 'KushkuleyBalanov.stratumProduct_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumProduct_eq_zero_iff

#check KushkuleyBalanov.stratumProduct_invariant
/-- info: 'KushkuleyBalanov.stratumProduct_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumProduct_invariant

#check KushkuleyBalanov.stratumProduct_weyl_invariant
/-- info: 'KushkuleyBalanov.stratumProduct_weyl_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumProduct_weyl_invariant

#check KushkuleyBalanov.stratumProduct_weyl_free
/-- info: 'KushkuleyBalanov.stratumProduct_weyl_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumProduct_weyl_free

#check KushkuleyBalanov.contMDiff_stratumProduct
/-- info: 'KushkuleyBalanov.contMDiff_stratumProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.contMDiff_stratumProduct

#check KushkuleyBalanov.stratumProduct_regular
/-- info: 'KushkuleyBalanov.stratumProduct_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.stratumProduct_regular

#check KushkuleyBalanov.remark_3_3_orthogonal_sphere
/-- info: 'KushkuleyBalanov.remark_3_3_orthogonal_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_3_orthogonal_sphere

#check KushkuleyBalanov.exists_stratumProduct_neighborhood
/-- info: 'KushkuleyBalanov.exists_stratumProduct_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_stratumProduct_neighborhood

-- KushkuleyBalanov.Chapter3.ThomBundle

#check KushkuleyBalanov.NormalFirstAt

#check KushkuleyBalanov.lemma_3_2_bundle
/-- info: 'KushkuleyBalanov.lemma_3_2_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2_bundle

-- KushkuleyBalanov.Chapter3.ThomProduct

#check KushkuleyBalanov.normalFirstOrientation

#check KushkuleyBalanov.normalFirstOrientation_pairing
/-- info: 'KushkuleyBalanov.normalFirstOrientation_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.normalFirstOrientation_pairing

#check KushkuleyBalanov.lemma_3_2_product
/-- info: 'KushkuleyBalanov.lemma_3_2_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2_product

-- KushkuleyBalanov.Chapter3.ThomTube

#check KushkuleyBalanov.project_retractCap_fundamentalClassOn
/-- info: 'KushkuleyBalanov.project_retractCap_fundamentalClassOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.project_retractCap_fundamentalClassOn

#check KushkuleyBalanov.IsTubeThomClassAt

#check KushkuleyBalanov.lemma_3_2_project
/-- info: 'KushkuleyBalanov.lemma_3_2_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2_project

#check KushkuleyBalanov.lemma_3_2
/-- info: 'KushkuleyBalanov.lemma_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2

-- KushkuleyBalanov.Chapter3.Torus

#check KushkuleyBalanov.proposition_3_1_a
/-- info: 'KushkuleyBalanov.proposition_3_1_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.proposition_3_1_a

#check KushkuleyBalanov.eq_of_eventually_modEq_orbitModulus
/-- info: 'KushkuleyBalanov.eq_of_eventually_modEq_orbitModulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.eq_of_eventually_modEq_orbitModulus

#check KushkuleyBalanov.degree_eq_of_dense_pGroup_chain
/-- info: 'KushkuleyBalanov.degree_eq_of_dense_pGroup_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degree_eq_of_dense_pGroup_chain

#check KushkuleyBalanov.corollary_3_3_a_of_connectivity
/-- info: 'KushkuleyBalanov.corollary_3_3_a_of_connectivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_3_a_of_connectivity

#check KushkuleyBalanov.corollary_3_3_a_of_dim
/-- info: 'KushkuleyBalanov.corollary_3_3_a_of_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_3_a_of_dim

#check KushkuleyBalanov.corollary_3_5_of_no_maximalRank
/-- info: 'KushkuleyBalanov.corollary_3_5_of_no_maximalRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_3_5_of_no_maximalRank

-- KushkuleyBalanov.Chapter3.TubeCap

#check KushkuleyBalanov.tubeCap_compl_subset
/-- info: 'KushkuleyBalanov.tubeCap_compl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.tubeCap_compl_subset

#check KushkuleyBalanov.tubeSection

#check KushkuleyBalanov.lemma_3_2_tube
/-- info: 'KushkuleyBalanov.lemma_3_2_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2_tube

#check KushkuleyBalanov.outside_tube
/-- info: 'KushkuleyBalanov.outside_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.outside_tube

#check KushkuleyBalanov.lemma_3_2_closed_tube
/-- info: 'KushkuleyBalanov.lemma_3_2_closed_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_2_closed_tube

-- KushkuleyBalanov.Chapter3.TubeDimension

#check KushkuleyBalanov.lemma_B_approx_dimH
/-- info: 'KushkuleyBalanov.lemma_B_approx_dimH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_approx_dimH

#check KushkuleyBalanov.remark_3_2_dimension_orthogonal
/-- info: 'KushkuleyBalanov.remark_3_2_dimension_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_2_dimension_orthogonal

#check KushkuleyBalanov.lemma_B_sphereTube
/-- info: 'KushkuleyBalanov.lemma_B_sphereTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_B_sphereTube

module

import TopComb.Cech.SmithGysinRationalPair
import TopComb.Cech.SmithDiskLadder
import TopComb.Cech.SmithCohomologyLadder
import TopComb.Cech.SmithCohomologyDisk
import TopComb.Cech.CircleSphereStationary
import TopComb.Cech.BorelFormulaStationary

/-! # Axiom audit of the library: remarks on Smith sequences and Borel's formula

Prints the results of the modules `SmithGysinRationalPair`, `SmithDiskLadder`,
`SmithCohomologyLadder`, `SmithCohomologyDisk`, `CircleSphereStationary` and
`BorelFormulaStationary` of `TopComb.Cech` (Bredon, *Introduction to Compact Transformation
Groups*, Sections III.5, III.7 and III.10) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SmithRemarks.lean`. -/

#check TopComb.Cech.smul_orbitCylAug_union_subset
/-- info: 'TopComb.Cech.smul_orbitCylAug_union_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_orbitCylAug_union_subset

#check TopComb.Cech.orbitCylRootsHomeomorph_mkCyl
/-- info: 'TopComb.Cech.orbitCylRootsHomeomorph_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylRootsHomeomorph_mkCyl

#check TopComb.Cech.orbitCylRootsHomeomorph_mkBase
/-- info: 'TopComb.Cech.orbitCylRootsHomeomorph_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylRootsHomeomorph_mkBase

#check TopComb.Cech.preimage_orbitCylRootsHomeomorph_orbitCylOver
/-- info: 'TopComb.Cech.preimage_orbitCylRootsHomeomorph_orbitCylOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_orbitCylRootsHomeomorph_orbitCylOver

#check TopComb.Cech.preimage_orbitCylRootsHomeomorph_union
/-- info: 'TopComb.Cech.preimage_orbitCylRootsHomeomorph_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_orbitCylRootsHomeomorph_union

#check TopComb.Cech.rootsCylPairCohomologyMap
/-- info: 'TopComb.Cech.rootsCylPairCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsCylPairCohomologyMap

#check TopComb.Cech.bijective_rootsCylPairCohomologyMap
/-- info: 'TopComb.Cech.bijective_rootsCylPairCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_rootsCylPairCohomologyMap

#check TopComb.Cech.rootsAugPairIso
/-- info: 'TopComb.Cech.rootsAugPairIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsAugPairIso

#check TopComb.Cech.rationalPairIso
/-- info: 'TopComb.Cech.rationalPairIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rationalPairIso

#check TopComb.Cech.subsingleton_orbitCylAug_union_of_rational
/-- info: 'TopComb.Cech.subsingleton_orbitCylAug_union_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_orbitCylAug_union_of_rational

#check TopComb.Smith.smithChainInclusion
/-- info: 'TopComb.Smith.smithChainInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithChainInclusion

#check TopComb.Smith.smithChainInclusion_comp_smithInclusion
/-- info: 'TopComb.Smith.smithChainInclusion_comp_smithInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithChainInclusion_comp_smithInclusion

#check TopComb.Smith.smithLadderInclusion
/-- info: 'TopComb.Smith.smithLadderInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithLadderInclusion

#check TopComb.Smith.smithLadderPow
/-- info: 'TopComb.Smith.smithLadderPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithLadderPow

#check TopComb.Smith.smithLadderInclusion_τ₁_fst
/-- info: 'TopComb.Smith.smithLadderInclusion_τ₁_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithLadderInclusion_τ₁_fst

#check TopComb.Smith.smithLadderInclusion_τ₁_snd
/-- info: 'TopComb.Smith.smithLadderInclusion_τ₁_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithLadderInclusion_τ₁_snd

#check TopComb.Smith.smithLadderPow_τ₁_fst
/-- info: 'TopComb.Smith.smithLadderPow_τ₁_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithLadderPow_τ₁_fst

#check TopComb.Smith.smithLadderPow_τ₁_snd
/-- info: 'TopComb.Smith.smithLadderPow_τ₁_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithLadderPow_τ₁_snd

#check TopComb.Smith.smithConnecting_shortComplexMap
/-- info: 'TopComb.Smith.smithConnecting_shortComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithConnecting_shortComplexMap

#check TopComb.Smith.smithConnecting_smithChainInclusion
/-- info: 'TopComb.Smith.smithConnecting_smithChainInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithConnecting_smithChainInclusion

#check TopComb.Smith.smithConnecting_smithPowMap
/-- info: 'TopComb.Smith.smithConnecting_smithPowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithConnecting_smithPowMap

#check TopComb.Smith.smithDiskChainEquiv_comparison
/-- info: 'TopComb.Smith.smithDiskChainEquiv_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskChainEquiv_comparison

#check TopComb.Smith.smithDiskChainEquiv_smithPowMap
/-- info: 'TopComb.Smith.smithDiskChainEquiv_smithPowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskChainEquiv_smithPowMap

#check TopComb.Smith.smithDiskChainEquiv_smithChainInclusion
/-- info: 'TopComb.Smith.smithDiskChainEquiv_smithChainInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskChainEquiv_smithChainInclusion

#check TopComb.Smith.homologyMap_eqToIso_hom
/-- info: 'TopComb.Smith.homologyMap_eqToIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_eqToIso_hom

#check TopComb.Smith.smithDiskEquiv_eq_of_lt
/-- info: 'TopComb.Smith.smithDiskEquiv_eq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskEquiv_eq_of_lt

#check TopComb.Smith.smithDiskEquiv_eq_of_even
/-- info: 'TopComb.Smith.smithDiskEquiv_eq_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskEquiv_eq_of_even

#check TopComb.Smith.even_sub_of_isModHomologyDisk_fixed
/-- info: 'TopComb.Smith.even_sub_of_isModHomologyDisk_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.even_sub_of_isModHomologyDisk_fixed

#check TopComb.Smith.smithDiskEquiv_eq
/-- info: 'TopComb.Smith.smithDiskEquiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithDiskEquiv_eq

#check TopComb.Smith.smithCohomologyConnecting_shortComplexMap
/-- info: 'TopComb.Smith.smithCohomologyConnecting_shortComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyConnecting_shortComplexMap

#check TopComb.Smith.smithPowMap_comp_smithInclusion
/-- info: 'TopComb.Smith.smithPowMap_comp_smithInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithPowMap_comp_smithInclusion

#check TopComb.Smith.fixedChainComplexMap_comp_tauPow
/-- info: 'TopComb.Smith.fixedChainComplexMap_comp_tauPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedChainComplexMap_comp_tauPow

#check TopComb.Smith.smithChainInclusion_naturality
/-- info: 'TopComb.Smith.smithChainInclusion_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithChainInclusion_naturality

#check TopComb.Smith.smithPowMap_naturality
/-- info: 'TopComb.Smith.smithPowMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithPowMap_naturality

#check TopComb.Smith.relChainComplexTauPow_naturality
/-- info: 'TopComb.Smith.relChainComplexTauPow_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexTauPow_naturality

#check TopComb.Cech.smithRestrictionDiagram
/-- info: 'TopComb.Cech.smithRestrictionDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithRestrictionDiagram

#check TopComb.Cech.smithPowDiagram
/-- info: 'TopComb.Cech.smithPowDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithPowDiagram

#check TopComb.Cech.tauPowDiagram
/-- info: 'TopComb.Cech.tauPowDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tauPowDiagram

#check TopComb.Cech.smithCohomologyRestriction
/-- info: 'TopComb.Cech.smithCohomologyRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyRestriction

#check TopComb.Cech.smithCohomologyPow
/-- info: 'TopComb.Cech.smithCohomologyPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyPow

#check TopComb.Cech.cohomologyTauPow
/-- info: 'TopComb.Cech.cohomologyTauPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyTauPow

#check TopComb.Cech.smithCohomologyRestriction_refl
/-- info: 'TopComb.Cech.smithCohomologyRestriction_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyRestriction_refl

#check TopComb.Cech.prodDiagramMap
/-- info: 'TopComb.Cech.prodDiagramMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagramMap

#check TopComb.Cech.colimMap_comp_eq_of_comp_eq
/-- info: 'TopComb.Cech.colimMap_comp_eq_of_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimMap_comp_eq_of_comp_eq

#check TopComb.Cech.colimitProdIso_hom_naturality
/-- info: 'TopComb.Cech.colimitProdIso_hom_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitProdIso_hom_naturality

#check TopComb.Cech.colimitProdIso_inv_naturality
/-- info: 'TopComb.Cech.colimitProdIso_inv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitProdIso_inv_naturality

#check TopComb.Cech.smithCohomologyFixedInclusion_colimMap
/-- info: 'TopComb.Cech.smithCohomologyFixedInclusion_colimMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedInclusion_colimMap

#check TopComb.Cech.smithCohomologyFixedConnecting_colimMap
/-- info: 'TopComb.Cech.smithCohomologyFixedConnecting_colimMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyFixedConnecting_colimMap

#check TopComb.Cech.smithLadder_restriction
/-- info: 'TopComb.Cech.smithLadder_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithLadder_restriction

#check TopComb.Cech.smithLadder_pow
/-- info: 'TopComb.Cech.smithLadder_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithLadder_pow

#check TopComb.Cech.smithFixedChain
/-- info: 'TopComb.Cech.smithFixedChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithFixedChain

#check TopComb.Cech.injective_smithFixedChain
/-- info: 'TopComb.Cech.injective_smithFixedChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithFixedChain

#check TopComb.Cech.smithFixedChain_ladder
/-- info: 'TopComb.Cech.smithFixedChain_ladder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithFixedChain_ladder

#check TopComb.Cech.smithCohomologyRestriction_smithInclusionFst
/-- info: 'TopComb.Cech.smithCohomologyRestriction_smithInclusionFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyRestriction_smithInclusionFst

#check TopComb.Cech.IsModCohomologyDisk.subsingleton_cohomology_of_ne
/-- info: 'TopComb.Cech.IsModCohomologyDisk.subsingleton_cohomology_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.subsingleton_cohomology_of_ne

#check TopComb.Cech.IsModCohomologyDisk.nonempty_linearEquiv
/-- info: 'TopComb.Cech.IsModCohomologyDisk.nonempty_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.nonempty_linearEquiv

#check TopComb.Cech.bijective_smithInclusionFst_of_isModCohomologyDisk
/-- info: 'TopComb.Cech.bijective_smithInclusionFst_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smithInclusionFst_of_isModCohomologyDisk

#check TopComb.Cech.bijective_smithFixedChain_of_isModCohomologyDisk
/-- info: 'TopComb.Cech.bijective_smithFixedChain_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smithFixedChain_of_isModCohomologyDisk

#check TopComb.Cech.smithDiskCohomologyEquiv
/-- info: 'TopComb.Cech.smithDiskCohomologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithDiskCohomologyEquiv

#check TopComb.Cech.smithDiskCohomologyEquiv_apply_eq_iff
/-- info: 'TopComb.Cech.smithDiskCohomologyEquiv_apply_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithDiskCohomologyEquiv_apply_eq_iff

#check TopComb.Cech.smithDiskCohomologyEquiv_eq
/-- info: 'TopComb.Cech.smithDiskCohomologyEquiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithDiskCohomologyEquiv_eq

#check TopComb.Cech.bijective_restriction_fixedPoints_of_isModCohomologyDisk
/-- info: 'TopComb.Cech.bijective_restriction_fixedPoints_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restriction_fixedPoints_of_isModCohomologyDisk

#check TopComb.Cech.bijective_mvToProd_of_inter_subset
/-- info: 'TopComb.Cech.bijective_mvToProd_of_inter_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_mvToProd_of_inter_subset

#check TopComb.Cech.rankENat_cohomology_eq_sum_of_inter_subset
/-- info: 'TopComb.Cech.rankENat_cohomology_eq_sum_of_inter_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_eq_sum_of_inter_subset

#check TopComb.Cech.tsum_ite_add_two_mul_eq
/-- info: 'TopComb.Cech.tsum_ite_add_two_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_ite_add_two_mul_eq

#check TopComb.Cech.sum_range_ite_odd_sub_lt
/-- info: 'TopComb.Cech.sum_range_ite_odd_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sum_range_ite_odd_sub_lt

#check TopComb.Cech.eq_ite_of_shiftRank_le
/-- info: 'TopComb.Cech.eq_ite_of_shiftRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_ite_of_shiftRank_le

#check TopComb.Cech.rankENat_orbit_fixed_of_sphere
/-- info: 'TopComb.Cech.rankENat_orbit_fixed_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_orbit_fixed_of_sphere

#check TopComb.Cech.rankENat_orbit_fixed_of_sphere_range
/-- info: 'TopComb.Cech.rankENat_orbit_fixed_of_sphere_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_orbit_fixed_of_sphere_range

#check TopComb.Cech.exists_torusCircle_fixedPoints_eq
/-- info: 'TopComb.Cech.exists_torusCircle_fixedPoints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_torusCircle_fixedPoints_eq

#check TopComb.Cech.fixedPoints_torus_subset
/-- info: 'TopComb.Cech.fixedPoints_torus_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_torus_subset

#check TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori_of_notMem
/-- info: 'TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_mem_fixedPoints_codimOneSubtori_of_notMem

#check TopComb.Cech.mem_fixedPoints_of_orbitMk_mem_image
/-- info: 'TopComb.Cech.mem_fixedPoints_of_orbitMk_mem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_fixedPoints_of_orbitMk_mem_image

#check TopComb.Cech.image_fixedPoints_inter_subset
/-- info: 'TopComb.Cech.image_fixedPoints_inter_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_fixedPoints_inter_subset

#check TopComb.Cech.fixedPoints_torus_quotient_eq_union
/-- info: 'TopComb.Cech.fixedPoints_torus_quotient_eq_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_torus_quotient_eq_union

#check TopComb.Cech.finite_codimOneSubtori_ne
/-- info: 'TopComb.Cech.finite_codimOneSubtori_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_codimOneSubtori_ne

#check TopComb.Cech.rankENat_orbit_fixedPoints_stationary
/-- info: 'TopComb.Cech.rankENat_orbit_fixedPoints_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_orbit_fixedPoints_stationary

#check TopComb.Cech.rankENat_fixedPoints_torus_quotient_stationary
/-- info: 'TopComb.Cech.rankENat_fixedPoints_torus_quotient_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_fixedPoints_torus_quotient_stationary

#check TopComb.Cech.borel_formula_stationary
/-- info: 'TopComb.Cech.borel_formula_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.borel_formula_stationary

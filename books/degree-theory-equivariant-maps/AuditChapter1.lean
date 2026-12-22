import KushkuleyBalanov.Chapter1.Actions
import KushkuleyBalanov.Chapter1.Ball
import KushkuleyBalanov.Chapter1.Borsuk
import KushkuleyBalanov.Chapter1.Degree
import KushkuleyBalanov.Chapter1.Dimension
import KushkuleyBalanov.Chapter1.DomainDimension
import KushkuleyBalanov.Chapter1.Extendability
import KushkuleyBalanov.Chapter1.Filtration
import KushkuleyBalanov.Chapter1.FixedExtension
import KushkuleyBalanov.Chapter1.Free
import KushkuleyBalanov.Chapter1.FreeOrbitDimension
import KushkuleyBalanov.Chapter1.FundamentalDomain
import KushkuleyBalanov.Chapter1.Gleason
import KushkuleyBalanov.Chapter1.Homotopy
import KushkuleyBalanov.Chapter1.HomotopyExtension
import KushkuleyBalanov.Chapter1.InvariantManifold
import KushkuleyBalanov.Chapter1.InvariantStrata
import KushkuleyBalanov.Chapter1.IteratedDomains
import KushkuleyBalanov.Chapter1.Jaworowski
import KushkuleyBalanov.Chapter1.Join
import KushkuleyBalanov.Chapter1.Kuratowski
import KushkuleyBalanov.Chapter1.MetricFrontier
import KushkuleyBalanov.Chapter1.Morita
import KushkuleyBalanov.Chapter1.Neighborhood
import KushkuleyBalanov.Chapter1.RegularCut
import KushkuleyBalanov.Chapter1.Section2
import KushkuleyBalanov.Chapter1.Section3
import KushkuleyBalanov.Chapter1.SmallFrontier
import KushkuleyBalanov.Chapter1.Sphere
import KushkuleyBalanov.Chapter1.SphereUnion
import KushkuleyBalanov.Chapter1.TopologicalSphere

/-! # Kushkuley and Balanov, Chapter 1. Statements and transitive axioms -/

-- KushkuleyBalanov.Chapter1.Actions

#check KushkuleyBalanov.IsFreeAction

#check KushkuleyBalanov.IsSemifreeAction

#check KushkuleyBalanov.IsEffectiveAction

#check KushkuleyBalanov.fixedSet

#check KushkuleyBalanov.isotropyStratum

#check KushkuleyBalanov.higherIsotropy

#check KushkuleyBalanov.orbitStratum

#check KushkuleyBalanov.WeylGroup

#check KushkuleyBalanov.fixedSet_eq_fixedPoints
/-- info: 'KushkuleyBalanov.fixedSet_eq_fixedPoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.fixedSet_eq_fixedPoints

#check KushkuleyBalanov.isotropyStratum_eq_diff
/-- info: 'KushkuleyBalanov.isotropyStratum_eq_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isotropyStratum_eq_diff

#check KushkuleyBalanov.isFreeAction_iff
/-- info: 'KushkuleyBalanov.isFreeAction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isFreeAction_iff

#check KushkuleyBalanov.lemma_1_1_of_slices
/-- info: 'KushkuleyBalanov.lemma_1_1_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_1_of_slices

#check KushkuleyBalanov.lemma_1_1_finite_orbits
/-- info: 'KushkuleyBalanov.lemma_1_1_finite_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_1_finite_orbits

#check KushkuleyBalanov.lemma_1_2
/-- info: 'KushkuleyBalanov.lemma_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_2

-- KushkuleyBalanov.Chapter1.Ball

#check KushkuleyBalanov.corollary_1_4_smooth
/-- info: 'KushkuleyBalanov.corollary_1_4_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_4_smooth

#check KushkuleyBalanov.corollary_1_5
/-- info: 'KushkuleyBalanov.corollary_1_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_5

-- KushkuleyBalanov.Chapter1.Borsuk

#check KushkuleyBalanov.theorem_1_2_local
/-- info: 'KushkuleyBalanov.theorem_1_2_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_2_local

#check KushkuleyBalanov.theorem_1_2
/-- info: 'KushkuleyBalanov.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_2

-- KushkuleyBalanov.Chapter1.Degree

#check KushkuleyBalanov.fundamentalClassAround

#check KushkuleyBalanov.HasDegreeOver

#check KushkuleyBalanov.hasDegreeOver_iff
/-- info: 'KushkuleyBalanov.hasDegreeOver_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.hasDegreeOver_iff

#check KushkuleyBalanov.hasDegreeOver_degree
/-- info: 'KushkuleyBalanov.hasDegreeOver_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.hasDegreeOver_degree

#check KushkuleyBalanov.isLocallyConstant_localDegree_on
/-- info: 'KushkuleyBalanov.isLocallyConstant_localDegree_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isLocallyConstant_localDegree_on

#check KushkuleyBalanov.existsUnique_hasDegreeOver
/-- info: 'KushkuleyBalanov.existsUnique_hasDegreeOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.existsUnique_hasDegreeOver

#check KushkuleyBalanov.degreeOver

#check KushkuleyBalanov.degreeOver_eq_iff
/-- info: 'KushkuleyBalanov.degreeOver_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degreeOver_eq_iff

#check KushkuleyBalanov.degreeOver_eq_degree
/-- info: 'KushkuleyBalanov.degreeOver_eq_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.degreeOver_eq_degree

#check KushkuleyBalanov.degreeZero

#check KushkuleyBalanov.exists_inducedBoundaryOrientation
/-- info: 'KushkuleyBalanov.exists_inducedBoundaryOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_inducedBoundaryOrientation

#check KushkuleyBalanov.lemma_1_9
/-- info: 'KushkuleyBalanov.lemma_1_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_9

#check KushkuleyBalanov.lemma_1_10_local
/-- info: 'KushkuleyBalanov.lemma_1_10_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_10_local

#check KushkuleyBalanov.lemma_1_10
/-- info: 'KushkuleyBalanov.lemma_1_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_10

#check KushkuleyBalanov.lemma_1_10_sum
/-- info: 'KushkuleyBalanov.lemma_1_10_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_10_sum

#check KushkuleyBalanov.lemma_1_11
/-- info: 'KushkuleyBalanov.lemma_1_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_11

#check KushkuleyBalanov.lemma_1_12
/-- info: 'KushkuleyBalanov.lemma_1_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_12

#check KushkuleyBalanov.remark_1_1_a
/-- info: 'KushkuleyBalanov.remark_1_1_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_1_1_a

#check KushkuleyBalanov.remark_1_1_b
/-- info: 'KushkuleyBalanov.remark_1_1_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_1_1_b

#check KushkuleyBalanov.lemma_1_13_fundamentalClass
/-- info: 'KushkuleyBalanov.lemma_1_13_fundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_13_fundamentalClass

#check KushkuleyBalanov.lemma_1_13
/-- info: 'KushkuleyBalanov.lemma_1_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_13

#check KushkuleyBalanov.lemma_1_13_cylinder
/-- info: 'KushkuleyBalanov.lemma_1_13_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_13_cylinder

-- KushkuleyBalanov.Chapter1.Dimension

#check KushkuleyBalanov.IsRetraction

#check KushkuleyBalanov.IsRetract

#check KushkuleyBalanov.IsNeighborhoodRetract

#check KushkuleyBalanov.IsAR

#check KushkuleyBalanov.IsANR

#check KushkuleyBalanov.IsAR.isANR
/-- info: 'KushkuleyBalanov.IsAR.isANR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsAR.isANR

#check KushkuleyBalanov.IsAR.isRetract
/-- info: 'KushkuleyBalanov.IsAR.isRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsAR.isRetract

#check KushkuleyBalanov.IsANR.isNeighborhoodRetract
/-- info: 'KushkuleyBalanov.IsANR.isNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsANR.isNeighborhoodRetract

#check KushkuleyBalanov.IsENR

#check KushkuleyBalanov.isENR_iff
/-- info: 'KushkuleyBalanov.isENR_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isENR_iff

#check KushkuleyBalanov.IsENR.isANR
/-- info: 'KushkuleyBalanov.IsENR.isANR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsENR.isANR

#check KushkuleyBalanov.IsENR.locallyContractibleSpace
/-- info: 'KushkuleyBalanov.IsENR.locallyContractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsENR.locallyContractibleSpace

#check KushkuleyBalanov.IsGRetract

#check KushkuleyBalanov.IsGENR

#check KushkuleyBalanov.IsGENR.isENR
/-- info: 'KushkuleyBalanov.IsGENR.isENR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsGENR.isENR

#check KushkuleyBalanov.IsContractible

#check KushkuleyBalanov.IsLocallyContractible

#check KushkuleyBalanov.IsKConnected

#check KushkuleyBalanov.IsLocallyKConnected

#check KushkuleyBalanov.isLocallyKConnected_of_locallyContractibleSpace
/-- info: 'KushkuleyBalanov.isLocallyKConnected_of_locallyContractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isLocallyKConnected_of_locallyContractibleSpace

#check KushkuleyBalanov.lemma_1_4
/-- info: 'KushkuleyBalanov.lemma_1_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_4

#check KushkuleyBalanov.lemma_1_5_finite
/-- info: 'KushkuleyBalanov.lemma_1_5_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_finite

#check KushkuleyBalanov.lemma_1_7
/-- info: 'KushkuleyBalanov.lemma_1_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_7

#check KushkuleyBalanov.lemma_1_8
/-- info: 'KushkuleyBalanov.lemma_1_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_8

-- KushkuleyBalanov.Chapter1.DomainDimension

#check KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_lt_of_add
/-- info: 'KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_lt_of_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_lt_of_add

#check KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_lt_of_locallyEuclidean
/-- info: 'KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_lt_of_locallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_lt_of_locallyEuclidean

#check KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_manifold
/-- info: 'KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsFundamentalDomain.saturation_remainder_manifold

#check KushkuleyBalanov.IsFundamentalDomain.isOpen_of_finite
/-- info: 'KushkuleyBalanov.IsFundamentalDomain.isOpen_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsFundamentalDomain.isOpen_of_finite

#check KushkuleyBalanov.theorem_1_1_finite
/-- info: 'KushkuleyBalanov.theorem_1_1_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_1_finite

-- KushkuleyBalanov.Chapter1.Extendability

#check KushkuleyBalanov.ExtendsMapsAndHomotopies

#check KushkuleyBalanov.ExtendsMapsAndHomotopies.exists_extension
/-- info: 'KushkuleyBalanov.ExtendsMapsAndHomotopies.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.ExtendsMapsAndHomotopies.exists_extension

#check KushkuleyBalanov.corollary_1_6_of_fixed_dimension
/-- info: 'KushkuleyBalanov.corollary_1_6_of_fixed_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_6_of_fixed_dimension

#check KushkuleyBalanov.corollary_1_6_finite
/-- info: 'KushkuleyBalanov.corollary_1_6_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_6_finite

-- KushkuleyBalanov.Chapter1.Filtration

#check KushkuleyBalanov.IsDomainFiltration

#check KushkuleyBalanov.ExtendsOverDomains

#check KushkuleyBalanov.IsDomainFiltration.cylinder
/-- info: 'KushkuleyBalanov.IsDomainFiltration.cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsDomainFiltration.cylinder

#check KushkuleyBalanov.exists_domainFiltration
/-- info: 'KushkuleyBalanov.exists_domainFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_domainFiltration

#check KushkuleyBalanov.proposition_1_1
/-- info: 'KushkuleyBalanov.proposition_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.proposition_1_1

#check KushkuleyBalanov.proposition_1_1_homotopy
/-- info: 'KushkuleyBalanov.proposition_1_1_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.proposition_1_1_homotopy

-- KushkuleyBalanov.Chapter1.FixedExtension

#check KushkuleyBalanov.exists_extension_near_fixed
/-- info: 'KushkuleyBalanov.exists_extension_near_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_extension_near_fixed

#check KushkuleyBalanov.exists_extension_on_union_fixed
/-- info: 'KushkuleyBalanov.exists_extension_on_union_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_extension_on_union_fixed

#check KushkuleyBalanov.exists_extension_fixed
/-- info: 'KushkuleyBalanov.exists_extension_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_extension_fixed

#check KushkuleyBalanov.exists_equivariant_map_of_fixed
/-- info: 'KushkuleyBalanov.exists_equivariant_map_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_equivariant_map_of_fixed

#check KushkuleyBalanov.compactSpace_fixedSubMulAction
/-- info: 'KushkuleyBalanov.compactSpace_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.compactSpace_fixedSubMulAction

-- KushkuleyBalanov.Chapter1.Free

#check KushkuleyBalanov.lemma_1_17
/-- info: 'KushkuleyBalanov.lemma_1_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_17

#check KushkuleyBalanov.hasCoveringDimLE_free_image
/-- info: 'KushkuleyBalanov.hasCoveringDimLE_free_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.hasCoveringDimLE_free_image

#check KushkuleyBalanov.lemma_1_17_of_dim
/-- info: 'KushkuleyBalanov.lemma_1_17_of_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_17_of_dim

-- KushkuleyBalanov.Chapter1.FreeOrbitDimension

#check KushkuleyBalanov.lemma_1_5_eq_prod
/-- info: 'KushkuleyBalanov.lemma_1_5_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_eq_prod

#check KushkuleyBalanov.lemma_1_5_eq_prod_euclidean
/-- info: 'KushkuleyBalanov.lemma_1_5_eq_prod_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_eq_prod_euclidean

#check KushkuleyBalanov.lemma_1_5_le
/-- info: 'KushkuleyBalanov.lemma_1_5_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_le

#check KushkuleyBalanov.lemma_1_5_of_locallyEuclidean
/-- info: 'KushkuleyBalanov.lemma_1_5_of_locallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_locallyEuclidean

#check KushkuleyBalanov.lemma_1_5_of_locallyClosed_cover
/-- info: 'KushkuleyBalanov.lemma_1_5_of_locallyClosed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_locallyClosed_cover

#check KushkuleyBalanov.lemma_1_5_of_isEmbedding
/-- info: 'KushkuleyBalanov.lemma_1_5_of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_isEmbedding

#check KushkuleyBalanov.lemma_1_5_of_dim_one
/-- info: 'KushkuleyBalanov.lemma_1_5_of_dim_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_dim_one

-- KushkuleyBalanov.Chapter1.FundamentalDomain

#check KushkuleyBalanov.exists_section_of_dim
/-- info: 'KushkuleyBalanov.exists_section_of_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_section_of_dim

#check KushkuleyBalanov.IsFundamentalDomain

#check KushkuleyBalanov.IsFundamentalDomain.dimension
/-- info: 'KushkuleyBalanov.IsFundamentalDomain.dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsFundamentalDomain.dimension

#check KushkuleyBalanov.IsFundamentalDomain.saturation
/-- info: 'KushkuleyBalanov.IsFundamentalDomain.saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsFundamentalDomain.saturation

#check KushkuleyBalanov.IsFundamentalDomain.saturation_remainder
/-- info: 'KushkuleyBalanov.IsFundamentalDomain.saturation_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsFundamentalDomain.saturation_remainder

#check KushkuleyBalanov.theorem_1_1
/-- info: 'KushkuleyBalanov.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_1

#check KushkuleyBalanov.theorem_1_1_of_finite_dim
/-- info: 'KushkuleyBalanov.theorem_1_1_of_finite_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_1_of_finite_dim

-- KushkuleyBalanov.Chapter1.Gleason

#check KushkuleyBalanov.HasMaximalRank

#check KushkuleyBalanov.lemma_1_1
/-- info: 'KushkuleyBalanov.lemma_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_1

-- KushkuleyBalanov.Chapter1.Homotopy

#check KushkuleyBalanov.IsPartialHomotopy

#check KushkuleyBalanov.IsExpansion

#check KushkuleyBalanov.exists_expansion_of_neighborhood_extension
/-- info: 'KushkuleyBalanov.exists_expansion_of_neighborhood_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_expansion_of_neighborhood_extension

#check KushkuleyBalanov.corollary_1_2_of_isGENR
/-- info: 'KushkuleyBalanov.corollary_1_2_of_isGENR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_2_of_isGENR

-- KushkuleyBalanov.Chapter1.HomotopyExtension

#check KushkuleyBalanov.corollary_1_1_closed_times
/-- info: 'KushkuleyBalanov.corollary_1_1_closed_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_1_closed_times

#check KushkuleyBalanov.corollary_1_1
/-- info: 'KushkuleyBalanov.corollary_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_1

#check KushkuleyBalanov.exists_extension_over_homotopyDomain
/-- info: 'KushkuleyBalanov.exists_extension_over_homotopyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_extension_over_homotopyDomain

#check KushkuleyBalanov.corollary_1_1_local
/-- info: 'KushkuleyBalanov.corollary_1_1_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_1_local

#check KushkuleyBalanov.corollary_1_2
/-- info: 'KushkuleyBalanov.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_2

-- KushkuleyBalanov.Chapter1.InvariantManifold

#check KushkuleyBalanov.lemma_1_6_of_orbit_dimension
/-- info: 'KushkuleyBalanov.lemma_1_6_of_orbit_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_of_orbit_dimension

#check KushkuleyBalanov.lemma_1_6_locallySmooth
/-- info: 'KushkuleyBalanov.lemma_1_6_locallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_locallySmooth

#check KushkuleyBalanov.lemma_1_6_manifold
/-- info: 'KushkuleyBalanov.lemma_1_6_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_manifold

-- KushkuleyBalanov.Chapter1.InvariantStrata

#check KushkuleyBalanov.lemma_1_6_strata
/-- info: 'KushkuleyBalanov.lemma_1_6_strata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_strata

#check KushkuleyBalanov.lemma_1_6_of_locallyEuclidean_strata
/-- info: 'KushkuleyBalanov.lemma_1_6_of_locallyEuclidean_strata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_of_locallyEuclidean_strata

#check KushkuleyBalanov.lemma_1_6_locallySmooth_of_dim
/-- info: 'KushkuleyBalanov.lemma_1_6_locallySmooth_of_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_locallySmooth_of_dim

#check KushkuleyBalanov.lemma_1_6_of_prod_euclidean
/-- info: 'KushkuleyBalanov.lemma_1_6_of_prod_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_of_prod_euclidean

#check KushkuleyBalanov.lemma_1_6_of_strata_dim_le_one
/-- info: 'KushkuleyBalanov.lemma_1_6_of_strata_dim_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_of_strata_dim_le_one

#check KushkuleyBalanov.lemma_1_6_of_strata_cohomology
/-- info: 'KushkuleyBalanov.lemma_1_6_of_strata_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_of_strata_cohomology

-- KushkuleyBalanov.Chapter1.IteratedDomains

#check KushkuleyBalanov.IsDomainStep

#check KushkuleyBalanov.exists_domain_step
/-- info: 'KushkuleyBalanov.exists_domain_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_domain_step

#check KushkuleyBalanov.exists_iterated_domains
/-- info: 'KushkuleyBalanov.exists_iterated_domains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_iterated_domains

#check KushkuleyBalanov.exists_domainFiltration_of_dimension
/-- info: 'KushkuleyBalanov.exists_domainFiltration_of_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_domainFiltration_of_dimension

-- KushkuleyBalanov.Chapter1.Jaworowski

#check KushkuleyBalanov.IsGENR.isGENR_fixedSubMulAction
/-- info: 'KushkuleyBalanov.IsGENR.isGENR_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsGENR.isGENR_fixedSubMulAction

#check KushkuleyBalanov.IsGENR.isENR_fixedSubMulAction
/-- info: 'KushkuleyBalanov.IsGENR.isENR_fixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsGENR.isENR_fixedSubMulAction

#check KushkuleyBalanov.isGENR_of_isClosedEmbedding
/-- info: 'KushkuleyBalanov.isGENR_of_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isGENR_of_isClosedEmbedding

#check KushkuleyBalanov.corollary_1_3_closed
/-- info: 'KushkuleyBalanov.corollary_1_3_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_3_closed

#check KushkuleyBalanov.corollary_1_3
/-- info: 'KushkuleyBalanov.corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_3

#check KushkuleyBalanov.IsGENR.finite_orbitTypes
/-- info: 'KushkuleyBalanov.IsGENR.finite_orbitTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsGENR.finite_orbitTypes

#check KushkuleyBalanov.isGENR_iff_finite_orbitTypes_fixed
/-- info: 'KushkuleyBalanov.isGENR_iff_finite_orbitTypes_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isGENR_iff_finite_orbitTypes_fixed

-- KushkuleyBalanov.Chapter1.Join

#check KushkuleyBalanov.remark_1_2
/-- info: 'KushkuleyBalanov.remark_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_1_2

#check KushkuleyBalanov.remark_1_2_equivariant
/-- info: 'KushkuleyBalanov.remark_1_2_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_1_2_equivariant

-- KushkuleyBalanov.Chapter1.Kuratowski

#check KushkuleyBalanov.IsENR.extendsOnSections
/-- info: 'KushkuleyBalanov.IsENR.extendsOnSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsENR.extendsOnSections

#check KushkuleyBalanov.IsENR.extendsOnSections_local
/-- info: 'KushkuleyBalanov.IsENR.extendsOnSections_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsENR.extendsOnSections_local

#check KushkuleyBalanov.theorem_1_3
/-- info: 'KushkuleyBalanov.theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_3

#check KushkuleyBalanov.theorem_1_3_local
/-- info: 'KushkuleyBalanov.theorem_1_3_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_3_local

-- KushkuleyBalanov.Chapter1.MetricFrontier

#check KushkuleyBalanov.lemma_1_3_zero
/-- info: 'KushkuleyBalanov.lemma_1_3_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_3_zero

#check KushkuleyBalanov.lemma_1_6_zero
/-- info: 'KushkuleyBalanov.lemma_1_6_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_zero

#check KushkuleyBalanov.lemma_1_6_finite_zero
/-- info: 'KushkuleyBalanov.lemma_1_6_finite_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_finite_zero

#check KushkuleyBalanov.lemma_1_14_zero
/-- info: 'KushkuleyBalanov.lemma_1_14_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_14_zero

#check KushkuleyBalanov.lemma_1_3_separable
/-- info: 'KushkuleyBalanov.lemma_1_3_separable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_3_separable

#check KushkuleyBalanov.lemma_1_6_finite_separable
/-- info: 'KushkuleyBalanov.lemma_1_6_finite_separable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_finite_separable

#check KushkuleyBalanov.lemma_1_14_closure_separable
/-- info: 'KushkuleyBalanov.lemma_1_14_closure_separable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_14_closure_separable

#check KushkuleyBalanov.lemma_1_3_compact
/-- info: 'KushkuleyBalanov.lemma_1_3_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_3_compact

#check KushkuleyBalanov.lemma_1_6_finite_compact
/-- info: 'KushkuleyBalanov.lemma_1_6_finite_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_finite_compact

#check KushkuleyBalanov.lemma_1_14_closure_compact
/-- info: 'KushkuleyBalanov.lemma_1_14_closure_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_14_closure_compact

-- KushkuleyBalanov.Chapter1.Morita

#check KushkuleyBalanov.lemma_1_5_of_morita
/-- info: 'KushkuleyBalanov.lemma_1_5_of_morita' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_morita

#check KushkuleyBalanov.lemma_1_5_of_cohomology
/-- info: 'KushkuleyBalanov.lemma_1_5_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_cohomology

#check KushkuleyBalanov.lemma_1_5_of_dim_le_one
/-- info: 'KushkuleyBalanov.lemma_1_5_of_dim_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_dim_le_one

#check KushkuleyBalanov.lemma_1_5_of_infiniteDim
/-- info: 'KushkuleyBalanov.lemma_1_5_of_infiniteDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_infiniteDim

#check KushkuleyBalanov.lemma_1_5_zero_iff
/-- info: 'KushkuleyBalanov.lemma_1_5_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_zero_iff

#check KushkuleyBalanov.lemma_1_5_of_dim_le_group
/-- info: 'KushkuleyBalanov.lemma_1_5_of_dim_le_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5_of_dim_le_group

#check KushkuleyBalanov.exists_smul_eq_of_dim_le_group
/-- info: 'KushkuleyBalanov.exists_smul_eq_of_dim_le_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_smul_eq_of_dim_le_group

-- KushkuleyBalanov.Chapter1.Neighborhood

#check KushkuleyBalanov.isGENR_iff
/-- info: 'KushkuleyBalanov.isGENR_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isGENR_iff

#check KushkuleyBalanov.IsGENR.exists_extension
/-- info: 'KushkuleyBalanov.IsGENR.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.IsGENR.exists_extension

-- KushkuleyBalanov.Chapter1.RegularCut

#check KushkuleyBalanov.exists_invariant_regular_cut
/-- info: 'KushkuleyBalanov.exists_invariant_regular_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_invariant_regular_cut

#check KushkuleyBalanov.lemma_1_18_regular_cut
/-- info: 'KushkuleyBalanov.lemma_1_18_regular_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_18_regular_cut

-- KushkuleyBalanov.Chapter1.Section2

#check KushkuleyBalanov.IsQuasiFundamentalDomain

#check KushkuleyBalanov.isQuasiFundamentalDomain_of_dense_section
/-- info: 'KushkuleyBalanov.isQuasiFundamentalDomain_of_dense_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isQuasiFundamentalDomain_of_dense_section

#check KushkuleyBalanov.theorem_1_1_of_local_sections
/-- info: 'KushkuleyBalanov.theorem_1_1_of_local_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_1_of_local_sections

#check KushkuleyBalanov.exists_local_section_of_free_slices
/-- info: 'KushkuleyBalanov.exists_local_section_of_free_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_local_section_of_free_slices

#check KushkuleyBalanov.theorem_1_1_of_slices
/-- info: 'KushkuleyBalanov.theorem_1_1_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_1_of_slices

#check KushkuleyBalanov.theorem_1_1_quasi
/-- info: 'KushkuleyBalanov.theorem_1_1_quasi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_1_1_quasi

-- KushkuleyBalanov.Chapter1.Section3

#check KushkuleyBalanov.IsAdmissibleOrder

#check KushkuleyBalanov.previousFamily

#check KushkuleyBalanov.previousStage

#check KushkuleyBalanov.orbitStage

#check KushkuleyBalanov.previousStage_eq
/-- info: 'KushkuleyBalanov.previousStage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.previousStage_eq

#check KushkuleyBalanov.exists_admissibleOrder
/-- info: 'KushkuleyBalanov.exists_admissibleOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_admissibleOrder

#check KushkuleyBalanov.orbitStage_eq
/-- info: 'KushkuleyBalanov.orbitStage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orbitStage_eq

#check KushkuleyBalanov.lemma_1_15_normalizer
/-- info: 'KushkuleyBalanov.lemma_1_15_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_15_normalizer

#check KushkuleyBalanov.lemma_1_15
/-- info: 'KushkuleyBalanov.lemma_1_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_15

#check KushkuleyBalanov.lemma_1_16
/-- info: 'KushkuleyBalanov.lemma_1_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_16

-- KushkuleyBalanov.Chapter1.SmallFrontier

#check KushkuleyBalanov.lemma_1_3
/-- info: 'KushkuleyBalanov.lemma_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_3

#check KushkuleyBalanov.lemma_1_6_finite
/-- info: 'KushkuleyBalanov.lemma_1_6_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_finite

#check KushkuleyBalanov.lemma_1_14_closure
/-- info: 'KushkuleyBalanov.lemma_1_14_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_14_closure

-- KushkuleyBalanov.Chapter1.Sphere

#check KushkuleyBalanov.corollary_1_4_lie
/-- info: 'KushkuleyBalanov.corollary_1_4_lie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_4_lie

#check KushkuleyBalanov.corollary_1_4_compl
/-- info: 'KushkuleyBalanov.corollary_1_4_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_4_compl

#check KushkuleyBalanov.corollary_1_4
/-- info: 'KushkuleyBalanov.corollary_1_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_4

#check KushkuleyBalanov.corollary_1_4_free
/-- info: 'KushkuleyBalanov.corollary_1_4_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_4_free

#check KushkuleyBalanov.corollary_1_4_radius
/-- info: 'KushkuleyBalanov.corollary_1_4_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_4_radius

#check KushkuleyBalanov.corollary_1_4_prescribed_zeros
/-- info: 'KushkuleyBalanov.corollary_1_4_prescribed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_4_prescribed_zeros

-- KushkuleyBalanov.Chapter1.SphereUnion

#check KushkuleyBalanov.exists_extension_on_union
/-- info: 'KushkuleyBalanov.exists_extension_on_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_extension_on_union

-- KushkuleyBalanov.Chapter1.TopologicalSphere

#check KushkuleyBalanov.exists_extension_on_union_sphere
/-- info: 'KushkuleyBalanov.exists_extension_on_union_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_extension_on_union_sphere

#check KushkuleyBalanov.exists_sphere_extension_near
/-- info: 'KushkuleyBalanov.exists_sphere_extension_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_sphere_extension_near

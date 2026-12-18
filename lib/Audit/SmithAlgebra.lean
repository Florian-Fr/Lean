module

import TopComb.Smith.CochainNaturality
import TopComb.Smith.RankEngine
import TopComb.Smith.CohomologyRank
import TopComb.Smith.TripleSequence
import TopComb.Cech.LimitLemma

/-!
# Axiom audit: cohomology naturality, rank and Euler engines, ranks of cohomology, Lemma III.6.4

`Smith/CochainNaturality.lean` (naturality of the cohomology Smith sequences and the dual of
(3.8)), `Smith/RankEngine.lean` (Floyd's descending induction and Euler characteristics of exact
triangles for abstract graded data), `Smith/CohomologyRank.lean` (ranks of cohomology over a
field and the cohomology forms of Theorems III.4.1, III.4.3, III.5.1, III.5.2),
`Smith/TripleSequence.lean` (the sequence of a triple of pre-complexes, in homology and
cohomology) and `Cech/LimitLemma.lean` (Lemma III.6.4) of Bredon, *Introduction to Compact Transformation
Groups*. Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
Run with `lake env lean -DwarningAsError=true Audit/SmithAlgebra.lean`.
-/

#check @TopComb.Smith.cochainShortComplexMap

/--
info: 'TopComb.Smith.cochainShortComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainShortComplexMap

#check @TopComb.Smith.cochainShortComplexMap_τ₁

/--
info: 'TopComb.Smith.cochainShortComplexMap_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainShortComplexMap_τ₁

#check @TopComb.Smith.cochainShortComplexMap_τ₃

/--
info: 'TopComb.Smith.cochainShortComplexMap_τ₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainShortComplexMap_τ₃

#check @TopComb.Smith.cohomology_δ_naturality

/--
info: 'TopComb.Smith.cohomology_δ_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomology_δ_naturality

#check @TopComb.Smith.shortExact_cochains

/--
info: 'TopComb.Smith.shortExact_cochains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.shortExact_cochains

#check @TopComb.Smith.smithCohomologyProjection_naturality

/--
info: 'TopComb.Smith.smithCohomologyProjection_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyProjection_naturality

#check @TopComb.Smith.smithCohomologyInclusion_naturality

/--
info: 'TopComb.Smith.smithCohomologyInclusion_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyInclusion_naturality

#check @TopComb.Smith.smithSumCohomologyEquiv_symm_naturality

/--
info: 'TopComb.Smith.smithSumCohomologyEquiv_symm_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSumCohomologyEquiv_symm_naturality

#check @TopComb.Smith.smithCohomologyConnecting_naturality

/--
info: 'TopComb.Smith.smithCohomologyConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyConnecting_naturality

#check @TopComb.Smith.smithTauCochainShortExact

/--
info: 'TopComb.Smith.smithTauCochainShortExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithTauCochainShortExact

#check @TopComb.Smith.smithTauCohomologyConnecting

/--
info: 'TopComb.Smith.smithTauCohomologyConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithTauCohomologyConnecting

#check @TopComb.Smith.exact_smithTauCohomology_sigmaCohomology

/--
info: 'TopComb.Smith.exact_smithTauCohomology_sigmaCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithTauCohomology_sigmaCohomology

#check @TopComb.Smith.exact_sigmaCohomology_smithTauCohomologyConnecting

/--
info: 'TopComb.Smith.exact_sigmaCohomology_smithTauCohomologyConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_sigmaCohomology_smithTauCohomologyConnecting

#check @TopComb.Smith.exact_smithTauCohomologyConnecting_smithTauCohomology

/--
info: 'TopComb.Smith.exact_smithTauCohomologyConnecting_smithTauCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithTauCohomologyConnecting_smithTauCohomology

#check @TopComb.Smith.smithSigmaInclusion_naturality

/--
info: 'TopComb.Smith.smithSigmaInclusion_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSigmaInclusion_naturality

#check @TopComb.Smith.smithTau_naturality

/--
info: 'TopComb.Smith.smithTau_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithTau_naturality

#check @TopComb.Smith.smithTauShortComplexMap

/--
info: 'TopComb.Smith.smithTauShortComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithTauShortComplexMap

#check @TopComb.Smith.smithTauConnecting_naturality

/--
info: 'TopComb.Smith.smithTauConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithTauConnecting_naturality

#check @TopComb.Smith.smithTauCohomologyConnecting_naturality

/--
info: 'TopComb.Smith.smithTauCohomologyConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithTauCohomologyConnecting_naturality

#check @TopComb.tsum_Ici_eq_iSup_sum_Ico

/--
info: 'TopComb.tsum_Ici_eq_iSup_sum_Ico' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tsum_Ici_eq_iSup_sum_Ico

#check @TopComb.floyd_engine_sum_Ico

/--
info: 'TopComb.floyd_engine_sum_Ico' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.floyd_engine_sum_Ico

#check @TopComb.floyd_engine

/--
info: 'TopComb.floyd_engine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.floyd_engine

#check @TopComb.floyd_engine_le

/--
info: 'TopComb.floyd_engine_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.floyd_engine_le

#check @TopComb.floyd_engine_lt_top

/--
info: 'TopComb.floyd_engine_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.floyd_engine_lt_top

#check @TopComb.gradedEulerChar

/--
info: 'TopComb.gradedEulerChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedEulerChar

#check @TopComb.homologyEulerChar_eq_gradedEulerChar

/--
info: 'TopComb.homologyEulerChar_eq_gradedEulerChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyEulerChar_eq_gradedEulerChar

#check @TopComb.gradedEulerChar_eq_sum

/--
info: 'TopComb.gradedEulerChar_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedEulerChar_eq_sum

#check @TopComb.sum_alternating_eq_of_triangle

/--
info: 'TopComb.sum_alternating_eq_of_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_alternating_eq_of_triangle

#check @TopComb.finrank_eq_of_exact

/--
info: 'TopComb.finrank_eq_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_eq_of_exact

#check @TopComb.gradedEulerChar_of_exact_up

/--
info: 'TopComb.gradedEulerChar_of_exact_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedEulerChar_of_exact_up

#check @TopComb.gradedEulerChar_of_exact_down

/--
info: 'TopComb.gradedEulerChar_of_exact_down' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedEulerChar_of_exact_down

#check @TopComb.floyd_euler_algebra

/--
info: 'TopComb.floyd_euler_algebra' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.floyd_euler_algebra

#check @TopComb.Smith.fieldCoeff

/--
info: 'TopComb.Smith.fieldCoeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fieldCoeff

#check @TopComb.Smith.module_injective_of_field

/--
info: 'TopComb.Smith.module_injective_of_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.module_injective_of_field

#check @TopComb.Smith.cohomologyDualEquiv

/--
info: 'TopComb.Smith.cohomologyDualEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyDualEquiv

#check @TopComb.Smith.rankENat_dual

/--
info: 'TopComb.Smith.rankENat_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_dual

#check @TopComb.Smith.rankENat_cohomology_eq

/--
info: 'TopComb.Smith.rankENat_cohomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_cohomology_eq

#check @TopComb.Smith.finrank_cohomology_eq

/--
info: 'TopComb.Smith.finrank_cohomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.finrank_cohomology_eq

#check @TopComb.Smith.finiteDimensional_cohomology

/--
info: 'TopComb.Smith.finiteDimensional_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.finiteDimensional_cohomology

#check @TopComb.Smith.cohomologyEulerChar

/--
info: 'TopComb.Smith.cohomologyEulerChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyEulerChar

#check @TopComb.Smith.cohomologyEulerChar_eq_homologyEulerChar

/--
info: 'TopComb.Smith.cohomologyEulerChar_eq_homologyEulerChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyEulerChar_eq_homologyEulerChar

#check @TopComb.Smith.subsingleton_cohomology_of_subsingleton

/--
info: 'TopComb.Smith.subsingleton_cohomology_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_cohomology_of_subsingleton

#check @TopComb.Smith.subsingleton_linearYonedaObj

/--
info: 'TopComb.Smith.subsingleton_linearYonedaObj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_linearYonedaObj

#check @TopComb.Smith.subsingleton_relCohomology

/--
info: 'TopComb.Smith.subsingleton_relCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_relCohomology

#check @TopComb.Smith.subsingleton_smithCohomology

/--
info: 'TopComb.Smith.subsingleton_smithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_smithCohomology

#check @TopComb.Smith.subsingleton_fixedCohomology

/--
info: 'TopComb.Smith.subsingleton_fixedCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_fixedCohomology

#check @TopComb.Smith.rank_smithCohomology_step

/--
info: 'TopComb.Smith.rank_smithCohomology_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_smithCohomology_step

#check @TopComb.Smith.floyd_rank_inequality_cohomology

/--
info: 'TopComb.Smith.floyd_rank_inequality_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.floyd_rank_inequality_cohomology

#check @TopComb.Smith.rank_smithCohomology_le

/--
info: 'TopComb.Smith.rank_smithCohomology_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_smithCohomology_le

#check @TopComb.Smith.rank_quotientSupCohomology_le

/--
info: 'TopComb.Smith.rank_quotientSupCohomology_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_quotientSupCohomology_le

#check @TopComb.Smith.rankENat_relCohomology

/--
info: 'TopComb.Smith.rankENat_relCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_relCohomology

#check @TopComb.Smith.rankENat_smithCohomology

/--
info: 'TopComb.Smith.rankENat_smithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_smithCohomology

#check @TopComb.Smith.rankENat_fixedCohomology

/--
info: 'TopComb.Smith.rankENat_fixedCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rankENat_fixedCohomology

#check @TopComb.Smith.floyd_euler_cohomology

/--
info: 'TopComb.Smith.floyd_euler_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.floyd_euler_cohomology

#check @TopComb.Smith.floyd_euler_cohomology_modEq

/--
info: 'TopComb.Smith.floyd_euler_cohomology_modEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.floyd_euler_cohomology_modEq

#check @TopComb.Smith.IsModCohomologySphere

/--
info: 'TopComb.Smith.IsModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModCohomologySphere

#check @TopComb.Smith.IsModCohomologyDisk

/--
info: 'TopComb.Smith.IsModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsModCohomologyDisk

#check @TopComb.Smith.isModCohomologySphere_iff

/--
info: 'TopComb.Smith.isModCohomologySphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isModCohomologySphere_iff

#check @TopComb.Smith.isModCohomologyDisk_iff

/--
info: 'TopComb.Smith.isModCohomologyDisk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isModCohomologyDisk_iff

#check @TopComb.Smith.fixed_isModCohomologySphere

/--
info: 'TopComb.Smith.fixed_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixed_isModCohomologySphere

#check @TopComb.Smith.fixed_isModCohomologyDisk

/--
info: 'TopComb.Smith.fixed_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixed_isModCohomologyDisk

#check @TopComb.Smith.image_id_mem

/--
info: 'TopComb.Smith.image_id_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_id_mem

#check @TopComb.Smith.RelChain.map_id_eq

/--
info: 'TopComb.Smith.RelChain.map_id_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.map_id_eq

#check @TopComb.Smith.tripleChains

/--
info: 'TopComb.Smith.tripleChains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChains

#check @TopComb.Smith.mem_tripleChains_iff

/--
info: 'TopComb.Smith.mem_tripleChains_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_tripleChains_iff

#check @TopComb.Smith.boundary_mem_tripleChains

/--
info: 'TopComb.Smith.boundary_mem_tripleChains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_mem_tripleChains

#check @TopComb.Smith.tripleChainComplex

/--
info: 'TopComb.Smith.tripleChainComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainComplex

#check @TopComb.Smith.tripleChainComplex_d

/--
info: 'TopComb.Smith.tripleChainComplex_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainComplex_d

#check @TopComb.Smith.tripleInclusion

/--
info: 'TopComb.Smith.tripleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion

#check @TopComb.Smith.tripleProjection

/--
info: 'TopComb.Smith.tripleProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleProjection

#check @TopComb.Smith.tripleInclusion_comp_tripleProjection

/--
info: 'TopComb.Smith.tripleInclusion_comp_tripleProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion_comp_tripleProjection

#check @TopComb.Smith.tripleShortComplex

/--
info: 'TopComb.Smith.tripleShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleShortComplex

#check @TopComb.Smith.tripleShortComplex_shortExact

/--
info: 'TopComb.Smith.tripleShortComplex_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleShortComplex_shortExact

#check @TopComb.Smith.isSplitMono_tripleShortComplex_f

/--
info: 'TopComb.Smith.isSplitMono_tripleShortComplex_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isSplitMono_tripleShortComplex_f

#check @TopComb.Smith.preComplexChainComplex

/--
info: 'TopComb.Smith.preComplexChainComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.preComplexChainComplex

#check @TopComb.Smith.tripleCochainShortExact

/--
info: 'TopComb.Smith.tripleCochainShortExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCochainShortExact

#check @TopComb.Smith.tripleCohomologyConnecting

/--
info: 'TopComb.Smith.tripleCohomologyConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCohomologyConnecting

#check @TopComb.Smith.exact_tripleCohomology₂

/--
info: 'TopComb.Smith.exact_tripleCohomology₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_tripleCohomology₂

#check @TopComb.Smith.exact_tripleCohomology₃

/--
info: 'TopComb.Smith.exact_tripleCohomology₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_tripleCohomology₃

#check @TopComb.Smith.exact_tripleCohomology₁

/--
info: 'TopComb.Smith.exact_tripleCohomology₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_tripleCohomology₁

#check @TopComb.Smith.relChainMap_comp_proj_incl

/--
info: 'TopComb.Smith.relChainMap_comp_proj_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainMap_comp_proj_incl

#check @TopComb.Smith.map_mem_tripleChains

/--
info: 'TopComb.Smith.map_mem_tripleChains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_mem_tripleChains

#check @TopComb.Smith.tripleChainMap

/--
info: 'TopComb.Smith.tripleChainMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainMap

#check @TopComb.Smith.tripleShortComplexMap

/--
info: 'TopComb.Smith.tripleShortComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleShortComplexMap

#check @TopComb.Smith.tripleConnecting_naturality

/--
info: 'TopComb.Smith.tripleConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleConnecting_naturality

#check @TopComb.Smith.tripleCohomologyConnecting_naturality

/--
info: 'TopComb.Smith.tripleCohomologyConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCohomologyConnecting_naturality

#check @TopComb.Cech.approx_comp_colimit_ι

/--
info: 'TopComb.Cech.approx_comp_colimit_ι' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.approx_comp_colimit_ι

#check @TopComb.Cech.isIso_colimMap_of_approx

/--
info: 'TopComb.Cech.isIso_colimMap_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_colimMap_of_approx

#check @TopComb.Cech.limit_π_comp_approx

/--
info: 'TopComb.Cech.limit_π_comp_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.limit_π_comp_approx

#check @TopComb.Cech.isIso_limMap_of_approx

/--
info: 'TopComb.Cech.isIso_limMap_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_limMap_of_approx

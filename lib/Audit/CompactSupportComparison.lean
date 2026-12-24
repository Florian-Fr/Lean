module

import TopComb.Cech.CompactSupportComparisonColimit

/-! # Axiom audit of the library: the relative comparison of Čech and singular cohomology

Prints the relative comparison maps from the Čech cohomology of pairs of nerves of open coverings
to relative singular cohomology, for pairs `(X, A)` and for pairs of subsets `B ⊆ A ⊆ X`, their
naturality, their compatibility with the long exact sequences of triples and with the absolute
comparison map, with the lemmas they rest on, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CompactSupportComparison.lean`. -/

#check TopComb.Cech.isSplitMono_of_isColimit_cofan
/-- info: 'TopComb.Cech.isSplitMono_of_isColimit_cofan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isSplitMono_of_isColimit_cofan

#check TopComb.Cech.isSplitMono_chainComplexMap_f
/-- info: 'TopComb.Cech.isSplitMono_chainComplexMap_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isSplitMono_chainComplexMap_f

#check TopComb.Cech.projective_X₃_of_shortExact
/-- info: 'TopComb.Cech.projective_X₃_of_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_X₃_of_shortExact

#check TopComb.Cech.shortExact_cokernel_of_mono
/-- info: 'TopComb.Cech.shortExact_cokernel_of_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.shortExact_cokernel_of_mono

#check TopComb.Cech.isSplitMono_f_of_projective
/-- info: 'TopComb.Cech.isSplitMono_f_of_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isSplitMono_f_of_projective

#check TopComb.Cech.shortComplexHomOfShortExact
/-- info: 'TopComb.Cech.shortComplexHomOfShortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.shortComplexHomOfShortExact

#check TopComb.Cech.spanComparison
/-- info: 'TopComb.Cech.spanComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.spanComparison

#check TopComb.Cech.cohomologyMap_comp_spanComparison
/-- info: 'TopComb.Cech.cohomologyMap_comp_spanComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_spanComparison

#check TopComb.Cech.δ_comp_spanComparison
/-- info: 'TopComb.Cech.δ_comp_spanComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.δ_comp_spanComparison

#check TopComb.Cech.traceFamily
/-- info: 'TopComb.Cech.traceFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceFamily

#check TopComb.Cech.subsetInclusion
/-- info: 'TopComb.Cech.subsetInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetInclusion

#check TopComb.Cech.mapsTo_traceFamily
/-- info: 'TopComb.Cech.mapsTo_traceFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_traceFamily

#check TopComb.Cech.iUnion_traceFamily
/-- info: 'TopComb.Cech.iUnion_traceFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.iUnion_traceFamily

#check TopComb.Cech.familyTotal
/-- info: 'TopComb.Cech.familyTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyTotal

#check TopComb.Cech.traceTotalι
/-- info: 'TopComb.Cech.traceTotalι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceTotalι

#check TopComb.Cech.mono_infMap
/-- info: 'TopComb.Cech.mono_infMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mono_infMap

#check TopComb.Cech.isSplitMono_cechTotalMap_f
/-- info: 'TopComb.Cech.isSplitMono_cechTotalMap_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isSplitMono_cechTotalMap_f

#check TopComb.Cech.familyRelNerve
/-- info: 'TopComb.Cech.familyRelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyRelNerve

#check TopComb.Cech.mem_familyRelNerve
/-- info: 'TopComb.Cech.mem_familyRelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_familyRelNerve

#check TopComb.Cech.familyRelNerve_mono
/-- info: 'TopComb.Cech.familyRelNerve_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyRelNerve_mono

#check TopComb.Cech.familyNerveMap_trace_mem
/-- info: 'TopComb.Cech.familyNerveMap_trace_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyNerveMap_trace_mem

#check TopComb.Cech.relChainComplexMap_eq_zero
/-- info: 'TopComb.Cech.relChainComplexMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relChainComplexMap_eq_zero

#check TopComb.Cech.relTotal
/-- info: 'TopComb.Cech.relTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relTotal

#check TopComb.Cech.relTotalShortComplex
/-- info: 'TopComb.Cech.relTotalShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relTotalShortComplex

#check TopComb.Cech.relTotalShortComplex_shortExact
/-- info: 'TopComb.Cech.relTotalShortComplex_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relTotalShortComplex_shortExact

#check TopComb.Cech.relNerveAugmentation
/-- info: 'TopComb.Cech.relNerveAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relNerveAugmentation

#check TopComb.Cech.pairπ
/-- info: 'TopComb.Cech.pairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairπ

#check TopComb.Cech.chainComplexMap_comp_pairπ
/-- info: 'TopComb.Cech.chainComplexMap_comp_pairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.chainComplexMap_comp_pairπ

#check TopComb.Cech.relSingularAugmentation
/-- info: 'TopComb.Cech.relSingularAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSingularAugmentation

#check TopComb.Cech.relSingularShortComplexMap
/-- info: 'TopComb.Cech.relSingularShortComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSingularShortComplexMap

#check TopComb.Cech.quasiIso_relSingularAugmentation
/-- info: 'TopComb.Cech.quasiIso_relSingularAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quasiIso_relSingularAugmentation

#check TopComb.Cech.projective_pair_X
/-- info: 'TopComb.Cech.projective_pair_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_pair_X

#check TopComb.Cech.isIso_cohomologyMap_relSingularAugmentation
/-- info: 'TopComb.Cech.isIso_cohomologyMap_relSingularAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_relSingularAugmentation

#check TopComb.Cech.familyRelComparison
/-- info: 'TopComb.Cech.familyRelComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyRelComparison

#check TopComb.Cech.restrictSubsetMap
/-- info: 'TopComb.Cech.restrictSubsetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictSubsetMap

#check TopComb.Cech.mapsTo_traceFamily_restrict
/-- info: 'TopComb.Cech.mapsTo_traceFamily_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_traceFamily_restrict

#check TopComb.Cech.cechTotalMap_congr
/-- info: 'TopComb.Cech.cechTotalMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechTotalMap_congr

#check TopComb.Cech.traceTotalι_comp_cechTotalMap
/-- info: 'TopComb.Cech.traceTotalι_comp_cechTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceTotalι_comp_cechTotalMap

#check TopComb.Cech.relTotalMap
/-- info: 'TopComb.Cech.relTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relTotalMap

#check TopComb.Cech.π_relTotalMap
/-- info: 'TopComb.Cech.π_relTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.π_relTotalMap

#check TopComb.Cech.familyNerveMap_mem_familyRelNerve
/-- info: 'TopComb.Cech.familyNerveMap_mem_familyRelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyNerveMap_mem_familyRelNerve

#check TopComb.Cech.relTotalMap_comp_relNerveAugmentation
/-- info: 'TopComb.Cech.relTotalMap_comp_relNerveAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relTotalMap_comp_relNerveAugmentation

#check TopComb.Cech.relTotalMap_comp_relSingularAugmentation
/-- info: 'TopComb.Cech.relTotalMap_comp_relSingularAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relTotalMap_comp_relSingularAugmentation

#check TopComb.Cech.familyRelComparison_naturality
/-- info: 'TopComb.Cech.familyRelComparison_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyRelComparison_naturality

#check TopComb.Cech.subsetInclusionOf
/-- info: 'TopComb.Cech.subsetInclusionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetInclusionOf

#check TopComb.Cech.mapsTo_traceFamily_inclusion
/-- info: 'TopComb.Cech.mapsTo_traceFamily_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_traceFamily_inclusion

#check TopComb.Cech.traceTotalMap
/-- info: 'TopComb.Cech.traceTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceTotalMap

#check TopComb.Cech.traceTotalMap_comp_traceTotalι
/-- info: 'TopComb.Cech.traceTotalMap_comp_traceTotalι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceTotalMap_comp_traceTotalι

#check TopComb.Cech.innerTotal
/-- info: 'TopComb.Cech.innerTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerTotal

#check TopComb.Cech.innerToRel
/-- info: 'TopComb.Cech.innerToRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerToRel

#check TopComb.Cech.relToRel
/-- info: 'TopComb.Cech.relToRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relToRel

#check TopComb.Cech.π_innerToRel
/-- info: 'TopComb.Cech.π_innerToRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.π_innerToRel

#check TopComb.Cech.π_relToRel
/-- info: 'TopComb.Cech.π_relToRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.π_relToRel

#check TopComb.Cech.tripleTotalShortComplex
/-- info: 'TopComb.Cech.tripleTotalShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleTotalShortComplex

#check TopComb.Cech.tripleTotalShortComplex_shortExact
/-- info: 'TopComb.Cech.tripleTotalShortComplex_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleTotalShortComplex_shortExact

#check TopComb.Cech.relToRel_comp_relNerveAugmentation
/-- info: 'TopComb.Cech.relToRel_comp_relNerveAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relToRel_comp_relNerveAugmentation

#check TopComb.Cech.tripleNerveMap
/-- info: 'TopComb.Cech.tripleNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleNerveMap

#check TopComb.Cech.singularPairMap
/-- info: 'TopComb.Cech.singularPairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularPairMap

#check TopComb.Cech.pairπ_comp_singularPairMap
/-- info: 'TopComb.Cech.pairπ_comp_singularPairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairπ_comp_singularPairMap

#check TopComb.Cech.relToRel_comp_relSingularAugmentation
/-- info: 'TopComb.Cech.relToRel_comp_relSingularAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relToRel_comp_relSingularAugmentation

#check TopComb.Cech.tripleSingularMap
/-- info: 'TopComb.Cech.tripleSingularMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleSingularMap

#check TopComb.Cech.quasiIso_tripleSingularMap_τ₁
/-- info: 'TopComb.Cech.quasiIso_tripleSingularMap_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quasiIso_tripleSingularMap_τ₁

#check TopComb.Cech.projective_innerPair_X
/-- info: 'TopComb.Cech.projective_innerPair_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.projective_innerPair_X

#check TopComb.Cech.isIso_cohomologyMap_tripleSingularMap_τ₁
/-- info: 'TopComb.Cech.isIso_cohomologyMap_tripleSingularMap_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_tripleSingularMap_τ₁

#check TopComb.Cech.familyTripleComparison
/-- info: 'TopComb.Cech.familyTripleComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyTripleComparison

#check TopComb.Cech.innerPairMap
/-- info: 'TopComb.Cech.innerPairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerPairMap

#check TopComb.Cech.singularTripleCochainShortExact
/-- info: 'TopComb.Cech.singularTripleCochainShortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularTripleCochainShortExact

#check TopComb.Cech.singularTripleConnecting
/-- info: 'TopComb.Cech.singularTripleConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularTripleConnecting

#check TopComb.Cech.tripleProjection_comp_familyRelComparison
/-- info: 'TopComb.Cech.tripleProjection_comp_familyRelComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleProjection_comp_familyRelComparison

#check TopComb.Cech.tripleInclusion_comp_familyTripleComparison
/-- info: 'TopComb.Cech.tripleInclusion_comp_familyTripleComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleInclusion_comp_familyTripleComparison

#check TopComb.Cech.tripleCohomologyConnecting_comp_familyRelComparison
/-- info: 'TopComb.Cech.tripleCohomologyConnecting_comp_familyRelComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleCohomologyConnecting_comp_familyRelComparison

#check TopComb.Cech.traceTotalMap_comp_cechTotalMap
/-- info: 'TopComb.Cech.traceTotalMap_comp_cechTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceTotalMap_comp_cechTotalMap

#check TopComb.Cech.innerTotalMap
/-- info: 'TopComb.Cech.innerTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerTotalMap

#check TopComb.Cech.π_innerTotalMap
/-- info: 'TopComb.Cech.π_innerTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.π_innerTotalMap

#check TopComb.Cech.innerTotalMap_comp_innerToRel
/-- info: 'TopComb.Cech.innerTotalMap_comp_innerToRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerTotalMap_comp_innerToRel

#check TopComb.Cech.innerTotalMap_comp_tripleNerveMap_τ₁
/-- info: 'TopComb.Cech.innerTotalMap_comp_tripleNerveMap_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerTotalMap_comp_tripleNerveMap_τ₁

#check TopComb.Cech.relSingularAugmentation_ofSubsetMap_id
/-- info: 'TopComb.Cech.relSingularAugmentation_ofSubsetMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSingularAugmentation_ofSubsetMap_id

#check TopComb.Cech.innerTotalMap_comp_tripleSingularMap_τ₁
/-- info: 'TopComb.Cech.innerTotalMap_comp_tripleSingularMap_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerTotalMap_comp_tripleSingularMap_τ₁

#check TopComb.Cech.familyTripleComparison_naturality
/-- info: 'TopComb.Cech.familyTripleComparison_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyTripleComparison_naturality

#check TopComb.Cech.π_relNerveAugmentation
/-- info: 'TopComb.Cech.π_relNerveAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.π_relNerveAugmentation

#check TopComb.Cech.π_relSingularAugmentation
/-- info: 'TopComb.Cech.π_relSingularAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.π_relSingularAugmentation

#check TopComb.Cech.familyRelComparison_comp_cohomologyMap_pairπ
/-- info: 'TopComb.Cech.familyRelComparison_comp_cohomologyMap_pairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyRelComparison_comp_cohomologyMap_pairπ

#check TopComb.Cech.toNerveMap_mem_subnerve
/-- info: 'TopComb.Cech.toNerveMap_mem_subnerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMap_mem_subnerve

#check TopComb.Cech.toNerveMap_union_mem_subnerve
/-- info: 'TopComb.Cech.toNerveMap_union_mem_subnerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMap_union_mem_subnerve

#check TopComb.Cech.areContiguous_toNerveMap
/-- info: 'TopComb.Cech.areContiguous_toNerveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.areContiguous_toNerveMap

#check TopComb.Cech.cohomologyMap_toNerveMap_rel_eq
/-- info: 'TopComb.Cech.cohomologyMap_toNerveMap_rel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_toNerveMap_rel_eq

#check TopComb.Cech.toNerveMap_relComparison_eq
/-- info: 'TopComb.Cech.toNerveMap_relComparison_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMap_relComparison_eq

#check TopComb.Cech.coveringRelLeg
/-- info: 'TopComb.Cech.coveringRelLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringRelLeg

#check TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_coveringRelLeg
/-- info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_coveringRelLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_coveringRelLeg

#check TopComb.Cech.relComparisonCocone
/-- info: 'TopComb.Cech.relComparisonCocone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relComparisonCocone

#check TopComb.Cech.cechToSingularRel
/-- info: 'TopComb.Cech.cechToSingularRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechToSingularRel

#check TopComb.Cech.toCohomology_cechToSingularRel
/-- info: 'TopComb.Cech.toCohomology_cechToSingularRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cechToSingularRel

#check TopComb.Cech.toNerveTripleMap
/-- info: 'TopComb.Cech.toNerveTripleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveTripleMap

#check TopComb.Cech.cohomologyMap_toNerveTripleMap_eq
/-- info: 'TopComb.Cech.cohomologyMap_toNerveTripleMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_toNerveTripleMap_eq

#check TopComb.Cech.toNerveTripleMap_comparison_eq
/-- info: 'TopComb.Cech.toNerveTripleMap_comparison_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveTripleMap_comparison_eq

#check TopComb.Cech.coveringTripleLeg
/-- info: 'TopComb.Cech.coveringTripleLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coveringTripleLeg

#check TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp_coveringTripleLeg
/-- info: 'TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp_coveringTripleLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp_coveringTripleLeg

#check TopComb.Cech.tripleComparisonCocone
/-- info: 'TopComb.Cech.tripleComparisonCocone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleComparisonCocone

#check TopComb.Cech.cechToSingularIn
/-- info: 'TopComb.Cech.cechToSingularIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechToSingularIn

#check TopComb.Cech.toCohomologyIn_cechToSingularIn
/-- info: 'TopComb.Cech.toCohomologyIn_cechToSingularIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cechToSingularIn

#check TopComb.Cech.cohomologyMapOfSubset_comp_cechToSingularRel
/-- info: 'TopComb.Cech.cohomologyMapOfSubset_comp_cechToSingularRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMapOfSubset_comp_cechToSingularRel

#check TopComb.Cech.cohomologyToIn_comp_cechToSingularIn
/-- info: 'TopComb.Cech.cohomologyToIn_comp_cechToSingularIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_comp_cechToSingularIn

#check TopComb.Cech.cohomologyInConnecting_comp_cechToSingularRel
/-- info: 'TopComb.Cech.cohomologyInConnecting_comp_cechToSingularRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInConnecting_comp_cechToSingularRel

#check TopComb.Cech.cechToSingularRel_comp_cohomologyMap_pairπ
/-- info: 'TopComb.Cech.cechToSingularRel_comp_cohomologyMap_pairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechToSingularRel_comp_cohomologyMap_pairπ

#check TopComb.Cech.isIso_cohomologyMap_pairπ_empty
/-- info: 'TopComb.Cech.isIso_cohomologyMap_pairπ_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_pairπ_empty

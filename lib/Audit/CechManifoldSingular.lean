module

import TopComb.Cech.ManifoldSingularBase
import TopComb.Cech.ManifoldSingularGerm
import TopComb.Cech.ManifoldSingularRel
import TopComb.Cech.ManifoldSingularIn
import TopComb.Cech.ManifoldSingularLadder
import TopComb.Cech.ManifoldSingularMV
import TopComb.Cech.ManifoldSingularPieces
import TopComb.Cech.ManifoldSingularIso
import TopComb.Cech.ManifoldSingularAcyclic
import TopComb.Cech.ManifoldSingularFixed

/-! # Axiom audit of the library: Čech and singular cohomology on manifolds

Prints the comparison of Čech and singular cohomology on topological manifolds
(`TopComb/Cech/ManifoldSingular*.lean`) and checks that each declaration depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechManifoldSingular.lean`. -/

#check TopComb.Cech.cechMap
/-- info: 'TopComb.Cech.cechMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechMap

#check TopComb.Cech.singularMap
/-- info: 'TopComb.Cech.singularMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularMap

#check TopComb.Cech.cechMap_comp
/-- info: 'TopComb.Cech.cechMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechMap_comp

#check TopComb.Cech.cechMap_id
/-- info: 'TopComb.Cech.cechMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechMap_id

#check TopComb.Cech.singularMap_comp
/-- info: 'TopComb.Cech.singularMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularMap_comp

#check TopComb.Cech.singularMap_id
/-- info: 'TopComb.Cech.singularMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularMap_id

#check TopComb.Cech.cechMap_comp_cechToSingular
/-- info: 'TopComb.Cech.cechMap_comp_cechToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechMap_comp_cechToSingular

#check TopComb.Cech.isIso_cechToSingular_of_comp_eq_id
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_comp_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_comp_eq_id

#check TopComb.Cech.isIso_cechToSingular_of_homeomorph
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_homeomorph

#check TopComb.Cech.isIso_cechToSingular_of_retract_isOpen
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_retract_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_retract_isOpen

#check TopComb.Cech.GermFamily
/-- info: 'TopComb.Cech.GermFamily' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermFamily

#check TopComb.Cech.GermFamily.const
/-- info: 'TopComb.Cech.GermFamily.const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermFamily.const

#check TopComb.Cech.GermHom
/-- info: 'TopComb.Cech.GermHom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom

#check TopComb.Cech.GermHom.EventuallyInjective
/-- info: 'TopComb.Cech.GermHom.EventuallyInjective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.EventuallyInjective

#check TopComb.Cech.GermHom.EventuallySurjective
/-- info: 'TopComb.Cech.GermHom.EventuallySurjective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.EventuallySurjective

#check TopComb.Cech.GermHom.const
/-- info: 'TopComb.Cech.GermHom.const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.const

#check TopComb.Cech.GermHom.eventuallyInjective_const
/-- info: 'TopComb.Cech.GermHom.eventuallyInjective_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallyInjective_const

#check TopComb.Cech.GermHom.eventuallySurjective_const
/-- info: 'TopComb.Cech.GermHom.eventuallySurjective_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallySurjective_const

#check TopComb.Cech.GermHom.injective_of_eventuallyInjective_const
/-- info: 'TopComb.Cech.GermHom.injective_of_eventuallyInjective_const' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.injective_of_eventuallyInjective_const

#check TopComb.Cech.GermHom.surjective_of_eventuallySurjective_const
/-- info: 'TopComb.Cech.GermHom.surjective_of_eventuallySurjective_const' depends on axioms: [Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.surjective_of_eventuallySurjective_const

#check TopComb.Cech.GermHom.eventuallyInjective_of_five
/-- info: 'TopComb.Cech.GermHom.eventuallyInjective_of_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallyInjective_of_five

#check TopComb.Cech.GermHom.eventuallySurjective_of_five
/-- info: 'TopComb.Cech.GermHom.eventuallySurjective_of_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallySurjective_of_five

#check TopComb.Cech.GermFamily.zero
/-- info: 'TopComb.Cech.GermFamily.zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermFamily.zero

#check TopComb.Cech.GermHom.zero
/-- info: 'TopComb.Cech.GermHom.zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.zero

#check TopComb.Cech.GermHom.eventuallyInjective_zero_left
/-- info: 'TopComb.Cech.GermHom.eventuallyInjective_zero_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallyInjective_zero_left

#check TopComb.Cech.GermHom.eventuallySurjective_zero
/-- info: 'TopComb.Cech.GermHom.eventuallySurjective_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallySurjective_zero

#check TopComb.Cech.GermHom.eventuallyInjective_of_square
/-- info: 'TopComb.Cech.GermHom.eventuallyInjective_of_square' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallyInjective_of_square

#check TopComb.Cech.GermHom.eventuallySurjective_of_square
/-- info: 'TopComb.Cech.GermHom.eventuallySurjective_of_square' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.eventuallySurjective_of_square

#check TopComb.Cech.GermHom.comp
/-- info: 'TopComb.Cech.GermHom.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.comp

#check TopComb.Cech.GermHom.EventuallyInjective.comp
/-- info: 'TopComb.Cech.GermHom.EventuallyInjective.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.EventuallyInjective.comp

#check TopComb.Cech.GermHom.EventuallySurjective.comp
/-- info: 'TopComb.Cech.GermHom.EventuallySurjective.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.EventuallySurjective.comp

#check TopComb.Cech.GermLadder
/-- info: 'TopComb.Cech.GermLadder' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder

#check TopComb.Cech.GermLadder.Bij
/-- info: 'TopComb.Cech.GermLadder.Bij' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.Bij

#check TopComb.Cech.GermLadder.innPred
/-- info: 'TopComb.Cech.GermLadder.innPred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.innPred

#check TopComb.Cech.GermLadder.innPred'
/-- info: 'TopComb.Cech.GermLadder.innPred'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.innPred'

#check TopComb.Cech.GermLadder.absPred
/-- info: 'TopComb.Cech.GermLadder.absPred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.absPred

#check TopComb.Cech.GermLadder.absPred'
/-- info: 'TopComb.Cech.GermLadder.absPred'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.absPred'

#check TopComb.Cech.GermLadder.f₃Pred
/-- info: 'TopComb.Cech.GermLadder.f₃Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.f₃Pred

#check TopComb.Cech.GermLadder.g₃Pred
/-- info: 'TopComb.Cech.GermLadder.g₃Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.g₃Pred

#check TopComb.Cech.GermLadder.f₂Pred
/-- info: 'TopComb.Cech.GermLadder.f₂Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.f₂Pred

#check TopComb.Cech.GermLadder.g₂Pred
/-- info: 'TopComb.Cech.GermLadder.g₂Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.g₂Pred

#check TopComb.Cech.GermLadder.cInnPred
/-- info: 'TopComb.Cech.GermLadder.cInnPred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.cInnPred

#check TopComb.Cech.GermLadder.cAbsPred
/-- info: 'TopComb.Cech.GermLadder.cAbsPred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.cAbsPred

#check TopComb.Cech.GermLadder.exact_zero_of_injective
/-- info: 'TopComb.Cech.GermLadder.exact_zero_of_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.exact_zero_of_injective

#check TopComb.Cech.GermLadder.exact_of_subsingleton
/-- info: 'TopComb.Cech.GermLadder.exact_of_subsingleton' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.exact_of_subsingleton

#check TopComb.Cech.GermLadder.exact_f₃Pred
/-- info: 'TopComb.Cech.GermLadder.exact_f₃Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.exact_f₃Pred

#check TopComb.Cech.GermLadder.exact_g₃Pred
/-- info: 'TopComb.Cech.GermLadder.exact_g₃Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.exact_g₃Pred

#check TopComb.Cech.GermLadder.exact_f₂Pred
/-- info: 'TopComb.Cech.GermLadder.exact_f₂Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.exact_f₂Pred

#check TopComb.Cech.GermLadder.exact_g₂Pred
/-- info: 'TopComb.Cech.GermLadder.exact_g₂Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.exact_g₂Pred

#check TopComb.Cech.GermLadder.s₃Pred
/-- info: 'TopComb.Cech.GermLadder.s₃Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.s₃Pred

#check TopComb.Cech.GermLadder.s₂Pred
/-- info: 'TopComb.Cech.GermLadder.s₂Pred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.s₂Pred

#check TopComb.Cech.GermLadder.bij_cInnPred
/-- info: 'TopComb.Cech.GermLadder.bij_cInnPred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.bij_cInnPred

#check TopComb.Cech.GermLadder.bij_cAbsPred
/-- info: 'TopComb.Cech.GermLadder.bij_cAbsPred' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.bij_cAbsPred

#check TopComb.Cech.GermLadder.bij_cAbs
/-- info: 'TopComb.Cech.GermLadder.bij_cAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.bij_cAbs

#check TopComb.Cech.GermLadder.bij_cRel
/-- info: 'TopComb.Cech.GermLadder.bij_cRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermLadder.bij_cRel

#check TopComb.Cech.mapsTo_traceFamily_reindex
/-- info: 'TopComb.Cech.mapsTo_traceFamily_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_traceFamily_reindex

#check TopComb.Cech.reindexTotalMap_comp_traceTotalι
/-- info: 'TopComb.Cech.reindexTotalMap_comp_traceTotalι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexTotalMap_comp_traceTotalι

#check TopComb.Cech.relReindexTotalMap
/-- info: 'TopComb.Cech.relReindexTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relReindexTotalMap

#check TopComb.Cech.π_relReindexTotalMap
/-- info: 'TopComb.Cech.π_relReindexTotalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.π_relReindexTotalMap

#check TopComb.Cech.reindexNerveMap_mem_familyRelNerve
/-- info: 'TopComb.Cech.reindexNerveMap_mem_familyRelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reindexNerveMap_mem_familyRelNerve

#check TopComb.Cech.relReindexTotalMap_comp_relNerveAugmentation
/-- info: 'TopComb.Cech.relReindexTotalMap_comp_relNerveAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relReindexTotalMap_comp_relNerveAugmentation

#check TopComb.Cech.relReindexTotalMap_comp_relSingularAugmentation
/-- info: 'TopComb.Cech.relReindexTotalMap_comp_relSingularAugmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relReindexTotalMap_comp_relSingularAugmentation

#check TopComb.Cech.familyRelComparison_reindex
/-- info: 'TopComb.Cech.familyRelComparison_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyRelComparison_reindex

#check TopComb.Cech.toNerveMapAlong_mem_subnerve
/-- info: 'TopComb.Cech.toNerveMapAlong_mem_subnerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMapAlong_mem_subnerve

#check TopComb.Cech.cohomologyMap_toNerveMapAlong_rel_eq
/-- info: 'TopComb.Cech.cohomologyMap_toNerveMapAlong_rel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_toNerveMapAlong_rel_eq

#check TopComb.Cech.toNerveMapAlong_relComparison_eq
/-- info: 'TopComb.Cech.toNerveMapAlong_relComparison_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toNerveMapAlong_relComparison_eq

#check TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_coveringRelLeg
/-- info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_coveringRelLeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_coveringRelLeg

#check TopComb.Cech.cohomologyMap_comp_cechToSingularRel
/-- info: 'TopComb.Cech.cohomologyMap_comp_cechToSingularRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_cechToSingularRel

#check TopComb.Cech.tripleOfSubsetMap
/-- info: 'TopComb.Cech.tripleOfSubsetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleOfSubsetMap

#check TopComb.Cech.innerTotalMap_comp_tripleSingularMap_τ₁_map
/-- info: 'TopComb.Cech.innerTotalMap_comp_tripleSingularMap_τ₁_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerTotalMap_comp_tripleSingularMap_τ₁_map

#check TopComb.Cech.familyTripleComparison_naturality_map
/-- info: 'TopComb.Cech.familyTripleComparison_naturality_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyTripleComparison_naturality_map

#check TopComb.Cech.subsetInclusionOfSubset
/-- info: 'TopComb.Cech.subsetInclusionOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetInclusionOfSubset

#check TopComb.Cech.cohomologyInRestriction
/-- info: 'TopComb.Cech.cohomologyInRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInRestriction

#check TopComb.Cech.cohomologyInRes
/-- info: 'TopComb.Cech.cohomologyInRes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInRes

#check TopComb.Cech.cohomologyInRes_comp
/-- info: 'TopComb.Cech.cohomologyInRes_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInRes_comp

#check TopComb.Cech.cohomologyToIn_comp_cohomologyInRestriction
/-- info: 'TopComb.Cech.cohomologyToIn_comp_cohomologyInRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_comp_cohomologyInRestriction

#check TopComb.Cech.cohomologyInRes_comp_cohomologyInRestriction
/-- info: 'TopComb.Cech.cohomologyInRes_comp_cohomologyInRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInRes_comp_cohomologyInRestriction

#check TopComb.Cech.cohomologyInExtension
/-- info: 'TopComb.Cech.cohomologyInExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInExtension

#check TopComb.Cech.cohomologyInRestriction_eq_hom
/-- info: 'TopComb.Cech.cohomologyInRestriction_eq_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInRestriction_eq_hom

#check TopComb.Cech.cohomologyInRestriction_comp_cohomologyInExtension
/-- info: 'TopComb.Cech.cohomologyInRestriction_comp_cohomologyInExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInRestriction_comp_cohomologyInExtension

#check TopComb.Cech.cohomologyInExtension_comp_cohomologyInRestriction
/-- info: 'TopComb.Cech.cohomologyInExtension_comp_cohomologyInRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInExtension_comp_cohomologyInRestriction

#check TopComb.Cech.cohomologyMap_tripleChainMap_toNerveMapAlong_eq
/-- info: 'TopComb.Cech.cohomologyMap_tripleChainMap_toNerveMapAlong_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_tripleChainMap_toNerveMapAlong_eq

#check TopComb.Cech.innerPairπ
/-- info: 'TopComb.Cech.innerPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innerPairπ

#check TopComb.Cech.isIso_innerPairπ
/-- info: 'TopComb.Cech.isIso_innerPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_innerPairπ

#check TopComb.Cech.isIso_cohomologyMap_tripleInclusion_univ
/-- info: 'TopComb.Cech.isIso_cohomologyMap_tripleInclusion_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_tripleInclusion_univ

#check TopComb.Cech.toUnivMap
/-- info: 'TopComb.Cech.toUnivMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toUnivMap

#check TopComb.Cech.univPairπ
/-- info: 'TopComb.Cech.univPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.univPairπ

#check TopComb.Cech.subsetTripleMap
/-- info: 'TopComb.Cech.subsetTripleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsetTripleMap

#check TopComb.Cech.singularCohomologyMap_subsetTripleMap_comp_univPairπ
/-- info: 'TopComb.Cech.singularCohomologyMap_subsetTripleMap_comp_univPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularCohomologyMap_subsetTripleMap_comp_univPairπ

#check TopComb.Cech.cohomologyMap_innerPairMap_comp_univPairπ
/-- info: 'TopComb.Cech.cohomologyMap_innerPairMap_comp_univPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_innerPairMap_comp_univPairπ

#check TopComb.Cech.familyTripleComparison_comp_innerPairπ
/-- info: 'TopComb.Cech.familyTripleComparison_comp_innerPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.familyTripleComparison_comp_innerPairπ

#check TopComb.Cech.traceCovering
/-- info: 'TopComb.Cech.traceCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceCovering

#check TopComb.Cech.traceVertex
/-- info: 'TopComb.Cech.traceVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceVertex

#check TopComb.Cech.coe_traceFamily_subset_traceVertex
/-- info: 'TopComb.Cech.coe_traceFamily_subset_traceVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_traceFamily_subset_traceVertex

#check TopComb.Cech.traceSumVertex
/-- info: 'TopComb.Cech.traceSumVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceSumVertex

#check TopComb.Cech.coe_sumFamily_subset_traceSumVertex
/-- info: 'TopComb.Cech.coe_sumFamily_subset_traceSumVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_sumFamily_subset_traceSumVertex

#check TopComb.Cech.traceVertex_comparison_eq
/-- info: 'TopComb.Cech.traceVertex_comparison_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceVertex_comparison_eq

#check TopComb.Cech.toCohomologyIn_cechToSingularIn_innerPairπ
/-- info: 'TopComb.Cech.toCohomologyIn_cechToSingularIn_innerPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cechToSingularIn_innerPairπ

#check TopComb.Cech.cechToSingularIn_comp_innerPairπ
/-- info: 'TopComb.Cech.cechToSingularIn_comp_innerPairπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechToSingularIn_comp_innerPairπ

#check TopComb.Cech.pairToTripleChainMap
/-- info: 'TopComb.Cech.pairToTripleChainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairToTripleChainMap

#check TopComb.Cech.singularTripleConnecting_empty
/-- info: 'TopComb.Cech.singularTripleConnecting_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularTripleConnecting_empty

#check TopComb.Cech.restrictMap_eq_cohomologyMap_id'
/-- info: 'TopComb.Cech.restrictMap_eq_cohomologyMap_id'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_eq_cohomologyMap_id'

#check TopComb.Cech.restrictMap_comp_cechToSingular
/-- info: 'TopComb.Cech.restrictMap_comp_cechToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_comp_cechToSingular

#check TopComb.Cech.cohomologyToIn_comp_cechToSingular
/-- info: 'TopComb.Cech.cohomologyToIn_comp_cechToSingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_comp_cechToSingular

#check TopComb.Cech.cohomologyInConnecting_comp_cechToSingularRel_empty
/-- info: 'TopComb.Cech.cohomologyInConnecting_comp_cechToSingularRel_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInConnecting_comp_cechToSingularRel_empty

#check TopComb.Cech.cohomologyToIn_comp_cohomologyInRes
/-- info: 'TopComb.Cech.cohomologyToIn_comp_cohomologyInRes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_comp_cohomologyInRes

#check TopComb.Cech.cohomologyInRes_comp_cohomologyInConnecting
/-- info: 'TopComb.Cech.cohomologyInRes_comp_cohomologyInConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInRes_comp_cohomologyInConnecting

#check TopComb.Cech.singularPairMap_comp
/-- info: 'TopComb.Cech.singularPairMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularPairMap_comp

#check TopComb.Cech.GermFamily.ofModuleCat
/-- info: 'TopComb.Cech.GermFamily.ofModuleCat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermFamily.ofModuleCat

#check TopComb.Cech.GermHom.naturality_of_comp
/-- info: 'TopComb.Cech.GermHom.naturality_of_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GermHom.naturality_of_comp

#check TopComb.Cech.relFamily
/-- info: 'TopComb.Cech.relFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relFamily

#check TopComb.Cech.absFamily
/-- info: 'TopComb.Cech.absFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.absFamily

#check TopComb.Cech.innFamily
/-- info: 'TopComb.Cech.innFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innFamily

#check TopComb.Cech.relFamily'
/-- info: 'TopComb.Cech.relFamily'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relFamily'

#check TopComb.Cech.absFamily'
/-- info: 'TopComb.Cech.absFamily'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.absFamily'

#check TopComb.Cech.innFamily'
/-- info: 'TopComb.Cech.innFamily'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.innFamily'

#check TopComb.Cech.pairLadder
/-- info: 'TopComb.Cech.pairLadder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairLadder

#check TopComb.Cech.isIso_cechToSingular_of_bij
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_bij' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_bij

#check TopComb.Cech.bij_cAbs_of_isIso
/-- info: 'TopComb.Cech.bij_cAbs_of_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bij_cAbs_of_isIso

#check TopComb.Cech.bij_cInn
/-- info: 'TopComb.Cech.bij_cInn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bij_cInn

#check TopComb.Cech.isIso_colimMap
/-- info: 'TopComb.Cech.isIso_colimMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_colimMap

#check TopComb.Cech.isIso_restrictMap_of_le
/-- info: 'TopComb.Cech.isIso_restrictMap_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_restrictMap_of_le

#check TopComb.Cech.isIso_restrictMap_closure
/-- info: 'TopComb.Cech.isIso_restrictMap_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_restrictMap_closure

#check TopComb.Cech.paracompactSpace_of_metrizableSpace
/-- info: 'TopComb.Cech.paracompactSpace_of_metrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.paracompactSpace_of_metrizableSpace

#check TopComb.Cech.isIso_of_comp_eq_right
/-- info: 'TopComb.Cech.isIso_of_comp_eq_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_of_comp_eq_right

#check TopComb.Cech.isIso_of_comp_eq_left
/-- info: 'TopComb.Cech.isIso_of_comp_eq_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_of_comp_eq_left

#check TopComb.Cech.isIso_cohomologyMap_restrict_open
/-- info: 'TopComb.Cech.isIso_cohomologyMap_restrict_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_restrict_open

#check TopComb.Cech.preimageValHomeomorph
/-- info: 'TopComb.Cech.preimageValHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimageValHomeomorph

#check TopComb.Cech.singularPairMap_comp_ofSubsetMap
/-- info: 'TopComb.Cech.singularPairMap_comp_ofSubsetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.singularPairMap_comp_ofSubsetMap

#check TopComb.Cech.isIso_cechToSingular_of_union
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_union

#check TopComb.Cech.isIso_cechToSingular_of_pieces
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_pieces

#check TopComb.Cech.isIso_cechToSingular_of_pieces_of_separableSpace
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_pieces_of_separableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_pieces_of_separableSpace

#check TopComb.Cech.isIso_cechToSingular_of_open_union
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_open_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_open_union

#check TopComb.Cech.isIso_cechToSingular_of_open_biUnion
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_open_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_open_biUnion

#check TopComb.Cech.exists_colouring
/-- info: 'TopComb.Cech.exists_colouring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_colouring

#check TopComb.Cech.isIso_cechToSingular_of_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_isLocallyEuclideanAt

#check TopComb.Cech.isIso_cechToSingular_of_forall_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_forall_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_forall_isLocallyEuclideanAt

#check TopComb.Cech.isIso_cechToSingular_of_isLocallyEuclidean
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_isLocallyEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_isLocallyEuclidean

#check TopComb.Cech.isIso_cechToSingular_of_chartedSpace_of_isOpen
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_chartedSpace_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_chartedSpace_of_isOpen

#check TopComb.Cech.isIso_cechToSingular_of_chartedSpace
/-- info: 'TopComb.Cech.isIso_cechToSingular_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_of_chartedSpace

#check TopComb.Cech.toPoint
/-- info: 'TopComb.Cech.toPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toPoint

#check TopComb.Cech.IsSingularAcyclic
/-- info: 'TopComb.Cech.IsSingularAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSingularAcyclic

#check TopComb.Cech.IsSingularModCohomologyDisk
/-- info: 'TopComb.Cech.IsSingularModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSingularModCohomologyDisk

#check TopComb.Cech.IsSingularIntCohomologySphere
/-- info: 'TopComb.Cech.IsSingularIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSingularIntCohomologySphere

#check TopComb.Cech.isIso_cechToSingular_point
/-- info: 'TopComb.Cech.isIso_cechToSingular_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_point

#check TopComb.Cech.isAcyclic_iff_isSingularAcyclic
/-- info: 'TopComb.Cech.isAcyclic_iff_isSingularAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_iff_isSingularAcyclic

#check TopComb.Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk
/-- info: 'TopComb.Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk

#check TopComb.Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere
/-- info: 'TopComb.Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere

#check TopComb.Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace
/-- info: 'TopComb.Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace

#check TopComb.Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk_of_chartedSpace
/-- info: 'TopComb.Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk_of_chartedSpace

#check TopComb.Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere_of_chartedSpace
/-- info: 'TopComb.Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere_of_chartedSpace

#check TopComb.exists_isLocallyEuclideanAt_fixedPoints
/-- info: 'TopComb.exists_isLocallyEuclideanAt_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_fixedPoints

#check TopComb.Cech.isIso_cechToSingular_fixedPoints
/-- info: 'TopComb.Cech.isIso_cechToSingular_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cechToSingular_fixedPoints

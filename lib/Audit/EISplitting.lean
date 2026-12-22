module

import TopComb.Algebra.CategoryModules.EISplittingTheorem

/-! EI-category splitting, extension, the maximal-object sequence and finite type. -/

#check TopComb.extensionEvalBalanced
/--
info: 'TopComb.extensionEvalBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extensionEvalBalanced

#check TopComb.pointUnit_isIso
/--
info: 'TopComb.pointUnit_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointUnit_isIso

#check TopComb.extension_subsingleton
/--
info: 'TopComb.extension_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extension_subsingleton

#check TopComb.IsModuleMaximal
/--
info: 'TopComb.IsModuleMaximal' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal

#check TopComb.IsModuleMaximal.singularPart_eq_bot
/--
info: 'TopComb.IsModuleMaximal.singularPart_eq_bot' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.singularPart_eq_bot

#check TopComb.extension_maximal
/--
info: 'TopComb.extension_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extension_maximal

#check TopComb.splittingProjection
/--
info: 'TopComb.splittingProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingProjection

#check TopComb.splittingProjection_epi
/--
info: 'TopComb.splittingProjection_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingProjection_epi

#check TopComb.IsModuleMaximal.projection_isIso
/--
info: 'TopComb.IsModuleMaximal.projection_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.projection_isIso

#check TopComb.splittingExtensionIso
/--
info: 'TopComb.splittingExtensionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingExtensionIso

#check TopComb.splitting_additive
/--
info: 'TopComb.splitting_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_additive

#check TopComb.inductionFunctor_additive
/--
info: 'TopComb.inductionFunctor_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inductionFunctor_additive

#check TopComb.splitting_preservesEpimorphisms
/--
info: 'TopComb.splitting_preservesEpimorphisms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_preservesEpimorphisms

#check TopComb.inductionFunctor_preservesEpimorphisms
/--
info: 'TopComb.inductionFunctor_preservesEpimorphisms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inductionFunctor_preservesEpimorphisms

#check TopComb.splittingDesc
/--
info: 'TopComb.splittingDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingDesc

#check TopComb.splittingProjection_desc
/--
info: 'TopComb.splittingProjection_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingProjection_desc

#check TopComb.splitting_preservesCoproduct
/--
info: 'TopComb.splitting_preservesCoproduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_preservesCoproduct

#check TopComb.IsFreeSummandIn
/--
info: 'TopComb.IsFreeSummandIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeSummandIn

#check TopComb.IsFreeCategoryModule
/--
info: 'TopComb.IsFreeCategoryModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule

#check TopComb.IsFinitelyGeneratedCategoryModule
/--
info: 'TopComb.IsFinitelyGeneratedCategoryModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFinitelyGeneratedCategoryModule

#check TopComb.GeneratedIn
/--
info: 'TopComb.GeneratedIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn

#check TopComb.IsFiniteTypeCategoryModule
/--
info: 'TopComb.IsFiniteTypeCategoryModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteTypeCategoryModule

#check TopComb.freeModuleSumIso
/--
info: 'TopComb.freeModuleSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeModuleSumIso

#check TopComb.isFreeCategoryModule_freeModule
/--
info: 'TopComb.isFreeCategoryModule_freeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeCategoryModule_freeModule

#check TopComb.IsFinitelyGeneratedCategoryModule.finiteType
/--
info: 'TopComb.IsFinitelyGeneratedCategoryModule.finiteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFinitelyGeneratedCategoryModule.finiteType

#check TopComb.IsFreeCategoryModule.projective
/--
info: 'TopComb.IsFreeCategoryModule.projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule.projective

#check TopComb.generatedIn_support
/--
info: 'TopComb.generatedIn_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.generatedIn_support

#check TopComb.PreservesFreeGenerators
/--
info: 'TopComb.PreservesFreeGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesFreeGenerators

#check TopComb.PreservesFreeGenerators.summand
/--
info: 'TopComb.PreservesFreeGenerators.summand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesFreeGenerators.summand

#check TopComb.PreservesFreeGenerators.free
/--
info: 'TopComb.PreservesFreeGenerators.free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesFreeGenerators.free

#check TopComb.PreservesFreeGenerators.finitelyGenerated
/--
info: 'TopComb.PreservesFreeGenerators.finitelyGenerated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesFreeGenerators.finitelyGenerated

#check TopComb.PreservesFreeGenerators.projective
/--
info: 'TopComb.PreservesFreeGenerators.projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesFreeGenerators.projective

#check TopComb.induction_preservesFreeGenerators
/--
info: 'TopComb.induction_preservesFreeGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.induction_preservesFreeGenerators

#check TopComb.splitting_preservesFreeGenerators
/--
info: 'TopComb.splitting_preservesFreeGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_preservesFreeGenerators

#check TopComb.pointER
/--
info: 'TopComb.pointER' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointER

#check TopComb.pointCounit
/--
info: 'TopComb.pointCounit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCounit

#check TopComb.pointER_preservesColimits
/--
info: 'TopComb.pointER_preservesColimits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointER_preservesColimits

#check TopComb.pointCokernel
/--
info: 'TopComb.pointCokernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCokernel

#check TopComb.pointQuotient
/--
info: 'TopComb.pointQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointQuotient

#check TopComb.pointQuotient_epi
/--
info: 'TopComb.pointQuotient_epi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointQuotient_epi

#check TopComb.pointCounit_quotient
/--
info: 'TopComb.pointCounit_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCounit_quotient

#check TopComb.pointCokernel_exact
/--
info: 'TopComb.pointCokernel_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCokernel_exact

#check TopComb.pointCokernel_preservesEpimorphisms
/--
info: 'TopComb.pointCokernel_preservesEpimorphisms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCokernel_preservesEpimorphisms

#check TopComb.pointCokernel_zero_at_point
/--
info: 'TopComb.pointCokernel_zero_at_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCokernel_zero_at_point

#check TopComb.pointCokernel_preservesCoproduct
/--
info: 'TopComb.pointCokernel_preservesCoproduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCokernel_preservesCoproduct

#check TopComb.IsMaximalIn
/--
info: 'TopComb.IsMaximalIn' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalIn

#check TopComb.IsModuleMaximal.maximalIn_support
/--
info: 'TopComb.IsModuleMaximal.maximalIn_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.maximalIn_support

#check TopComb.pointCounit_isIso_of_extended
/--
info: 'TopComb.pointCounit_isIso_of_extended' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCounit_isIso_of_extended

#check TopComb.pointER_isZero_of_subsingleton
/--
info: 'TopComb.pointER_isZero_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointER_isZero_of_subsingleton

#check TopComb.IsFreeSummandIn.point_dichotomy
/--
info: 'TopComb.IsFreeSummandIn.point_dichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeSummandIn.point_dichotomy

#check TopComb.IsFreeSummandIn.pointCokernel
/--
info: 'TopComb.IsFreeSummandIn.pointCokernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeSummandIn.pointCokernel

#check TopComb.GeneratedIn.pointCokernel
/--
info: 'TopComb.GeneratedIn.pointCokernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn.pointCokernel

#check TopComb.IsFinitelyGeneratedCategoryModule.pointCokernel
/--
info: 'TopComb.IsFinitelyGeneratedCategoryModule.pointCokernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFinitelyGeneratedCategoryModule.pointCokernel

#check TopComb.IsFreeCategoryModule.pointCokernel
/--
info: 'TopComb.IsFreeCategoryModule.pointCokernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule.pointCokernel

#check TopComb.pointCounit_retraction_sum
/--
info: 'TopComb.pointCounit_retraction_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCounit_retraction_sum

#check TopComb.IsModuleMaximal.pointCounit_split
/--
info: 'TopComb.IsModuleMaximal.pointCounit_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.pointCounit_split

#check TopComb.IsModuleMaximal.pointCokernel_projective
/--
info: 'TopComb.IsModuleMaximal.pointCokernel_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.pointCokernel_projective

#check TopComb.pointSummand
/--
info: 'TopComb.pointSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointSummand

#check TopComb.IsModuleMaximal.pointIso
/--
info: 'TopComb.IsModuleMaximal.pointIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.pointIso

#check TopComb.IsModuleMaximal.sequence
/--
info: 'TopComb.IsModuleMaximal.sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.sequence

#check TopComb.IsModuleMaximal.sequence_split
/--
info: 'TopComb.IsModuleMaximal.sequence_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.sequence_split

#check TopComb.IsModuleMaximal.sequence_shortExact
/--
info: 'TopComb.IsModuleMaximal.sequence_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.sequence_shortExact

#check TopComb.IsFreeCategoryModule.sequence_split
/--
info: 'TopComb.IsFreeCategoryModule.sequence_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFreeCategoryModule.sequence_split

#check TopComb.IsModuleMaximal.decomposition
/--
info: 'TopComb.IsModuleMaximal.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.decomposition

#check TopComb.exists_isMaximalIn
/--
info: 'TopComb.exists_isMaximalIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMaximalIn

#check TopComb.GeneratedIn.maximal
/--
info: 'TopComb.GeneratedIn.maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn.maximal

#check TopComb.GeneratedIn.empty
/--
info: 'TopComb.GeneratedIn.empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn.empty

#check TopComb.GeneratedIn.splitting_zero
/--
info: 'TopComb.GeneratedIn.splitting_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn.splitting_zero

#check TopComb.IsModuleMaximal.splitting_pointQuotient
/--
info: 'TopComb.IsModuleMaximal.splitting_pointQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.splitting_pointQuotient

#check TopComb.IsModuleMaximal.summand_pointCokernel
/--
info: 'TopComb.IsModuleMaximal.summand_pointCokernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsModuleMaximal.summand_pointCokernel

#check TopComb.GeneratingRepresentatives
/--
info: 'TopComb.GeneratingRepresentatives' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratingRepresentatives

#check TopComb.GeneratedIn.decomposition
/--
info: 'TopComb.GeneratedIn.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn.decomposition

#check TopComb.IsFiniteTypeCategoryModule.decomposition
/--
info: 'TopComb.IsFiniteTypeCategoryModule.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteTypeCategoryModule.decomposition

#check TopComb.GeneratedIn.replace
/--
info: 'TopComb.GeneratedIn.replace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn.replace

#check TopComb.IsFiniteTypeCategoryModule.decomposition_all
/--
info: 'TopComb.IsFiniteTypeCategoryModule.decomposition_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteTypeCategoryModule.decomposition_all

#check TopComb.pointFamily
/--
info: 'TopComb.pointFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointFamily

#check TopComb.complementFamily
/--
info: 'TopComb.complementFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementFamily

#check TopComb.IsPointFreeSumDecomposition
/--
info: 'TopComb.IsPointFreeSumDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPointFreeSumDecomposition

#check TopComb.point_freeSum_decomposition
/--
info: 'TopComb.point_freeSum_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.point_freeSum_decomposition

#check TopComb.GeneratedIn.iff_freeYoneda
/--
info: 'TopComb.GeneratedIn.iff_freeYoneda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneratedIn.iff_freeYoneda

#check TopComb.IsFiniteTypeCategoryModule.iff_finite_range
/--
info: 'TopComb.IsFiniteTypeCategoryModule.iff_finite_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteTypeCategoryModule.iff_finite_range

module

import TopComb.EquivariantHopf.ExtensionClasses.CodimensionOne
import TopComb.EquivariantHopf.ExtensionClasses.InfiniteGroups
import TopComb.EquivariantHopf.ExtensionClasses.SphereExamples

/-! # Axiom audit of the library: the condition (5.25) and examples

Prints the main results of the modules `TopComb.EquivariantHopf.ExtensionClasses.*` on classes of
pairs in manifolds, on the components of the principal part of fixed point sets, on infinite compact
Lie groups, and on maps of spheres invariant under the antipodal map or a reflection, from Section
5.3 of Kushkuley and Balanov's *Geometric Methods in Degree Theory for Equivariant Maps*, and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/ExtensionClassesManifolds.lean`. -/

#check TopComb.pointCohomologyClass
/-- info: 'TopComb.pointCohomologyClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCohomologyClass

#check TopComb.pairToSpace_pointClass
/-- info: 'TopComb.pairToSpace_pointClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSpace_pointClass

#check TopComb.pointCohomologyClass_eq_of_joined
/-- info: 'TopComb.pointCohomologyClass_eq_of_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointCohomologyClass_eq_of_joined

#check TopComb.addMonoidHom_ext_pointCohomologyClass
/-- info: 'TopComb.addMonoidHom_ext_pointCohomologyClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addMonoidHom_ext_pointCohomologyClass

#check TopComb.exists_addMonoidHom_pointCohomologyClass
/-- info: 'TopComb.exists_addMonoidHom_pointCohomologyClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_addMonoidHom_pointCohomologyClass

#check TopComb.pairComparison_surjective
/-- info: 'TopComb.pairComparison_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairComparison_surjective

#check TopComb.exists_twisted_sum_of_transitive
/-- info: 'TopComb.exists_twisted_sum_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twisted_sum_of_transitive

#check TopComb.integralPullback_pointCohomologyClass
/-- info: 'TopComb.integralPullback_pointCohomologyClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_pointCohomologyClass

#check TopComb.RelGCWComplex.absoluteForgetClass_injective_of_transitive
/-- info: 'TopComb.RelGCWComplex.absoluteForgetClass_injective_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteForgetClass_injective_of_transitive

#check TopComb.IsLocallyTransitive.of_isPreconnected
/-- info: 'TopComb.IsLocallyTransitive.of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyTransitive.of_isPreconnected

#check TopComb.IsLocallyTransitive.of_chart
/-- info: 'TopComb.IsLocallyTransitive.of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyTransitive.of_chart

#check TopComb.exists_joinedIn_of_isLocallyTransitive
/-- info: 'TopComb.exists_joinedIn_of_isLocallyTransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_joinedIn_of_isLocallyTransitive

#check TopComb.finite_fixedPoints_quotient_of_finite
/-- info: 'TopComb.finite_fixedPoints_quotient_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_fixedPoints_quotient_of_finite

#check TopComb.IsLocallySmooth.exists_fixedChart
/-- info: 'TopComb.IsLocallySmooth.exists_fixedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_fixedChart

#check TopComb.IsLocallySmooth.isClosed_fixedAbove
/-- info: 'TopComb.IsLocallySmooth.isClosed_fixedAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.isClosed_fixedAbove

#check TopComb.IsLocallySmooth.isENR_fixedAbove
/-- info: 'TopComb.IsLocallySmooth.isENR_fixedAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.isENR_fixedAbove

#check TopComb.IsLocallySmooth.exists_joinedIn_fixedAbove
/-- info: 'TopComb.IsLocallySmooth.exists_joinedIn_fixedAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_joinedIn_fixedAbove

#check TopComb.isENR_of_chartedSpace
/-- info: 'TopComb.isENR_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_of_chartedSpace

#check TopComb.CodimensionOneCondition.of_isNilpotent
/-- info: 'TopComb.CodimensionOneCondition.of_isNilpotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CodimensionOneCondition.of_isNilpotent

#check TopComb.CellExtensionAssumptions.orbitInjective_of_codimensionOne
/-- info: 'TopComb.CellExtensionAssumptions.orbitInjective_of_codimensionOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.orbitInjective_of_codimensionOne

#check TopComb.CellExtensionAssumptions.isGHomotopic_iff_of_codimensionOne
/-- info: 'TopComb.CellExtensionAssumptions.isGHomotopic_iff_of_codimensionOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellExtensionAssumptions.isGHomotopic_iff_of_codimensionOne

#check TopComb.RelGCWComplex.equivariantHomotopicRel_of_infinite
/-- info: 'TopComb.RelGCWComplex.equivariantHomotopicRel_of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.equivariantHomotopicRel_of_infinite

#check TopComb.RelGCWComplex.differenceClass_eq_zero_of_infinite
/-- info: 'TopComb.RelGCWComplex.differenceClass_eq_zero_of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.differenceClass_eq_zero_of_infinite

#check TopComb.add_integralPullback_antipodal
/-- info: 'TopComb.add_integralPullback_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_integralPullback_antipodal

#check TopComb.integralPullback_eq_zero_of_antipodal_invariant
/-- info: 'TopComb.integralPullback_eq_zero_of_antipodal_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_eq_zero_of_antipodal_invariant

#check TopComb.card_antipodal_invariantMapClasses
/-- info: 'TopComb.card_antipodal_invariantMapClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_antipodal_invariantMapClasses

#check TopComb.subsingleton_reflection_invariantMapClasses
/-- info: 'TopComb.subsingleton_reflection_invariantMapClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_reflection_invariantMapClasses

#check TopComb.exists_add_pairPullback_reflection_ne_zero
/-- info: 'TopComb.exists_add_pairPullback_reflection_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_add_pairPullback_reflection_ne_zero

#check TopComb.compactSpace_fixedPoints_of_subgroup
/-- info: 'TopComb.compactSpace_fixedPoints_of_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_fixedPoints_of_subgroup

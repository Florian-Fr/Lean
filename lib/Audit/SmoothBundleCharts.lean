module

import TopComb.TransformationGroups.SmoothBundleCharts.HomogeneousCore
import TopComb.TransformationGroups.SmoothBundleCharts.SubgroupExtension
import TopComb.TransformationGroups.QuotientGroupBundles.TrivialRepresentations
import TopComb.TransformationGroups.QuotientGroupBundles.Universal

/-! The smooth vector bundle `G ×_H V → G/H` and universal bundles for quotients of the acting
group: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check @TopComb.nonempty_cosetSections
/--
info: 'TopComb.nonempty_cosetSections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cosetSections

#check @TopComb.CosetSections.core
/--
info: 'TopComb.CosetSections.core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CosetSections.core

#check @TopComb.CosetSections.isContMDiff_core
/--
info: 'TopComb.CosetSections.isContMDiff_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CosetSections.isContMDiff_core

#check @TopComb.CosetSections.contMDiffSMul_action
/--
info: 'TopComb.CosetSections.contMDiffSMul_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CosetSections.contMDiffSMul_action

#check @TopComb.CosetSections.isSmoothEquivariantVectorBundle
/--
info: 'TopComb.CosetSections.isSmoothEquivariantVectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CosetSections.isSmoothEquivariantVectorBundle

#check @TopComb.CosetSections.twistedProductDiffeomorph
/--
info: 'TopComb.CosetSections.twistedProductDiffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CosetSections.twistedProductDiffeomorph

#check @TopComb.CosetSections.twistedProductDiffeomorph_mk
/--
info: 'TopComb.CosetSections.twistedProductDiffeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CosetSections.twistedProductDiffeomorph_mk

#check @TopComb.contMDiffWithinAt_extendedRep
/--
info: 'TopComb.contMDiffWithinAt_extendedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffWithinAt_extendedRep

#check @TopComb.IsTwistedBundle.proj_mem_trivialClass_iff
/--
info: 'TopComb.IsTwistedBundle.proj_mem_trivialClass_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.proj_mem_trivialClass_iff

#check @TopComb.IsTwistedBundle.IsUniversal.exists_isUniversal_trivialClass
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.exists_isUniversal_trivialClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.exists_isUniversal_trivialClass

#check @TopComb.IsTwistedBundle.IsUniversal.nonempty_trivialClass_prod_equiv
/--
info: 'TopComb.IsTwistedBundle.IsUniversal.nonempty_trivialClass_prod_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.IsUniversal.nonempty_trivialClass_prod_equiv

#check @TopComb.isFamilyNumerable_quotientActing
/--
info: 'TopComb.isFamilyNumerable_quotientActing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_quotientActing

#check @TopComb.exists_isUniversal_fixedPart
/--
info: 'TopComb.exists_isUniversal_fixedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUniversal_fixedPart

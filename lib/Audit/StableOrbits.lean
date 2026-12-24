module

import TopComb.BurnsideRing.FamilyHomology.FamilyExactSequence
import TopComb.BurnsideRing.FamilyHomology.FamilyInjectivity
import TopComb.BurnsideRing.FamilyHomology.FamilyMarks
import TopComb.BurnsideRing.FamilyHomology.FamilyStem
import TopComb.BurnsideRing.FamilyHomology.FamilyTorsion
import TopComb.BurnsideRing.FamilyHomology.MackeyTorsion
import TopComb.BurnsideRing.FamilyHomology.RelativeRestriction
import TopComb.BurnsideRing.FamilyHomology.SetSmashPairs
import TopComb.BurnsideRing.FamilyHomology.SlabFactorization
import TopComb.BurnsideRing.FamilyHomology.TheoryTorsion
import TopComb.BurnsideRing.FamilyHomology.TorsionBlocks
import TopComb.BurnsideRing.FamilyHomology.TorsionDescent
import TopComb.BurnsideRing.FamilyHomology.TorsionIsomorphisms
import TopComb.Mackey.StableOrbits.AssociatedBundles
import TopComb.Mackey.StableOrbits.BisetSections
import TopComb.Mackey.StableOrbits.DiscreteBundles
import TopComb.Mackey.StableOrbits.FiniteSetDetection
import TopComb.Mackey.StableOrbits.FiniteSetTransfer
import TopComb.Mackey.StableOrbits.GlobalRepresentations
import TopComb.Mackey.StableOrbits.SpanClass
import TopComb.Mackey.StableOrbits.SpanHom
import TopComb.Mackey.StableOrbits.StableComposition
import TopComb.Mackey.StableOrbits.StableOrbitCategory

/-! # Axiom audit of stable maps between orbits and of homology with families

Prints the definitions and main results of `Mackey/StableOrbits/` (composition of stable classes,
the transfer of a map of finite `G`-sets, the isomorphism of the category of finite `G`-sets and
stable maps with the category of spans, and the representation ring as a functor on the global
induction category of finite groups) and of `BurnsideRing/FamilyHomology/` (homology with families
as a module over the Burnside ring, after T. tom Dieck, *Transformation Groups*, Section IV.10) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with `lake env lean -DwarningAsError=true Audit/StableOrbits.lean`.
-/

#check @TopComb.StableClasses.compose
/--
info: 'TopComb.StableClasses.compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.compose

#check @TopComb.StableClasses.compose_stableClass
/--
info: 'TopComb.StableClasses.compose_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.compose_stableClass

#check @TopComb.StableClasses.compose_assoc
/--
info: 'TopComb.StableClasses.compose_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.compose_assoc

#check @TopComb.StableClasses.add_compose
/--
info: 'TopComb.StableClasses.add_compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.add_compose

#check @TopComb.StableClasses.compose_add
/--
info: 'TopComb.StableClasses.compose_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.compose_add

#check @TopComb.StableClasses.ext_entryHom
/--
info: 'TopComb.StableClasses.ext_entryHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.ext_entryHom

#check @TopComb.StableClasses.transferOf
/--
info: 'TopComb.StableClasses.transferOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.transferOf

#check @TopComb.StableClasses.transferOf_comp
/--
info: 'TopComb.StableClasses.transferOf_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.transferOf_comp

#check @TopComb.StableClasses.transferOf_pullback
/--
info: 'TopComb.StableClasses.transferOf_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.transferOf_pullback

#check @TopComb.StableClasses.spanClass
/--
info: 'TopComb.StableClasses.spanClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.spanClass

#check @TopComb.StableClasses.compose_spanClass
/--
info: 'TopComb.StableClasses.compose_spanClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.compose_spanClass

#check @TopComb.StableClasses.spanHom
/--
info: 'TopComb.StableClasses.spanHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.spanHom

#check @TopComb.StableClasses.spanHom_spanComp
/--
info: 'TopComb.StableClasses.spanHom_spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.spanHom_spanComp

#check @TopComb.StableClasses.bijective_spanHom
/--
info: 'TopComb.StableClasses.bijective_spanHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.bijective_spanHom

#check @TopComb.StableGSet
/--
info: 'TopComb.StableGSet' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableGSet

#check @TopComb.StableGSet.instCategory
/--
info: 'TopComb.StableGSet.instCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableGSet.instCategory

#check @TopComb.StableGSet.instPreadditive
/--
info: 'TopComb.StableGSet.instPreadditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableGSet.instPreadditive

#check @TopComb.StableGSet.ofBurnside
/--
info: 'TopComb.StableGSet.ofBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableGSet.ofBurnside

#check @TopComb.StableGSet.ofBurnside_comp_toBurnside
/--
info: 'TopComb.StableGSet.ofBurnside_comp_toBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableGSet.ofBurnside_comp_toBurnside

#check @TopComb.StableOrbits
/--
info: 'TopComb.StableOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOrbits

#check @TopComb.orbitSpansToStable
/--
info: 'TopComb.orbitSpansToStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpansToStable

#check @TopComb.bijective_orbitSpansToStable_map
/--
info: 'TopComb.bijective_orbitSpansToStable_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbitSpansToStable_map

#check @TopComb.BisetSections.sectionsFunctor
/--
info: 'TopComb.BisetSections.sectionsFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.sectionsFunctor

#check @TopComb.BisetSections.sectionsHom
/--
info: 'TopComb.BisetSections.sectionsHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.sectionsHom

#check @TopComb.BisetSections.repHom
/--
info: 'TopComb.BisetSections.repHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.repHom

#check @TopComb.BisetSections.repHom_classOf
/--
info: 'TopComb.BisetSections.repHom_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.repHom_classOf

#check @TopComb.BisetSections.repHom_comp
/--
info: 'TopComb.BisetSections.repHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.repHom_comp

#check @TopComb.BisetSections.globalRepresentationRing
/--
info: 'TopComb.BisetSections.globalRepresentationRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.globalRepresentationRing

#check @TopComb.BisetSections.map_bundleHom
/--
info: 'TopComb.BisetSections.map_bundleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.map_bundleHom

#check @TopComb.BisetSections.map_inductionHom
/--
info: 'TopComb.BisetSections.map_inductionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.map_inductionHom

#check @TopComb.BisetSections.map_restrictionHom
/--
info: 'TopComb.BisetSections.map_restrictionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.map_restrictionHom

#check @TopComb.EquivariantVectorBundle.ofFibers
/--
info: 'TopComb.EquivariantVectorBundle.ofFibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.ofFibers

#check @TopComb.EquivariantVectorBundle.pointTransfer
/--
info: 'TopComb.EquivariantVectorBundle.pointTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointTransfer

#check @TopComb.EquivariantVectorBundle.pointTransfer_cls
/--
info: 'TopComb.EquivariantVectorBundle.pointTransfer_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointTransfer_cls

#check @TopComb.BisetSections.assocBundle
/--
info: 'TopComb.BisetSections.assocBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.assocBundle

#check @TopComb.BisetSections.assocHom
/--
info: 'TopComb.BisetSections.assocHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.assocHom

#check @TopComb.BisetSections.pointTransfer_assocHom
/--
info: 'TopComb.BisetSections.pointTransfer_assocHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BisetSections.pointTransfer_assocHom

#check @TopComb.MackeyFunctor.torsionPart
/--
info: 'TopComb.MackeyFunctor.torsionPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.torsionPart

#check @TopComb.MackeyFunctor.isTorsionAt_of_mark_eq_zero
/--
info: 'TopComb.MackeyFunctor.isTorsionAt_of_mark_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isTorsionAt_of_mark_eq_zero

#check @TopComb.MackeyFunctor.isTorsionAt_of_family
/--
info: 'TopComb.MackeyFunctor.isTorsionAt_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isTorsionAt_of_family

#check @TopComb.exists_slab_factorization
/--
info: 'TopComb.exists_slab_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_slab_factorization

#check @TopComb.StableHomologyTheory.mackeyMap
/--
info: 'TopComb.StableHomologyTheory.mackeyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.mackeyMap

#check @TopComb.StableHomologyTheory.mackeyLine
/--
info: 'TopComb.StableHomologyTheory.mackeyLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.mackeyLine

#check @TopComb.StableHomologyTheory.IsBurnsideTorsion.of_exact
/--
info: 'TopComb.StableHomologyTheory.IsBurnsideTorsion.of_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsBurnsideTorsion.of_exact

#check @TopComb.StableHomologyTheory.IsBurnsideTorsion.cone
/--
info: 'TopComb.StableHomologyTheory.IsBurnsideTorsion.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsBurnsideTorsion.cone

#check @TopComb.StableHomologyTheory.IsBurnsideTorsion.sigma
/--
info: 'TopComb.StableHomologyTheory.IsBurnsideTorsion.sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsBurnsideTorsion.sigma

#check @TopComb.StableHomologyTheory.IsBurnsideTorsion.of_slabs
/--
info: 'TopComb.StableHomologyTheory.IsBurnsideTorsion.of_slabs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsBurnsideTorsion.of_slabs

#check @TopComb.StableHomologyTheory.IsBurnsideTorsion.of_isFamilyNumerable
/--
info: 'TopComb.StableHomologyTheory.IsBurnsideTorsion.of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsBurnsideTorsion.of_isFamilyNumerable

#check @TopComb.StableHomologyTheory.isBurnsideTorsion_smashObj
/--
info: 'TopComb.StableHomologyTheory.isBurnsideTorsion_smashObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isBurnsideTorsion_smashObj

#check @TopComb.StableHomologyTheory.isBurnsideTorsion_halfObj
/--
info: 'TopComb.StableHomologyTheory.isBurnsideTorsion_halfObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isBurnsideTorsion_halfObj

#check @TopComb.MackeyFunctor.relativeComparison
/--
info: 'TopComb.MackeyFunctor.relativeComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.relativeComparison

#check @TopComb.MackeyFunctor.relativeRestriction
/--
info: 'TopComb.MackeyFunctor.relativeRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.relativeRestriction

#check @TopComb.MackeyFunctor.isLocalizedModule_relativeRestriction
/--
info: 'TopComb.MackeyFunctor.isLocalizedModule_relativeRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isLocalizedModule_relativeRestriction

#check @TopComb.MackeyFunctor.blockSummandEquiv
/--
info: 'TopComb.MackeyFunctor.blockSummandEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.blockSummandEquiv

#check @TopComb.MackeyFunctor.relativeRestrictionProductEquiv
/--
info: 'TopComb.MackeyFunctor.relativeRestrictionProductEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.relativeRestrictionProductEquiv

#check @TopComb.StableHomologyTheory.isTorsionIso_familyProjection
/--
info: 'TopComb.StableHomologyTheory.isTorsionIso_familyProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isTorsionIso_familyProjection

#check @TopComb.StableHomologyTheory.isTorsionIso_relativeMap
/--
info: 'TopComb.StableHomologyTheory.isTorsionIso_relativeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isTorsionIso_relativeMap

#check @TopComb.StableHomologyTheory.bijective_map_fold
/--
info: 'TopComb.StableHomologyTheory.bijective_map_fold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_map_fold

#check @TopComb.StableHomologyTheory.bijective_smul_smashObj
/--
info: 'TopComb.StableHomologyTheory.bijective_smul_smashObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_smul_smashObj

#check @TopComb.StableHomologyTheory.isLocalizedModule_smashObj
/--
info: 'TopComb.StableHomologyTheory.isLocalizedModule_smashObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isLocalizedModule_smashObj

#check @TopComb.StableHomologyTheory.familyComparison
/--
info: 'TopComb.StableHomologyTheory.familyComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.familyComparison

#check @TopComb.StableHomologyTheory.familyRestriction
/--
info: 'TopComb.StableHomologyTheory.familyRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.familyRestriction

#check @TopComb.StableHomologyTheory.familyRestriction_apply
/--
info: 'TopComb.StableHomologyTheory.familyRestriction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.familyRestriction_apply

#check @TopComb.StableHomologyTheory.familyRestriction_line
/--
info: 'TopComb.StableHomologyTheory.familyRestriction_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.familyRestriction_line

#check @TopComb.BurnsideRing.mem_familyIdeal_iff_forall_mark_eq_zero
/--
info: 'TopComb.BurnsideRing.mem_familyIdeal_iff_forall_mark_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mem_familyIdeal_iff_forall_mark_eq_zero

#check @TopComb.stemDegree_map_eq_zero
/--
info: 'TopComb.stemDegree_map_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_map_eq_zero

#check @TopComb.SphereHalfSmash.injective_mapHom_of_subset
/--
info: 'TopComb.SphereHalfSmash.injective_mapHom_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.injective_mapHom_of_subset

#check @TopComb.StableHomologyTheory.injective_map_projHom
/--
info: 'TopComb.StableHomologyTheory.injective_map_projHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.injective_map_projHom

#check @TopComb.StableHomologyTheory.injective_map_lineHom_projHom
/--
info: 'TopComb.StableHomologyTheory.injective_map_lineHom_projHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.injective_map_lineHom_projHom

#check @TopComb.StableHomologyTheory.eq_zero_of_forall_fiberContractible
/--
info: 'TopComb.StableHomologyTheory.eq_zero_of_forall_fiberContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.eq_zero_of_forall_fiberContractible

#check @TopComb.StableHomologyTheory.surjective_and_exact_map_toPairHom
/--
info: 'TopComb.StableHomologyTheory.surjective_and_exact_map_toPairHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.surjective_and_exact_map_toPairHom

#check @TopComb.StableHomologyTheory.stemBurnsideEquiv
/--
info: 'TopComb.StableHomologyTheory.stemBurnsideEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.stemBurnsideEquiv

#check @TopComb.StableHomologyTheory.familyIndex
/--
info: 'TopComb.StableHomologyTheory.familyIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.familyIndex

#check @TopComb.StableHomologyTheory.familyIndex_injective
/--
info: 'TopComb.StableHomologyTheory.familyIndex_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.familyIndex_injective

#check @TopComb.StableHomologyTheory.range_familyIndex
/--
info: 'TopComb.StableHomologyTheory.range_familyIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.range_familyIndex

#check @TopComb.StableHomologyTheory.map_toPairHom_eq_zero_iff
/--
info: 'TopComb.StableHomologyTheory.map_toPairHom_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.map_toPairHom_eq_zero_iff

#check @TopComb.StableHomologyTheory.exists_familyQuotientEquiv
/--
info: 'TopComb.StableHomologyTheory.exists_familyQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exists_familyQuotientEquiv

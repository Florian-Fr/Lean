module

import TopComb.TransformationGroups.VectorBundle.Isotypic
import TopComb.TransformationGroups.VectorBundle.OfVectorBundle
import TopComb.TransformationGroups.VectorBundle.OrbitDescent
import TopComb.TransformationGroups.VectorBundle.Slices

/-! Axiom audit of the modules `TopComb.TransformationGroups.VectorBundle.*`: equivariant vector
bundles (T. tom Dieck, *Transformation Groups*, I.9, (9.1)-(9.5) and (9.8)). -/

/-! ### Vector bundles: the category, pull-backs, products -/

#check @TopComb.TopVectorBundle
/--
info: 'TopComb.TopVectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle

#check @TopComb.TopVectorBundle.Hom
/--
info: 'TopComb.TopVectorBundle.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.Hom

#check @TopComb.TopVectorBundle.exists_trivialization_of_model
/--
info: 'TopComb.TopVectorBundle.exists_trivialization_of_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.exists_trivialization_of_model

#check @TopComb.TopVectorBundle.isoOfBijective
/--
info: 'TopComb.TopVectorBundle.isoOfBijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.isoOfBijective

#check @TopComb.TopVectorBundle.isIso_iff_bijective
/--
info: 'TopComb.TopVectorBundle.isIso_iff_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.isIso_iff_bijective

#check @TopComb.TopVectorBundle.pullback
/--
info: 'TopComb.TopVectorBundle.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.pullback

#check @TopComb.TopVectorBundle.pullbackFunctor
/--
info: 'TopComb.TopVectorBundle.pullbackFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.pullbackFunctor

#check @TopComb.TopVectorBundle.product
/--
info: 'TopComb.TopVectorBundle.product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.product

/-! ### Equivariant vector bundles -/

#check @TopComb.EquivariantVectorBundle
/--
info: 'TopComb.EquivariantVectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle

#check @TopComb.EquivariantVectorBundle.Hom
/--
info: 'TopComb.EquivariantVectorBundle.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.Hom

#check @TopComb.EquivariantVectorBundle.linearEquivAt_smul
/--
info: 'TopComb.EquivariantVectorBundle.linearEquivAt_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.linearEquivAt_smul

#check @TopComb.EquivariantVectorBundle.stabilizerRep
/--
info: 'TopComb.EquivariantVectorBundle.stabilizerRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.stabilizerRep

#check @TopComb.EquivariantVectorBundle.continuous_stabilizerRep
/--
info: 'TopComb.EquivariantVectorBundle.continuous_stabilizerRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_stabilizerRep

#check @TopComb.EquivariantVectorBundle.isoMk
/--
info: 'TopComb.EquivariantVectorBundle.isoMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isoMk

#check @TopComb.EquivariantVectorBundle.isIso_iff_bijective
/--
info: 'TopComb.EquivariantVectorBundle.isIso_iff_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isIso_iff_bijective

#check @TopComb.EquivariantVectorBundle.totalHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.totalHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.totalHomeomorph

#check @TopComb.EquivariantVectorBundle.forget
/--
info: 'TopComb.EquivariantVectorBundle.forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.forget

#check @TopComb.EquivariantVectorBundle.pullback
/--
info: 'TopComb.EquivariantVectorBundle.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pullback

#check @TopComb.EquivariantVectorBundle.pullbackFunctor
/--
info: 'TopComb.EquivariantVectorBundle.pullbackFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pullbackFunctor

#check @TopComb.EquivariantVectorBundle.trivial
/--
info: 'TopComb.EquivariantVectorBundle.trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivial

#check @TopComb.EquivariantVectorBundle.trivialHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.trivialHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialHomeomorph

#check @TopComb.TopVectorBundle.ofVectorBundle
/--
info: 'TopComb.TopVectorBundle.ofVectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.ofVectorBundle

#check @TopComb.EquivariantVectorBundle.ofVectorBundle
/--
info: 'TopComb.EquivariantVectorBundle.ofVectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.ofVectorBundle

#check @TopComb.EquivariantVectorBundle.ofVectorBundleHomeomorph_smul
/--
info: 'TopComb.EquivariantVectorBundle.ofVectorBundleHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.ofVectorBundleHomeomorph_smul

/-! ### Bundles over twisted products -/

#check @TopComb.hasLocalSection_of_lieGroup
/--
info: 'TopComb.hasLocalSection_of_lieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasLocalSection_of_lieGroup

#check @TopComb.EquivariantVectorBundle.restrictFiberFunctor
/--
info: 'TopComb.EquivariantVectorBundle.restrictFiberFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.restrictFiberFunctor

#check @TopComb.EquivariantVectorBundle.induce
/--
info: 'TopComb.EquivariantVectorBundle.induce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.induce

#check @TopComb.EquivariantVectorBundle.induceHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.induceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.induceHomeomorph

#check @TopComb.EquivariantVectorBundle.induceProj_induceHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.induceProj_induceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.induceProj_induceHomeomorph

#check @TopComb.EquivariantVectorBundle.induceHomeomorph_smul
/--
info: 'TopComb.EquivariantVectorBundle.induceHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.induceHomeomorph_smul

#check @TopComb.EquivariantVectorBundle.restrictInduceIso
/--
info: 'TopComb.EquivariantVectorBundle.restrictInduceIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.restrictInduceIso

#check @TopComb.EquivariantVectorBundle.isEquivalence_restrictFiberFunctor
/--
info: 'TopComb.EquivariantVectorBundle.isEquivalence_restrictFiberFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isEquivalence_restrictFiberFunctor

#check @TopComb.EquivariantVectorBundle.restrictFiberEquivalence
/--
info: 'TopComb.EquivariantVectorBundle.restrictFiberEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.restrictFiberEquivalence

/-! ### Local objects and local triviality -/

#check @TopComb.EquivariantVectorBundle.induced
/--
info: 'TopComb.EquivariantVectorBundle.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.induced

#check @TopComb.EquivariantVectorBundle.restrict
/--
info: 'TopComb.EquivariantVectorBundle.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.restrict

#check @TopComb.EquivariantVectorBundle.localObject
/--
info: 'TopComb.EquivariantVectorBundle.localObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.localObject

#check @TopComb.EquivariantVectorBundle.localObjectHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.localObjectHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.localObjectHomeomorph

#check @TopComb.EquivariantVectorBundle.localObjectHomeomorph_smul
/--
info: 'TopComb.EquivariantVectorBundle.localObjectHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.localObjectHomeomorph_smul

#check @TopComb.EquivariantVectorBundle.exists_localObject_fiber
/--
info: 'TopComb.EquivariantVectorBundle.exists_localObject_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_localObject_fiber

#check @TopComb.EquivariantVectorBundle.IsLocalObjectIso
/--
info: 'TopComb.EquivariantVectorBundle.IsLocalObjectIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsLocalObjectIso

#check @TopComb.EquivariantVectorBundle.isLocalObjectIso_iff_exists
/--
info: 'TopComb.EquivariantVectorBundle.isLocalObjectIso_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isLocalObjectIso_iff_exists

#check @TopComb.EquivariantVectorBundle.IsLocalObjectIso.conj
/--
info: 'TopComb.EquivariantVectorBundle.IsLocalObjectIso.conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsLocalObjectIso.conj

#check @TopComb.EquivariantVectorBundle.exists_isLocalObjectIso
/--
info: 'TopComb.EquivariantVectorBundle.exists_isLocalObjectIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_isLocalObjectIso

#check @TopComb.EquivariantVectorBundle.cosetMap
/--
info: 'TopComb.EquivariantVectorBundle.cosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cosetMap

#check @TopComb.EquivariantVectorBundle.localObjectIso
/--
info: 'TopComb.EquivariantVectorBundle.localObjectIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.localObjectIso

#check @TopComb.EquivariantVectorBundle.isHomeomorph_cosetMap
/--
info: 'TopComb.EquivariantVectorBundle.isHomeomorph_cosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isHomeomorph_cosetMap

#check @TopComb.EquivariantVectorBundle.IsTrivialOver
/--
info: 'TopComb.EquivariantVectorBundle.IsTrivialOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsTrivialOver

#check @TopComb.EquivariantVectorBundle.IsLocallyTrivial
/--
info: 'TopComb.EquivariantVectorBundle.IsLocallyTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsLocallyTrivial

#check @TopComb.EquivariantVectorBundle.IsFiniteType
/--
info: 'TopComb.EquivariantVectorBundle.IsFiniteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsFiniteType

#check @TopComb.EquivariantVectorBundle.IsNumerable
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerable

#check @TopComb.EquivariantVectorBundle.IsTrivialOver.mono
/--
info: 'TopComb.EquivariantVectorBundle.IsTrivialOver.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsTrivialOver.mono

#check @TopComb.EquivariantVectorBundle.IsFiniteType.isLocallyTrivial
/--
info: 'TopComb.EquivariantVectorBundle.IsFiniteType.isLocallyTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsFiniteType.isLocallyTrivial

#check @TopComb.EquivariantVectorBundle.IsNumerable.isLocallyTrivial
/--
info: 'TopComb.EquivariantVectorBundle.IsNumerable.isLocallyTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsNumerable.isLocallyTrivial

#check @TopComb.EquivariantVectorBundle.isTrivialOver_iff_localObject
/--
info: 'TopComb.EquivariantVectorBundle.isTrivialOver_iff_localObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isTrivialOver_iff_localObject

#check @TopComb.EquivariantVectorBundle.exists_equivariant_retraction
/--
info: 'TopComb.EquivariantVectorBundle.exists_equivariant_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_equivariant_retraction

#check @TopComb.EquivariantVectorBundle.exists_isTrivialOver_of_tube
/--
info: 'TopComb.EquivariantVectorBundle.exists_isTrivialOver_of_tube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_isTrivialOver_of_tube

#check @TopComb.EquivariantVectorBundle.isLocallyTrivial_of_tubes
/--
info: 'TopComb.EquivariantVectorBundle.isLocallyTrivial_of_tubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isLocallyTrivial_of_tubes

#check @TopComb.IsTube.exists_equivariantMap
/--
info: 'TopComb.IsTube.exists_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTube.exists_equivariantMap

#check @TopComb.EquivariantVectorBundle.isLocallyTrivial_of_lieGroup
/--
info: 'TopComb.EquivariantVectorBundle.isLocallyTrivial_of_lieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isLocallyTrivial_of_lieGroup

/-! ### Free actions -/

#check @TopComb.TopVectorBundle.invariantPullback
/--
info: 'TopComb.TopVectorBundle.invariantPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.invariantPullback

#check @TopComb.EquivariantVectorBundle.orbitBundle
/--
info: 'TopComb.EquivariantVectorBundle.orbitBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.orbitBundle

#check @TopComb.EquivariantVectorBundle.toOrbitBundle
/--
info: 'TopComb.EquivariantVectorBundle.toOrbitBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.toOrbitBundle

#check @TopComb.EquivariantVectorBundle.orbitBundleHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.orbitBundleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.orbitBundleHomeomorph

#check @TopComb.EquivariantVectorBundle.linearEquivAt_toOrbitBundle
/--
info: 'TopComb.EquivariantVectorBundle.linearEquivAt_toOrbitBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.linearEquivAt_toOrbitBundle

#check @TopComb.EquivariantVectorBundle.orbitFunctor
/--
info: 'TopComb.EquivariantVectorBundle.orbitFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.orbitFunctor

#check @TopComb.EquivariantVectorBundle.isoPullbackOrbitBundle
/--
info: 'TopComb.EquivariantVectorBundle.isoPullbackOrbitBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isoPullbackOrbitBundle

#check @TopComb.EquivariantVectorBundle.orbitInvariantPullbackIso
/--
info: 'TopComb.EquivariantVectorBundle.orbitInvariantPullbackIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.orbitInvariantPullbackIso

#check @TopComb.EquivariantVectorBundle.isEquivalence_orbitFunctor
/--
info: 'TopComb.EquivariantVectorBundle.isEquivalence_orbitFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isEquivalence_orbitFunctor

/-! ### Tensor products, direct sums and the isotypic decomposition -/

#check @TopComb.TopVectorBundle.ofProbes
/--
info: 'TopComb.TopVectorBundle.ofProbes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.ofProbes

#check @TopComb.TopVectorBundle.tensor
/--
info: 'TopComb.TopVectorBundle.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.tensor

#check @TopComb.TopVectorBundle.directSum
/--
info: 'TopComb.TopVectorBundle.directSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.directSum

#check @TopComb.EquivariantVectorBundle.directSum
/--
info: 'TopComb.EquivariantVectorBundle.directSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.directSum

#check @TopComb.EquivariantVectorBundle.tensorRep
/--
info: 'TopComb.EquivariantVectorBundle.tensorRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.tensorRep

#check @TopComb.EquivariantVectorBundle.trivialRep
/--
info: 'TopComb.EquivariantVectorBundle.trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.trivialRep

#check @TopComb.EquivariantVectorBundle.exists_equivariant_localFrame
/--
info: 'TopComb.EquivariantVectorBundle.exists_equivariant_localFrame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.exists_equivariant_localFrame

#check @TopComb.EquivariantVectorBundle.homBundle
/--
info: 'TopComb.EquivariantVectorBundle.homBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.homBundle

#check @TopComb.EquivariantVectorBundle.continuous_homBundle_iff
/--
info: 'TopComb.EquivariantVectorBundle.continuous_homBundle_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.continuous_homBundle_iff

#check @TopComb.EquivariantVectorBundle.isotypicPart
/--
info: 'TopComb.EquivariantVectorBundle.isotypicPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicPart

#check @TopComb.EquivariantVectorBundle.isLocallyFinite_isotypicPart
/--
info: 'TopComb.EquivariantVectorBundle.isLocallyFinite_isotypicPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isLocallyFinite_isotypicPart

#check @TopComb.EquivariantVectorBundle.isotypicBundle
/--
info: 'TopComb.EquivariantVectorBundle.isotypicBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicBundle

#check @TopComb.EquivariantVectorBundle.isotypicTotal
/--
info: 'TopComb.EquivariantVectorBundle.isotypicTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicTotal

#check @TopComb.EquivariantVectorBundle.isotypicTotal_smul
/--
info: 'TopComb.EquivariantVectorBundle.isotypicTotal_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicTotal_smul

#check @TopComb.EquivariantVectorBundle.linearEquivAt_isotypicTotal
/--
info: 'TopComb.EquivariantVectorBundle.linearEquivAt_isotypicTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.linearEquivAt_isotypicTotal

#check @TopComb.EquivariantVectorBundle.isotypicHomeomorph
/--
info: 'TopComb.EquivariantVectorBundle.isotypicHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicHomeomorph

#check @TopComb.EquivariantVectorBundle.isotypicIso
/--
info: 'TopComb.EquivariantVectorBundle.isotypicIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isotypicIso

#check @Representation.homEval
/--
info: 'Representation.homEval' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.homEval

#check @Representation.isotypicSum
/--
info: 'Representation.isotypicSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.isotypicSum

#check @Representation.bijective_isotypicSum
/--
info: 'Representation.bijective_isotypicSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.bijective_isotypicSum

#check @Representation.finite_nontrivial_intertwiningMap
/--
info: 'Representation.finite_nontrivial_intertwiningMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.finite_nontrivial_intertwiningMap

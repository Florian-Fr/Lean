module

import TopComb.EquivariantHomotopy.StableTheoryLie.Additivity
import TopComb.EquivariantHomotopy.StableTheoryLie.CohomotopySuspension
import TopComb.EquivariantHomotopy.StableTheoryLie.CohomotopyTheory
import TopComb.EquivariantHomotopy.StableTheoryLie.CompactExcision
import TopComb.EquivariantHomotopy.StableTheoryLie.FiniteComparison
import TopComb.EquivariantHomotopy.StableTheoryLie.FiniteTheories
import TopComb.EquivariantHomotopy.StableTheoryLie.HomotopyTheory
import TopComb.EquivariantHomotopy.StableTheoryLie.InducedGraded
import TopComb.EquivariantHomotopy.StableTheoryLie.InducedShear
import TopComb.EquivariantHomotopy.StableTheoryLie.InducedSpaces
import TopComb.EquivariantHomotopy.StableTheoryLie.IntegerDegrees
import TopComb.EquivariantHomotopy.StableTheoryLie.PairTheory
import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationGroup
import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationRing
import TopComb.EquivariantHomotopy.StableTheoryLie.ShiftMaps
import TopComb.EquivariantHomotopy.StableTheoryLie.StableExtension
import TopComb.EquivariantHomotopy.StableTheoryLie.StemAction
import TopComb.EquivariantHomotopy.StableTheoryLie.StemModules
import TopComb.EquivariantHomotopy.StableTheoryLie.SuspensionLinearity
import TopComb.EquivariantHomotopy.StableTheoryLie.Theories
import TopComb.EquivariantHomotopy.StableTheoryLie.VirtualDegrees

/-! Stable equivariant homology and cohomology theories over a class of representations, in
particular for compact Lie groups; tom Dieck, *Transformation Groups*, II (6.8), (6.9), p. 144–146,
and II (8.13), Exercise 9, p. 160. Each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check @TopComb.StableHomologyTheoryOver.unstable_h_zero
/--
info: 'TopComb.StableHomologyTheoryOver.unstable_h_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unstable_h_zero

#check @TopComb.StableHomologyTheoryOver.isHalfExact
/--
info: 'TopComb.StableHomologyTheoryOver.isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.isHalfExact

#check @TopComb.StableHomologyTheoryOver.IsAdditive
/--
info: 'TopComb.StableHomologyTheoryOver.IsAdditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsAdditive

#check @TopComb.StableHomologyTheoryOver.isAdditive_iff
/--
info: 'TopComb.StableHomologyTheoryOver.isAdditive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.isAdditive_iff

#check @TopComb.StableCohomologyTheoryOver.map_eq_zero_of_homotopic_const
/--
info: 'TopComb.StableCohomologyTheoryOver.map_eq_zero_of_homotopic_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.map_eq_zero_of_homotopic_const

#check @TopComb.StableCohomologyTheoryOver.isHalfExact
/--
info: 'TopComb.StableCohomologyTheoryOver.isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.isHalfExact

#check @TopComb.exists_homotopic_finiteRetract
/--
info: 'TopComb.exists_homotopic_finiteRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_finiteRetract

#check @TopComb.StableClassesOver.exists_finiteRetract_eq
/--
info: 'TopComb.StableClassesOver.exists_finiteRetract_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_finiteRetract_eq

#check @TopComb.isAdditive_stableHomotopyTheoryOver
/--
info: 'TopComb.isAdditive_stableHomotopyTheoryOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stableHomotopyTheoryOver

#check @TopComb.stableHomotopyOver
/--
info: 'TopComb.stableHomotopyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyOver

#check @TopComb.isAdditive_stableHomotopyOver
/--
info: 'TopComb.isAdditive_stableHomotopyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stableHomotopyOver

#check @TopComb.stableCohomotopyOver
/--
info: 'TopComb.stableCohomotopyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyOver

#check @TopComb.StableClassesOver.mapHom_sphereSumInv_shift
/--
info: 'TopComb.StableClassesOver.mapHom_sphereSumInv_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_sphereSumInv_shift

#check @TopComb.DegreePairOver.pullSum
/--
info: 'TopComb.DegreePairOver.pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.pullSum

#check @TopComb.DegreePairOver.pullSum_apply
/--
info: 'TopComb.DegreePairOver.pullSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.pullSum_apply

#check @TopComb.DegreePairOver.pullSum_transition
/--
info: 'TopComb.DegreePairOver.pullSum_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.pullSum_transition

#check @TopComb.StableOver.copairOf
/--
info: 'TopComb.StableOver.copairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.copairOf

#check @TopComb.StableOver.degree_copairOf
/--
info: 'TopComb.StableOver.degree_copairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_copairOf

#check @TopComb.StableOver.degree_copairOf_eq
/--
info: 'TopComb.StableOver.degree_copairOf_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_copairOf_eq

#check @TopComb.StableOver.degree_pullSum
/--
info: 'TopComb.StableOver.degree_pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_pullSum

#check @TopComb.StableOver.degree_pullSum_pullSum
/--
info: 'TopComb.StableOver.degree_pullSum_pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_pullSum_pullSum

#check @TopComb.StableOver.cosuspend
/--
info: 'TopComb.StableOver.cosuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspend

#check @TopComb.StableOver.pullSum_cosuspend
/--
info: 'TopComb.StableOver.pullSum_cosuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pullSum_cosuspend

#check @TopComb.StableOver.pullSum_pullSum_cosuspend
/--
info: 'TopComb.StableOver.pullSum_pullSum_cosuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pullSum_pullSum_cosuspend

#check @TopComb.StableOver.transition_eq_of_pullSum
/--
info: 'TopComb.StableOver.transition_eq_of_pullSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.transition_eq_of_pullSum

#check @TopComb.StableOver.classesComap
/--
info: 'TopComb.StableOver.classesComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.classesComap

#check @TopComb.StableOver.classesComap_id
/--
info: 'TopComb.StableOver.classesComap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.classesComap_id

#check @TopComb.StableOver.classesComap_comp
/--
info: 'TopComb.StableOver.classesComap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.classesComap_comp

#check @TopComb.StableOver.transition_classesComap
/--
info: 'TopComb.StableOver.transition_classesComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.transition_classesComap

#check @TopComb.StableOver.cosuspend_naturality
/--
info: 'TopComb.StableOver.cosuspend_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspend_naturality

#check @TopComb.StableOver.pullSum_classesComap
/--
info: 'TopComb.StableOver.pullSum_classesComap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pullSum_classesComap

#check @TopComb.StableOver.transition_eq_of_pullSum₂
/--
info: 'TopComb.StableOver.transition_eq_of_pullSum₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.transition_eq_of_pullSum₂

#check @TopComb.StableOver.cosuspend_prod
/--
info: 'TopComb.StableOver.cosuspend_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspend_prod

#check @TopComb.StableOver.pullSum_twist
/--
info: 'TopComb.StableOver.pullSum_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pullSum_twist

#check @TopComb.StableOver.cosuspend_twist
/--
info: 'TopComb.StableOver.cosuspend_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspend_twist

#check @TopComb.StableOver.cosuspend_congr
/--
info: 'TopComb.StableOver.cosuspend_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspend_congr

#check @TopComb.StableOver.codegreeFunctor
/--
info: 'TopComb.StableOver.codegreeFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.codegreeFunctor

#check @TopComb.StableOver.codegreeFunctor_map_apply
/--
info: 'TopComb.StableOver.codegreeFunctor_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.codegreeFunctor_map_apply

#check @TopComb.StableOver.eqToHom_codegreeFunctor_apply
/--
info: 'TopComb.StableOver.eqToHom_codegreeFunctor_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.eqToHom_codegreeFunctor_apply

#check @TopComb.StableOver.cosuspendHom
/--
info: 'TopComb.StableOver.cosuspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspendHom

#check @TopComb.StableOver.isIso_cosuspendHom
/--
info: 'TopComb.StableOver.isIso_cosuspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.isIso_cosuspendHom

#check @TopComb.StableOver.cosuspendHom_naturality
/--
info: 'TopComb.StableOver.cosuspendHom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspendHom_naturality

#check @TopComb.StableOver.cosuspendHom_prod
/--
info: 'TopComb.StableOver.cosuspendHom_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspendHom_prod

#check @TopComb.StableOver.cosuspendHom_twist
/--
info: 'TopComb.StableOver.cosuspendHom_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspendHom_twist

#check @TopComb.StableOver.cosuspendHom_congr
/--
info: 'TopComb.StableOver.cosuspendHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.cosuspendHom_congr

#check @TopComb.StableOver.codegreeFunctor_exact
/--
info: 'TopComb.StableOver.codegreeFunctor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.codegreeFunctor_exact

#check @TopComb.StableOver.codegreeFunctor_map_eq_of_homotopic
/--
info: 'TopComb.StableOver.codegreeFunctor_map_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.codegreeFunctor_map_eq_of_homotopic

#check @TopComb.stableCohomotopyTheoryOver
/--
info: 'TopComb.stableCohomotopyTheoryOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryOver

#check @TopComb.stableCohomotopyTheoryOverEquiv
/--
info: 'TopComb.stableCohomotopyTheoryOverEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryOverEquiv

#check @TopComb.stableCohomotopyTheoryOverEquiv_map
/--
info: 'TopComb.stableCohomotopyTheoryOverEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryOverEquiv_map

#check @TopComb.StablePairs.exists_invariant_urysohn_of_compactGroup
/--
info: 'TopComb.StablePairs.exists_invariant_urysohn_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.exists_invariant_urysohn_of_compactGroup

#check @TopComb.StablePairs.TrivialInterval
/--
info: 'TopComb.StablePairs.TrivialInterval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.TrivialInterval

#check @TopComb.StablePairs.exists_invariant_urysohn_prod
/--
info: 'TopComb.StablePairs.exists_invariant_urysohn_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.exists_invariant_urysohn_prod

#check @TopComb.StablePairs.orbitNorm
/--
info: 'TopComb.StablePairs.orbitNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.orbitNorm

#check @TopComb.StablePairs.orbitNorm_smul
/--
info: 'TopComb.StablePairs.orbitNorm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.orbitNorm_smul

#check @TopComb.StablePairs.orbitNorm_zero
/--
info: 'TopComb.StablePairs.orbitNorm_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.orbitNorm_zero

#check @TopComb.StablePairs.shrink
/--
info: 'TopComb.StablePairs.shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.shrink

#check @TopComb.StablePairs.ne_zero_of_shrink_eq_zero
/--
info: 'TopComb.StablePairs.ne_zero_of_shrink_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.ne_zero_of_shrink_eq_zero

#check @TopComb.StablePairs.expand
/--
info: 'TopComb.StablePairs.expand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.expand

#check @TopComb.StablePairs.expand_infty
/--
info: 'TopComb.StablePairs.expand_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.expand_infty

#check @TopComb.StablePairs.expand_of_eq
/--
info: 'TopComb.StablePairs.expand_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.expand_of_eq

#check @TopComb.StablePairs.expand_of_ne
/--
info: 'TopComb.StablePairs.expand_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.expand_of_ne

#check @TopComb.StablePairs.continuous_orbitNorm
/--
info: 'TopComb.StablePairs.continuous_orbitNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.continuous_orbitNorm

#check @TopComb.StablePairs.norm_le_orbitNorm
/--
info: 'TopComb.StablePairs.norm_le_orbitNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.norm_le_orbitNorm

#check @TopComb.StablePairs.continuous_shrink
/--
info: 'TopComb.StablePairs.continuous_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.continuous_shrink

#check @TopComb.StablePairs.shrink_le_one
/--
info: 'TopComb.StablePairs.shrink_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.shrink_le_one

#check @TopComb.StablePairs.shrink_nonneg
/--
info: 'TopComb.StablePairs.shrink_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.shrink_nonneg

#check @TopComb.StablePairs.lt_norm_of_expand_eq
/--
info: 'TopComb.StablePairs.lt_norm_of_expand_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.lt_norm_of_expand_eq

#check @TopComb.StablePairs.continuous_expand
/--
info: 'TopComb.StablePairs.continuous_expand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.continuous_expand

#check @TopComb.StablePairs.sphereWhisker
/--
info: 'TopComb.StablePairs.sphereWhisker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.sphereWhisker

#check @TopComb.StablePairs.exists_adapted_of_compactGroup
/--
info: 'TopComb.StablePairs.exists_adapted_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.exists_adapted_of_compactGroup

#check @TopComb.StablePairs.exists_homotopic_comp_of_compactGroup
/--
info: 'TopComb.StablePairs.exists_homotopic_comp_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.exists_homotopic_comp_of_compactGroup

#check @TopComb.StablePairs.homotopic_of_comp_of_compactGroup
/--
info: 'TopComb.StablePairs.homotopic_of_comp_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.homotopic_of_comp_of_compactGroup

#check @TopComb.StablePairs.isCompBijective_inclCone_of_compactGroup
/--
info: 'TopComb.StablePairs.isCompBijective_inclCone_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StablePairs.isCompBijective_inclCone_of_compactGroup

#check @TopComb.StableHomologyTheory.eqToHom_σRep
/--
info: 'TopComb.StableHomologyTheory.eqToHom_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.eqToHom_σRep

#check @TopComb.StableHomologyTheory.eqToHom_σ
/--
info: 'TopComb.StableHomologyTheory.eqToHom_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.eqToHom_σ

#check @TopComb.StableHomologyTheory.add_toRepRing_classOf
/--
info: 'TopComb.StableHomologyTheory.add_toRepRing_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.add_toRepRing_classOf

#check @TopComb.StableHomologyTheory.over
/--
info: 'TopComb.StableHomologyTheory.over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.over

#check @TopComb.StableHomologyTheory.over_unstable
/--
info: 'TopComb.StableHomologyTheory.over_unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.over_unstable

#check @TopComb.StableHomologyTheoryOver.eqToHom_σRep
/--
info: 'TopComb.StableHomologyTheoryOver.eqToHom_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eqToHom_σRep

#check @TopComb.StableHomologyTheoryOver.eqToHom_σ
/--
info: 'TopComb.StableHomologyTheoryOver.eqToHom_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eqToHom_σ

#check @TopComb.StableHomologyTheoryOver.add_topRepGroupEquiv_symm
/--
info: 'TopComb.StableHomologyTheoryOver.add_topRepGroupEquiv_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.add_topRepGroupEquiv_symm

#check @TopComb.StableHomologyTheoryOver.ofTop
/--
info: 'TopComb.StableHomologyTheoryOver.ofTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ofTop

#check @TopComb.StableHomologyTheoryOver.ofTop_unstable
/--
info: 'TopComb.StableHomologyTheoryOver.ofTop_unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ofTop_unstable

#check @TopComb.StableCohomologyTheory.eqToHom_σRep
/--
info: 'TopComb.StableCohomologyTheory.eqToHom_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.eqToHom_σRep

#check @TopComb.StableCohomologyTheory.eqToHom_σ
/--
info: 'TopComb.StableCohomologyTheory.eqToHom_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.eqToHom_σ

#check @TopComb.StableCohomologyTheory.add_toRepRing_classOf
/--
info: 'TopComb.StableCohomologyTheory.add_toRepRing_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.add_toRepRing_classOf

#check @TopComb.StableCohomologyTheory.over
/--
info: 'TopComb.StableCohomologyTheory.over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.over

#check @TopComb.StableCohomologyTheory.over_unstable
/--
info: 'TopComb.StableCohomologyTheory.over_unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.over_unstable

#check @TopComb.StableCohomologyTheoryOver.eqToHom_σRep
/--
info: 'TopComb.StableCohomologyTheoryOver.eqToHom_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eqToHom_σRep

#check @TopComb.StableCohomologyTheoryOver.eqToHom_σ
/--
info: 'TopComb.StableCohomologyTheoryOver.eqToHom_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eqToHom_σ

#check @TopComb.StableCohomologyTheoryOver.add_topRepGroupEquiv_symm
/--
info: 'TopComb.StableCohomologyTheoryOver.add_topRepGroupEquiv_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.add_topRepGroupEquiv_symm

#check @TopComb.StableCohomologyTheoryOver.ofTop
/--
info: 'TopComb.StableCohomologyTheoryOver.ofTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ofTop

#check @TopComb.StableCohomologyTheoryOver.ofTop_unstable
/--
info: 'TopComb.StableCohomologyTheoryOver.ofTop_unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ofTop_unstable

#check @TopComb.DegreePairOver.toPair
/--
info: 'TopComb.DegreePairOver.toPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.toPair

#check @TopComb.topDegreeEquiv
/--
info: 'TopComb.topDegreeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topDegreeEquiv

#check @TopComb.DegreePairOver.degree_toPair
/--
info: 'TopComb.DegreePairOver.degree_toPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.degree_toPair

#check @TopComb.stableHomotopyTheoryOverTopEquiv
/--
info: 'TopComb.stableHomotopyTheoryOverTopEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryOverTopEquiv

#check @TopComb.stableHomotopyTheoryOverTopEquiv_map
/--
info: 'TopComb.stableHomotopyTheoryOverTopEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryOverTopEquiv_map

#check @TopComb.stableCohomotopyTheoryOverTopEquiv
/--
info: 'TopComb.stableCohomotopyTheoryOverTopEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryOverTopEquiv

#check @TopComb.stableCohomotopyTheoryOverTopEquiv_map
/--
info: 'TopComb.stableCohomotopyTheoryOverTopEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryOverTopEquiv_map

#check @TopComb.stableHomotopyPairsFiniteEquiv
/--
info: 'TopComb.stableHomotopyPairsFiniteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyPairsFiniteEquiv

#check @TopComb.stableHomotopyPairsFiniteEquiv_map
/--
info: 'TopComb.stableHomotopyPairsFiniteEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyPairsFiniteEquiv_map

#check @TopComb.StableClassesOver.discreteEquiv_inducedEquivOfIsClosed
/--
info: 'TopComb.StableClassesOver.discreteEquiv_inducedEquivOfIsClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.discreteEquiv_inducedEquivOfIsClosed

#check @TopComb.StableHomologyTheory.over_onStable
/--
info: 'TopComb.StableHomologyTheory.over_onStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.over_onStable

#check @TopComb.StableCohomologyTheory.over_onStable
/--
info: 'TopComb.StableCohomologyTheory.over_onStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.over_onStable

#check @TopComb.StableOver.pairOf
/--
info: 'TopComb.StableOver.pairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pairOf

#check @TopComb.StableOver.degree_pairOf
/--
info: 'TopComb.StableOver.degree_pairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_pairOf

#check @TopComb.StableOver.degree_pushSum
/--
info: 'TopComb.StableOver.degree_pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_pushSum

#check @TopComb.StableOver.degreeSuspend
/--
info: 'TopComb.StableOver.degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeSuspend

#check @TopComb.StableOver.pushSum_degreeSuspend
/--
info: 'TopComb.StableOver.pushSum_degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pushSum_degreeSuspend

#check @TopComb.StableOver.pushSum_pushSum_degreeSuspend
/--
info: 'TopComb.StableOver.pushSum_pushSum_degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pushSum_pushSum_degreeSuspend

#check @TopComb.StableOver.degreeSuspend_naturality
/--
info: 'TopComb.StableOver.degreeSuspend_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeSuspend_naturality

#check @TopComb.StableOver.pushSum_pushSum
/--
info: 'TopComb.StableOver.pushSum_pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.pushSum_pushSum

#check @TopComb.StableOver.repMarking
/--
info: 'TopComb.StableOver.repMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.repMarking

#check @TopComb.StableOver.lineMarking
/--
info: 'TopComb.StableOver.lineMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.lineMarking

#check @TopComb.StableOver.degree_repMarking
/--
info: 'TopComb.StableOver.degree_repMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_repMarking

#check @TopComb.StableOver.degree_lineMarking
/--
info: 'TopComb.StableOver.degree_lineMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_lineMarking

#check @TopComb.StableOver.classesMap
/--
info: 'TopComb.StableOver.classesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.classesMap

#check @TopComb.StableOver.classesMap_id
/--
info: 'TopComb.StableOver.classesMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.classesMap_id

#check @TopComb.StableOver.classesMap_comp
/--
info: 'TopComb.StableOver.classesMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.classesMap_comp

#check @TopComb.StableOver.transition_eq_of_pushSum
/--
info: 'TopComb.StableOver.transition_eq_of_pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.transition_eq_of_pushSum

#check @TopComb.StableOver.degreeSuspend_prod
/--
info: 'TopComb.StableOver.degreeSuspend_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeSuspend_prod

#check @TopComb.StableOver.degreeSuspend_twist
/--
info: 'TopComb.StableOver.degreeSuspend_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeSuspend_twist

#check @TopComb.StableOver.degreeSuspend_congr
/--
info: 'TopComb.StableOver.degreeSuspend_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeSuspend_congr

#check @TopComb.StableOver.degreeFunctor
/--
info: 'TopComb.StableOver.degreeFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeFunctor

#check @TopComb.StableOver.degreeFunctor_map_apply
/--
info: 'TopComb.StableOver.degreeFunctor_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeFunctor_map_apply

#check @TopComb.StableOver.eqToHom_degreeFunctor_apply
/--
info: 'TopComb.StableOver.eqToHom_degreeFunctor_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.eqToHom_degreeFunctor_apply

#check @TopComb.StableOver.degree_add_repMarking
/--
info: 'TopComb.StableOver.degree_add_repMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_add_repMarking

#check @TopComb.StableOver.degree_add_lineMarking
/--
info: 'TopComb.StableOver.degree_add_lineMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_add_lineMarking

#check @TopComb.StableOver.isIso_ofHom_degreeSuspend
/--
info: 'TopComb.StableOver.isIso_ofHom_degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.isIso_ofHom_degreeSuspend

#check @TopComb.StableOver.degree_pairOf_eq
/--
info: 'TopComb.StableOver.degree_pairOf_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_pairOf_eq

#check @TopComb.StableOver.suspendHom
/--
info: 'TopComb.StableOver.suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.suspendHom

#check @TopComb.StableOver.suspendHom_naturality
/--
info: 'TopComb.StableOver.suspendHom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.suspendHom_naturality

#check @TopComb.StableOver.suspendHom_prod
/--
info: 'TopComb.StableOver.suspendHom_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.suspendHom_prod

#check @TopComb.StableOver.suspendHom_twist
/--
info: 'TopComb.StableOver.suspendHom_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.suspendHom_twist

#check @TopComb.StableOver.suspendHom_congr
/--
info: 'TopComb.StableOver.suspendHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.suspendHom_congr

#check @TopComb.StableOver.degreeFunctor_exact
/--
info: 'TopComb.StableOver.degreeFunctor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeFunctor_exact

#check @TopComb.StableOver.degreeFunctor_map_eq_of_homotopic
/--
info: 'TopComb.StableOver.degreeFunctor_map_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degreeFunctor_map_eq_of_homotopic

#check @TopComb.StableOver.isIso_suspendHom
/--
info: 'TopComb.StableOver.isIso_suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.isIso_suspendHom

#check @TopComb.stableHomotopyTheoryOver
/--
info: 'TopComb.stableHomotopyTheoryOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryOver

#check @TopComb.stableHomotopyTheoryOverEquiv
/--
info: 'TopComb.stableHomotopyTheoryOverEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryOverEquiv

#check @TopComb.stableHomotopyTheoryOverEquiv_map
/--
info: 'TopComb.stableHomotopyTheoryOverEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryOverEquiv_map

#check @TopComb.StableClassesOver.bijective_changeHom_unitInflated
/--
info: 'TopComb.StableClassesOver.bijective_changeHom_unitInflated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_changeHom_unitInflated

#check @TopComb.InducedSpace.suspIso
/--
info: 'TopComb.InducedSpace.suspIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.suspIso

#check @TopComb.InducedSpace.suspIso_mk
/--
info: 'TopComb.InducedSpace.suspIso_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.suspIso_mk

#check @TopComb.InducedSpace.suspIso_symm_suspIso
/--
info: 'TopComb.InducedSpace.suspIso_symm_suspIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.suspIso_symm_suspIso

#check @TopComb.InducedSpace.suspIso_suspIso_symm
/--
info: 'TopComb.InducedSpace.suspIso_suspIso_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.suspIso_suspIso_symm

#check @TopComb.InducedSpace.inducedMap_leftInverse
/--
info: 'TopComb.InducedSpace.inducedMap_leftInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedMap_leftInverse

#check @TopComb.StableClassesOver.bijective_changeHom_suspSource
/--
info: 'TopComb.StableClassesOver.bijective_changeHom_suspSource' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_changeHom_suspSource

#check @TopComb.GradedStableClassesOver.inducedHom
/--
info: 'TopComb.GradedStableClassesOver.inducedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.inducedHom

#check @TopComb.GradedStableClassesOver.inducedHom_zero
/--
info: 'TopComb.GradedStableClassesOver.inducedHom_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.inducedHom_zero

#check @TopComb.GradedStableClassesOver.inducedHom_mapHom
/--
info: 'TopComb.GradedStableClassesOver.inducedHom_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.inducedHom_mapHom

#check @TopComb.GradedStableClassesOver.bijective_inducedHom
/--
info: 'TopComb.GradedStableClassesOver.bijective_inducedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.bijective_inducedHom

#check @TopComb.GradedStableClassesOver.inducedEquiv
/--
info: 'TopComb.GradedStableClassesOver.inducedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.inducedEquiv

#check @TopComb.GradedStableClassesOver.inducedEquiv_apply
/--
info: 'TopComb.GradedStableClassesOver.inducedEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.inducedEquiv_apply

#check @TopComb.GradedStableClassesOver.inducedEquivOfIsClosed
/--
info: 'TopComb.GradedStableClassesOver.inducedEquivOfIsClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.inducedEquivOfIsClosed

#check @TopComb.InducedSpace.unit
/--
info: 'TopComb.InducedSpace.unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.unit

#check @TopComb.InducedSpace.unit_apply
/--
info: 'TopComb.InducedSpace.unit_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.unit_apply

#check @TopComb.InducedSpace.continuous_induced_mk₂
/--
info: 'TopComb.InducedSpace.continuous_induced_mk₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.continuous_induced_mk₂

#check @TopComb.InducedSpace.shearAux_wd
/--
info: 'TopComb.InducedSpace.shearAux_wd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.shearAux_wd

#check @TopComb.InducedSpace.shearAuxInduced
/--
info: 'TopComb.InducedSpace.shearAuxInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.shearAuxInduced

#check @TopComb.InducedSpace.shearAuxInduced_mk
/--
info: 'TopComb.InducedSpace.shearAuxInduced_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.shearAuxInduced_mk

#check @TopComb.InducedSpace.shearAuxInduced_of_mem
/--
info: 'TopComb.InducedSpace.shearAuxInduced_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.shearAuxInduced_of_mem

#check @TopComb.InducedSpace.shearAux
/--
info: 'TopComb.InducedSpace.shearAux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.shearAux

#check @TopComb.InducedSpace.shearAux_base
/--
info: 'TopComb.InducedSpace.shearAux_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.shearAux_base

#check @TopComb.InducedSpace.shearAux_mk
/--
info: 'TopComb.InducedSpace.shearAux_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.shearAux_mk

#check @TopComb.InducedSpace.smashInduced
/--
info: 'TopComb.InducedSpace.smashInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInduced

#check @TopComb.InducedSpace.smashInduced_mk
/--
info: 'TopComb.InducedSpace.smashInduced_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInduced_mk

#check @TopComb.InducedSpace.smashInducedUnit
/--
info: 'TopComb.InducedSpace.smashInducedUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInducedUnit

#check @TopComb.InducedSpace.smashInducedUnit_mk
/--
info: 'TopComb.InducedSpace.smashInducedUnit_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInducedUnit_mk

#check @TopComb.InducedSpace.smashInduced_smashInducedUnit
/--
info: 'TopComb.InducedSpace.smashInduced_smashInducedUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInduced_smashInducedUnit

#check @TopComb.InducedSpace.continuousConstSMul_repSuspension
/--
info: 'TopComb.InducedSpace.continuousConstSMul_repSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.continuousConstSMul_repSuspension

#check @TopComb.InducedSpace.inducedSmash
/--
info: 'TopComb.InducedSpace.inducedSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedSmash

#check @TopComb.InducedSpace.inducedSmash_mk
/--
info: 'TopComb.InducedSpace.inducedSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedSmash_mk

#check @TopComb.InducedSpace.smashInduced_inducedSmash
/--
info: 'TopComb.InducedSpace.smashInduced_inducedSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInduced_inducedSmash

#check @TopComb.InducedSpace.inducedSmash_smashInduced
/--
info: 'TopComb.InducedSpace.inducedSmash_smashInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedSmash_smashInduced

#check @TopComb.InducedSpace.smashInducedHomeomorph
/--
info: 'TopComb.InducedSpace.smashInducedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInducedHomeomorph

#check @TopComb.InducedSpace.smashInducedHomeomorph_mk
/--
info: 'TopComb.InducedSpace.smashInducedHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInducedHomeomorph_mk

#check @TopComb.InducedSpace.smashInducedHomeomorph_smul
/--
info: 'TopComb.InducedSpace.smashInducedHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.smashInducedHomeomorph_smul

#check @TopComb.InducedSpace.inducedRestrict
/--
info: 'TopComb.InducedSpace.inducedRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedRestrict

#check @TopComb.InducedSpace.bijective_inducedRestrict
/--
info: 'TopComb.InducedSpace.bijective_inducedRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.bijective_inducedRestrict

#check @TopComb.InducedSpace.inducedRep
/--
info: 'TopComb.InducedSpace.inducedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedRep

#check @TopComb.InducedSpace.bijective_inducedRep
/--
info: 'TopComb.InducedSpace.bijective_inducedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.bijective_inducedRep

#check @TopComb.AdmissibleReps.IsCofinalAlong
/--
info: 'TopComb.AdmissibleReps.IsCofinalAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.IsCofinalAlong

#check @TopComb.AdmissibleReps.isCofinalAlong_continuous
/--
info: 'TopComb.AdmissibleReps.isCofinalAlong_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.isCofinalAlong_continuous

#check @TopComb.StableClassesOver.unitInflated
/--
info: 'TopComb.StableClassesOver.unitInflated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.unitInflated

#check @TopComb.StableClassesOver.inducedHom
/--
info: 'TopComb.StableClassesOver.inducedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedHom

#check @TopComb.StableClassesOver.inducedHom_apply
/--
info: 'TopComb.StableClassesOver.inducedHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedHom_apply

#check @TopComb.StableClassesOver.inducedHom_eq_changeHom
/--
info: 'TopComb.StableClassesOver.inducedHom_eq_changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedHom_eq_changeHom

#check @TopComb.StableClassesOver.inducedHom_stableClassOver
/--
info: 'TopComb.StableClassesOver.inducedHom_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedHom_stableClassOver

#check @TopComb.StableClassesOver.inducedRep_stab
/--
info: 'TopComb.StableClassesOver.inducedRep_stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedRep_stab

#check @TopComb.StableClassesOver.bijective_inducedHom
/--
info: 'TopComb.StableClassesOver.bijective_inducedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_inducedHom

#check @TopComb.StableClassesOver.inducedEquiv
/--
info: 'TopComb.StableClassesOver.inducedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedEquiv

#check @TopComb.StableClassesOver.inducedEquiv_apply
/--
info: 'TopComb.StableClassesOver.inducedEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedEquiv_apply

#check @TopComb.StableClassesOver.inducedEquivOfIsClosed
/--
info: 'TopComb.StableClassesOver.inducedEquivOfIsClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedEquivOfIsClosed

#check @TopComb.StableClassesOver.inducedEquivOfIsClosed_apply
/--
info: 'TopComb.StableClassesOver.inducedEquivOfIsClosed_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedEquivOfIsClosed_apply

#check @TopComb.InducedSpace.inducedMap
/--
info: 'TopComb.InducedSpace.inducedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedMap

#check @TopComb.InducedSpace.inducedMap_mk
/--
info: 'TopComb.InducedSpace.inducedMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.inducedMap_mk

#check @TopComb.StableClassesOver.inducedHom_mapHom
/--
info: 'TopComb.StableClassesOver.inducedHom_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inducedHom_mapHom

#check @TopComb.StableOver.integerPairOver
/--
info: 'TopComb.StableOver.integerPairOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.integerPairOver

#check @TopComb.StableOver.degree_integerPairOver
/--
info: 'TopComb.StableOver.degree_integerPairOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_integerPairOver

#check @TopComb.StableOver.ZeroRep
/--
info: 'TopComb.StableOver.ZeroRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.ZeroRep

#check @TopComb.StableOver.memReal_zeroRep
/--
info: 'TopComb.StableOver.memReal_zeroRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.memReal_zeroRep

#check @TopComb.StableOver.gradedToClassesOver
/--
info: 'TopComb.StableOver.gradedToClassesOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.gradedToClassesOver

#check @TopComb.StableOver.bijective_gradedToClassesOver
/--
info: 'TopComb.StableOver.bijective_gradedToClassesOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.bijective_gradedToClassesOver

#check @TopComb.StableOver.gradedToClassesOver_map
/--
info: 'TopComb.StableOver.gradedToClassesOver_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.gradedToClassesOver_map

#check @TopComb.StableOver.gradedToClassesOver_comap
/--
info: 'TopComb.StableOver.gradedToClassesOver_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.gradedToClassesOver_comap

#check @TopComb.stableHomotopyTheoryOverIntEquiv
/--
info: 'TopComb.stableHomotopyTheoryOverIntEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryOverIntEquiv

#check @TopComb.stableHomotopyTheoryOverIntEquiv_map
/--
info: 'TopComb.stableHomotopyTheoryOverIntEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryOverIntEquiv_map

#check @TopComb.StableOver.degree_integerPairOver_neg
/--
info: 'TopComb.StableOver.degree_integerPairOver_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.degree_integerPairOver_neg

#check @TopComb.stableCohomotopyTheoryOverIntEquiv
/--
info: 'TopComb.stableCohomotopyTheoryOverIntEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryOverIntEquiv

#check @TopComb.stableCohomotopyTheoryOverIntEquiv_map
/--
info: 'TopComb.stableCohomotopyTheoryOverIntEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyTheoryOverIntEquiv_map

#check @TopComb.isAdditive_stableHomologyOver
/--
info: 'TopComb.isAdditive_stableHomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stableHomologyOver

#check @TopComb.StableClassesOver.bijective_mapHom_of_isCompBijective
/--
info: 'TopComb.StableClassesOver.bijective_mapHom_of_isCompBijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_mapHom_of_isCompBijective

#check @TopComb.StableOver.continuousSMul_space
/--
info: 'TopComb.StableOver.continuousSMul_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.continuousSMul_space

#check @TopComb.StableOver.continuousSMul_repSuspension_of_compactGroup
/--
info: 'TopComb.StableOver.continuousSMul_repSuspension_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.continuousSMul_repSuspension_of_compactGroup

#check @TopComb.StableOver.bijective_classesMap_coneSpace
/--
info: 'TopComb.StableOver.bijective_classesMap_coneSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.bijective_classesMap_coneSpace

#check @TopComb.StableOver.bijective_stableHomologyOver
/--
info: 'TopComb.StableOver.bijective_stableHomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableOver.bijective_stableHomologyOver

#check @TopComb.isConeExcisive_stableHomologyOver
/--
info: 'TopComb.isConeExcisive_stableHomologyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConeExcisive_stableHomologyOver

#check @TopComb.stablePairTheoryOver
/--
info: 'TopComb.stablePairTheoryOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stablePairTheoryOver

#check @TopComb.isAdditive_stablePairTheoryOver
/--
info: 'TopComb.isAdditive_stablePairTheoryOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stablePairTheoryOver

#check @TopComb.stablePairTheoryOverSpaceEquiv
/--
info: 'TopComb.stablePairTheoryOverSpaceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stablePairTheoryOverSpaceEquiv

#check @TopComb.stablePairTheoryOverQuotEquiv
/--
info: 'TopComb.stablePairTheoryOverQuotEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stablePairTheoryOverQuotEquiv

#check @TopComb.stableHomotopyPairs
/--
info: 'TopComb.stableHomotopyPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyPairs

#check @TopComb.isAdditive_stableHomotopyPairs
/--
info: 'TopComb.isAdditive_stableHomotopyPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stableHomotopyPairs

#check @TopComb.AdmissibleReps.RepGroup
/--
info: 'TopComb.AdmissibleReps.RepGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.RepGroup

#check @TopComb.AdmissibleReps.classOf
/--
info: 'TopComb.AdmissibleReps.classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classOf

#check @TopComb.AdmissibleReps.classOf_prod
/--
info: 'TopComb.AdmissibleReps.classOf_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classOf_prod

#check @TopComb.AdmissibleReps.classOf_zero
/--
info: 'TopComb.AdmissibleReps.classOf_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classOf_zero

#check @TopComb.AdmissibleReps.classOf_congr
/--
info: 'TopComb.AdmissibleReps.classOf_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classOf_congr

#check @TopComb.AdmissibleReps.classOf_eq_iff
/--
info: 'TopComb.AdmissibleReps.classOf_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classOf_eq_iff

#check @TopComb.AdmissibleReps.exists_eq_classOf_sub
/--
info: 'TopComb.AdmissibleReps.exists_eq_classOf_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.exists_eq_classOf_sub

#check @TopComb.AdmissibleReps.repGroup_hom_ext
/--
info: 'TopComb.AdmissibleReps.repGroup_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.repGroup_hom_ext

#check @TopComb.AdmissibleReps.lift
/--
info: 'TopComb.AdmissibleReps.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.lift

#check @TopComb.AdmissibleReps.lift_classOf
/--
info: 'TopComb.AdmissibleReps.lift_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.lift_classOf

#check @TopComb.AdmissibleReps.repGroupMap
/--
info: 'TopComb.AdmissibleReps.repGroupMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.repGroupMap

#check @TopComb.AdmissibleReps.repGroupMap_classOf
/--
info: 'TopComb.AdmissibleReps.repGroupMap_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.repGroupMap_classOf

#check @TopComb.AdmissibleReps.toRepRing
/--
info: 'TopComb.AdmissibleReps.toRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.toRepRing

#check @TopComb.AdmissibleReps.toRepRing_classOf
/--
info: 'TopComb.AdmissibleReps.toRepRing_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.toRepRing_classOf

#check @TopComb.AdmissibleReps.injective_toRepRing
/--
info: 'TopComb.AdmissibleReps.injective_toRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.injective_toRepRing

#check @TopComb.AdmissibleReps.topRepGroupEquiv
/--
info: 'TopComb.AdmissibleReps.topRepGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.topRepGroupEquiv

#check @TopComb.AdmissibleReps.topRepGroupEquiv_classOf
/--
info: 'TopComb.AdmissibleReps.topRepGroupEquiv_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.topRepGroupEquiv_classOf

#check @TopComb.AdmissibleReps.contLinearMap
/--
info: 'TopComb.AdmissibleReps.contLinearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contLinearMap

#check @TopComb.AdmissibleReps.contLinearMap_smul
/--
info: 'TopComb.AdmissibleReps.contLinearMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contLinearMap_smul

#check @TopComb.AdmissibleReps.contLinearMap_comp
/--
info: 'TopComb.AdmissibleReps.contLinearMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contLinearMap_comp

#check @TopComb.AdmissibleReps.contIsoEquiv
/--
info: 'TopComb.AdmissibleReps.contIsoEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contIsoEquiv

#check @TopComb.AdmissibleReps.contBiprodEquiv
/--
info: 'TopComb.AdmissibleReps.contBiprodEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contBiprodEquiv

#check @TopComb.AdmissibleReps.contBiprodEquiv_smul
/--
info: 'TopComb.AdmissibleReps.contBiprodEquiv_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contBiprodEquiv_smul

#check @TopComb.AdmissibleReps.toContFDRep
/--
info: 'TopComb.AdmissibleReps.toContFDRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.toContFDRep

#check @TopComb.AdmissibleReps.exists_contModel
/--
info: 'TopComb.AdmissibleReps.exists_contModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.exists_contModel

#check @TopComb.AdmissibleReps.contClass
/--
info: 'TopComb.AdmissibleReps.contClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contClass

#check @TopComb.AdmissibleReps.contClass_eq
/--
info: 'TopComb.AdmissibleReps.contClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contClass_eq

#check @TopComb.AdmissibleReps.contRepRingHom
/--
info: 'TopComb.AdmissibleReps.contRepRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contRepRingHom

#check @TopComb.AdmissibleReps.contRepRingHom_of
/--
info: 'TopComb.AdmissibleReps.contRepRingHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contRepRingHom_of

#check @TopComb.AdmissibleReps.contClass_toContFDRep
/--
info: 'TopComb.AdmissibleReps.contClass_toContFDRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contClass_toContFDRep

#check @TopComb.AdmissibleReps.bijective_contRepRingHom
/--
info: 'TopComb.AdmissibleReps.bijective_contRepRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.bijective_contRepRingHom

#check @TopComb.AdmissibleReps.contRepRingEquiv
/--
info: 'TopComb.AdmissibleReps.contRepRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contRepRingEquiv

#check @TopComb.AdmissibleReps.contRepRingEquiv_of_toContFDRep
/--
info: 'TopComb.AdmissibleReps.contRepRingEquiv_of_toContFDRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.contRepRingEquiv_of_toContFDRep

#check @TopComb.AdmissibleReps.MemReal.prod
/--
info: 'TopComb.AdmissibleReps.MemReal.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.MemReal.prod

#check @TopComb.StableClassesOver.shift
/--
info: 'TopComb.StableClassesOver.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.shift

#check @TopComb.StableClassesOver.shift_apply
/--
info: 'TopComb.StableClassesOver.shift_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.shift_apply

#check @TopComb.StableClassesOver.bijective_shift
/--
info: 'TopComb.StableClassesOver.bijective_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_shift

#check @TopComb.StableClassesOver.shift_stableClassOver
/--
info: 'TopComb.StableClassesOver.shift_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.shift_stableClassOver

#check @TopComb.StableClassesOver.shift_shift
/--
info: 'TopComb.StableClassesOver.shift_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.shift_shift

#check @TopComb.StableClassesOver.shift_congr
/--
info: 'TopComb.StableClassesOver.shift_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.shift_congr

#check @TopComb.StableClassesOver.shift_eq_of_homotopic
/--
info: 'TopComb.StableClassesOver.shift_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.shift_eq_of_homotopic

#check @TopComb.StableClassesOver.shift_mapHom
/--
info: 'TopComb.StableClassesOver.shift_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.shift_mapHom

#check @TopComb.StableClassesOver.mapHom_sphereSumMap_shift
/--
info: 'TopComb.StableClassesOver.mapHom_sphereSumMap_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_sphereSumMap_shift

#check @TopComb.IsSuspensionStableOver
/--
info: 'TopComb.IsSuspensionStableOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSuspensionStableOver

#check @TopComb.PointedGSpace.isoSumMap
/--
info: 'TopComb.PointedGSpace.isoSumMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isoSumMap

#check @TopComb.PointedGSpace.suspensionProd_comp_congr
/--
info: 'TopComb.PointedGSpace.suspensionProd_comp_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspensionProd_comp_congr

#check @TopComb.StableExtensionOver
/--
info: 'TopComb.StableExtensionOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver

#check @TopComb.StableExtensionOver.onClasses
/--
info: 'TopComb.StableExtensionOver.onClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onClasses

#check @TopComb.StableExtensionOver.onClasses_stab
/--
info: 'TopComb.StableExtensionOver.onClasses_stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onClasses_stab

#check @TopComb.StableExtensionOver.onStable
/--
info: 'TopComb.StableExtensionOver.onStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable

#check @TopComb.StableExtensionOver.onStable_stableClassOver
/--
info: 'TopComb.StableExtensionOver.onStable_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable_stableClassOver

#check @TopComb.StableExtensionOver.onStable_mk
/--
info: 'TopComb.StableExtensionOver.onStable_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable_mk

#check @TopComb.StableExtensionOver.onStable_comp
/--
info: 'TopComb.StableExtensionOver.onStable_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable_comp

#check @TopComb.StableExtensionOver.onStable_ofMap
/--
info: 'TopComb.StableExtensionOver.onStable_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable_ofMap

#check @TopComb.StableExtensionOver.onStable_mapHom
/--
info: 'TopComb.StableExtensionOver.onStable_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable_mapHom

#check @TopComb.TwoIndex
/--
info: 'TopComb.TwoIndex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoIndex

#check @TopComb.IsActionStable
/--
info: 'TopComb.IsActionStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsActionStable

#check @TopComb.isActionStable_top
/--
info: 'TopComb.isActionStable_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isActionStable_top

#check @TopComb.PointedGSpace.finiteRetract_singleton
/--
info: 'TopComb.PointedGSpace.finiteRetract_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finiteRetract_singleton

#check @TopComb.PointedGSpace.finiteRetract_eq_id
/--
info: 'TopComb.PointedGSpace.finiteRetract_eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finiteRetract_eq_id

#check @TopComb.IsHalfExact.map_wedgeProj_add
/--
info: 'TopComb.IsHalfExact.map_wedgeProj_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfExact.map_wedgeProj_add

#check @TopComb.StableExtensionOver.onStable_add
/--
info: 'TopComb.StableExtensionOver.onStable_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStable_add

#check @TopComb.StableExtensionOver.onStableHom
/--
info: 'TopComb.StableExtensionOver.onStableHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.onStableHom

#check @TopComb.AdmissibleReps.map_classOf_add
/--
info: 'TopComb.AdmissibleReps.map_classOf_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.map_classOf_add

#check @TopComb.StableHomologyTheoryOver.σRep_sum
/--
info: 'TopComb.StableHomologyTheoryOver.σRep_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σRep_sum

#check @TopComb.StableHomologyTheoryOver.extension
/--
info: 'TopComb.StableHomologyTheoryOver.extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.extension

#check @TopComb.StableCohomologyTheoryOver.σRep_sum
/--
info: 'TopComb.StableCohomologyTheoryOver.σRep_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.σRep_sum

#check @TopComb.StableCohomologyTheoryOver.extension
/--
info: 'TopComb.StableCohomologyTheoryOver.extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.extension

#check @TopComb.StableExtensionOver.stemMap
/--
info: 'TopComb.StableExtensionOver.stemMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap

#check @TopComb.StableExtensionOver.stemMap_stemClassOver
/--
info: 'TopComb.StableExtensionOver.stemMap_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap_stemClassOver

#check @TopComb.StableExtensionOver.stemMap_one
/--
info: 'TopComb.StableExtensionOver.stemMap_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap_one

#check @TopComb.StableExtensionOver.stemMap_mul
/--
info: 'TopComb.StableExtensionOver.stemMap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap_mul

#check @TopComb.StableExtensionOver.stemMap_naturality
/--
info: 'TopComb.StableExtensionOver.stemMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap_naturality

#check @TopComb.StableExtensionOver.stemMap_comp_map
/--
info: 'TopComb.StableExtensionOver.stemMap_comp_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap_comp_map

#check @TopComb.StableExtensionOver.stemMap_add
/--
info: 'TopComb.StableExtensionOver.stemMap_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap_add

#check @TopComb.StableExtensionOver.stemMap_zero
/--
info: 'TopComb.StableExtensionOver.stemMap_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtensionOver.stemMap_zero

#check @TopComb.smashSpaceHom
/--
info: 'TopComb.smashSpaceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashSpaceHom

#check @TopComb.StableHomologyTheoryOver.stemModule
/--
info: 'TopComb.StableHomologyTheoryOver.stemModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.stemModule

#check @TopComb.StableHomologyTheoryOver.stem_smul_stemClassOver
/--
info: 'TopComb.StableHomologyTheoryOver.stem_smul_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.stem_smul_stemClassOver

#check @TopComb.StableHomologyTheoryOver.onStable_stem_smul
/--
info: 'TopComb.StableHomologyTheoryOver.onStable_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.onStable_stem_smul

#check @TopComb.StableHomologyTheoryOver.map_stem_smul
/--
info: 'TopComb.StableHomologyTheoryOver.map_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.map_stem_smul

#check @TopComb.StableHomologyTheoryOver.Transformation.comp_onStable
/--
info: 'TopComb.StableHomologyTheoryOver.Transformation.comp_onStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transformation.comp_onStable

#check @TopComb.StableHomologyTheoryOver.Transformation.map_stem_smul
/--
info: 'TopComb.StableHomologyTheoryOver.Transformation.map_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transformation.map_stem_smul

#check @TopComb.StableCohomologyTheoryOver.stemModule
/--
info: 'TopComb.StableCohomologyTheoryOver.stemModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.stemModule

#check @TopComb.StableCohomologyTheoryOver.stem_smul_stemClassOver
/--
info: 'TopComb.StableCohomologyTheoryOver.stem_smul_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.stem_smul_stemClassOver

#check @TopComb.StableCohomologyTheoryOver.onStable_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.onStable_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.onStable_stem_smul

#check @TopComb.StableCohomologyTheoryOver.map_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.map_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.map_stem_smul

#check @TopComb.StableCohomologyTheoryOver.Transformation.comp_onStable
/--
info: 'TopComb.StableCohomologyTheoryOver.Transformation.comp_onStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transformation.comp_onStable

#check @TopComb.StableCohomologyTheoryOver.Transformation.map_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.Transformation.map_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transformation.map_stem_smul

#check @TopComb.StableHomologyTheoryOver.burnsideModule
/--
info: 'TopComb.StableHomologyTheoryOver.burnsideModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.burnsideModule

#check @TopComb.StableHomologyTheoryOver.ofGENR_smul
/--
info: 'TopComb.StableHomologyTheoryOver.ofGENR_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ofGENR_smul

#check @TopComb.StableHomologyTheoryOver.map_burnside_smul
/--
info: 'TopComb.StableHomologyTheoryOver.map_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.map_burnside_smul

#check @TopComb.StableHomologyTheoryOver.Transformation.map_burnside_smul
/--
info: 'TopComb.StableHomologyTheoryOver.Transformation.map_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transformation.map_burnside_smul

#check @TopComb.StableCohomologyTheoryOver.burnsideModule
/--
info: 'TopComb.StableCohomologyTheoryOver.burnsideModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.burnsideModule

#check @TopComb.StableCohomologyTheoryOver.ofGENR_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.ofGENR_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ofGENR_smul

#check @TopComb.StableCohomologyTheoryOver.map_burnside_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.map_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.map_burnside_smul

#check @TopComb.StableCohomologyTheoryOver.Transformation.map_burnside_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.Transformation.map_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transformation.map_burnside_smul

#check @TopComb.sphereSmashClass
/--
info: 'TopComb.sphereSmashClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashClass

#check @TopComb.sphereSmashClass_smashZeroClass
/--
info: 'TopComb.sphereSmashClass_smashZeroClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashClass_smashZeroClass

#check @TopComb.mk_sphereSmashSpace_sphereSum
/--
info: 'TopComb.mk_sphereSmashSpace_sphereSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_sphereSmashSpace_sphereSum

#check @TopComb.stemSystemMap
/--
info: 'TopComb.stemSystemMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSystemMap

#check @TopComb.StableClassesOver.stemAddHom
/--
info: 'TopComb.StableClassesOver.stemAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemAddHom

#check @TopComb.StableClassesOver.stemAddHom_stemClassOver
/--
info: 'TopComb.StableClassesOver.stemAddHom_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemAddHom_stemClassOver

#check @TopComb.StableClassesOver.stemHom
/--
info: 'TopComb.StableClassesOver.stemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemHom

#check @TopComb.StableClassesOver.stemHom_stemClassOver
/--
info: 'TopComb.StableClassesOver.stemHom_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemHom_stemClassOver

#check @TopComb.StableClassesOver.stemHom_sphereZero
/--
info: 'TopComb.StableClassesOver.stemHom_sphereZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemHom_sphereZero

#check @TopComb.StableClassesOver.stemHom_comp
/--
info: 'TopComb.StableClassesOver.stemHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemHom_comp

#check @TopComb.StableClassesOver.mapHom_stemHom_comp
/--
info: 'TopComb.StableClassesOver.mapHom_stemHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_stemHom_comp

#check @TopComb.StableClassesOver.stemModuleOver
/--
info: 'TopComb.StableClassesOver.stemModuleOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemModuleOver

#check @TopComb.StableClassesOver.stemHom_comp_stableClassOver
/--
info: 'TopComb.StableClassesOver.stemHom_comp_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stemHom_comp_stableClassOver

#check @TopComb.StableClassesOver.toStableClasses_stemHom_comp
/--
info: 'TopComb.StableClassesOver.toStableClasses_stemHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.toStableClasses_stemHom_comp

#check @TopComb.IsSuspensionStableOver.obj
/--
info: 'TopComb.IsSuspensionStableOver.obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSuspensionStableOver.obj

#check @TopComb.PointedGSpace.isoSumMap_comp_sphereSmashSpace
/--
info: 'TopComb.PointedGSpace.isoSumMap_comp_sphereSmashSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isoSumMap_comp_sphereSmashSpace

#check @TopComb.StableHomologyTheoryOver.extension_act_comp
/--
info: 'TopComb.StableHomologyTheoryOver.extension_act_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.extension_act_comp

#check @TopComb.StableHomologyTheoryOver.extension_σRep
/--
info: 'TopComb.StableHomologyTheoryOver.extension_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.extension_σRep

#check @TopComb.StableHomologyTheoryOver.extension_σ
/--
info: 'TopComb.StableHomologyTheoryOver.extension_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.extension_σ

#check @TopComb.StableHomologyTheoryOver.stemMap_σRep
/--
info: 'TopComb.StableHomologyTheoryOver.stemMap_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.stemMap_σRep

#check @TopComb.StableHomologyTheoryOver.stemMap_σ
/--
info: 'TopComb.StableHomologyTheoryOver.stemMap_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.stemMap_σ

#check @TopComb.StableHomologyTheoryOver.σRep_stem_smul
/--
info: 'TopComb.StableHomologyTheoryOver.σRep_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σRep_stem_smul

#check @TopComb.StableHomologyTheoryOver.σ_stem_smul
/--
info: 'TopComb.StableHomologyTheoryOver.σ_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σ_stem_smul

#check @TopComb.StableCohomologyTheoryOver.extension_act_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.extension_act_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.extension_act_comp

#check @TopComb.StableCohomologyTheoryOver.extension_σRep
/--
info: 'TopComb.StableCohomologyTheoryOver.extension_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.extension_σRep

#check @TopComb.StableCohomologyTheoryOver.extension_σ
/--
info: 'TopComb.StableCohomologyTheoryOver.extension_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.extension_σ

#check @TopComb.StableCohomologyTheoryOver.stemMap_σRep
/--
info: 'TopComb.StableCohomologyTheoryOver.stemMap_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.stemMap_σRep

#check @TopComb.StableCohomologyTheoryOver.stemMap_σ
/--
info: 'TopComb.StableCohomologyTheoryOver.stemMap_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.stemMap_σ

#check @TopComb.StableCohomologyTheoryOver.σRep_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.σRep_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.σRep_stem_smul

#check @TopComb.StableCohomologyTheoryOver.σ_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.σ_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.σ_stem_smul

#check @TopComb.StableHomologyTheoryOver.σRep_burnside_smul
/--
info: 'TopComb.StableHomologyTheoryOver.σRep_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σRep_burnside_smul

#check @TopComb.StableHomologyTheoryOver.σ_burnside_smul
/--
info: 'TopComb.StableHomologyTheoryOver.σ_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σ_burnside_smul

#check @TopComb.StableCohomologyTheoryOver.σRep_burnside_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.σRep_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.σRep_burnside_smul

#check @TopComb.StableCohomologyTheoryOver.σ_burnside_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.σ_burnside_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.σ_burnside_smul

#check @TopComb.StableHomologyTheoryOver
/--
info: 'TopComb.StableHomologyTheoryOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver

#check @TopComb.StableHomologyTheoryOver.unstable
/--
info: 'TopComb.StableHomologyTheoryOver.unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unstable

#check @TopComb.StableHomologyTheoryOver.Transformation
/--
info: 'TopComb.StableHomologyTheoryOver.Transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transformation

#check @TopComb.StableCohomologyTheoryOver
/--
info: 'TopComb.StableCohomologyTheoryOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver

#check @TopComb.StableCohomologyTheoryOver.unstable
/--
info: 'TopComb.StableCohomologyTheoryOver.unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unstable

#check @TopComb.StableCohomologyTheoryOver.Transformation
/--
info: 'TopComb.StableCohomologyTheoryOver.Transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transformation

#check @TopComb.eqToHom_app_eq_transport
/--
info: 'TopComb.eqToHom_app_eq_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqToHom_app_eq_transport

#check @TopComb.StableHomologyTheoryOver.ofTransport
/--
info: 'TopComb.StableHomologyTheoryOver.ofTransport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ofTransport

#check @TopComb.StableCohomologyTheoryOver.ofTransport
/--
info: 'TopComb.StableCohomologyTheoryOver.ofTransport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ofTransport

#check @TopComb.GradedRepOver
/--
info: 'TopComb.GradedRepOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver

#check @TopComb.SumIsoOver
/--
info: 'TopComb.SumIsoOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIsoOver

#check @TopComb.GradedRepOver.sum
/--
info: 'TopComb.GradedRepOver.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.sum

#check @TopComb.GradedRepOver.toSum
/--
info: 'TopComb.GradedRepOver.toSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.toSum

#check @TopComb.GradedRepOver.memReal
/--
info: 'TopComb.GradedRepOver.memReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.memReal

#check @TopComb.DegreePairOver
/--
info: 'TopComb.DegreePairOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver

#check @TopComb.DegreePairOver.Classes
/--
info: 'TopComb.DegreePairOver.Classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.Classes

#check @TopComb.DegreeHomOver
/--
info: 'TopComb.DegreeHomOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver

#check @TopComb.DegreeHomOver.shift
/--
info: 'TopComb.DegreeHomOver.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver.shift

#check @TopComb.DegreeHomOver.bijective_shift
/--
info: 'TopComb.DegreeHomOver.bijective_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver.bijective_shift

#check @TopComb.DegreeHomOver.shift_eq_of_isIsomorphic
/--
info: 'TopComb.DegreeHomOver.shift_eq_of_isIsomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver.shift_eq_of_isIsomorphic

#check @TopComb.DegreeHomOver.exists_comp
/--
info: 'TopComb.DegreeHomOver.exists_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver.exists_comp

#check @TopComb.DegreeHomOver.shift_eq
/--
info: 'TopComb.DegreeHomOver.shift_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver.shift_eq

#check @TopComb.GradedRepOver.degree
/--
info: 'TopComb.GradedRepOver.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.degree

#check @TopComb.GradedRepOver.degree_add
/--
info: 'TopComb.GradedRepOver.degree_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.degree_add

#check @TopComb.DegreePairOver.degree
/--
info: 'TopComb.DegreePairOver.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.degree

#check @TopComb.DegreePairOver.exists_degree_eq
/--
info: 'TopComb.DegreePairOver.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.exists_degree_eq

#check @TopComb.DegreePairOver.exists_common
/--
info: 'TopComb.DegreePairOver.exists_common' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.exists_common

#check @TopComb.DegreePairOver.transition
/--
info: 'TopComb.DegreePairOver.transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.transition

#check @TopComb.DegreeHomOver.degree_eq
/--
info: 'TopComb.DegreeHomOver.degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver.degree_eq

#check @TopComb.DegreePairOver.transition_spec
/--
info: 'TopComb.DegreePairOver.transition_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.transition_spec

#check @TopComb.DegreePairOver.eq_transition
/--
info: 'TopComb.DegreePairOver.eq_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.eq_transition

#check @TopComb.DegreePairOver.transition_refl
/--
info: 'TopComb.DegreePairOver.transition_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.transition_refl

#check @TopComb.DegreePairOver.transition_trans
/--
info: 'TopComb.DegreePairOver.transition_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.transition_trans

#check @TopComb.DegreePairOver.transition_map
/--
info: 'TopComb.DegreePairOver.transition_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.transition_map

#check @TopComb.MarkingOver
/--
info: 'TopComb.MarkingOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MarkingOver

#check @TopComb.MarkingOver.gr
/--
info: 'TopComb.MarkingOver.gr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MarkingOver.gr

#check @TopComb.DegreePairOver.pushSum
/--
info: 'TopComb.DegreePairOver.pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.pushSum

#check @TopComb.DegreePairOver.pushSum_apply
/--
info: 'TopComb.DegreePairOver.pushSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.pushSum_apply

#check @TopComb.DegreePairOver.pushSum_transition
/--
info: 'TopComb.DegreePairOver.pushSum_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.pushSum_transition

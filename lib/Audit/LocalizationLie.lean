module

import TopComb.EquivariantHomotopy.LocalizationLie.AllSubgroups
import TopComb.EquivariantHomotopy.LocalizationLie.BorelFamilies
import TopComb.EquivariantHomotopy.LocalizationLie.ClassAnnihilators
import TopComb.EquivariantHomotopy.LocalizationLie.CoefficientFamilies
import TopComb.EquivariantHomotopy.LocalizationLie.CofinalInclusions
import TopComb.EquivariantHomotopy.LocalizationLie.CohomologyTriangle
import TopComb.EquivariantHomotopy.LocalizationLie.DirectLimits
import TopComb.EquivariantHomotopy.LocalizationLie.DiscreteFamilies
import TopComb.EquivariantHomotopy.LocalizationLie.EulerActions
import TopComb.EquivariantHomotopy.LocalizationLie.EulerTorsion
import TopComb.EquivariantHomotopy.LocalizationLie.ExactFunctors
import TopComb.EquivariantHomotopy.LocalizationLie.Exhaustion
import TopComb.EquivariantHomotopy.LocalizationLie.FinitisticSpaces
import TopComb.EquivariantHomotopy.LocalizationLie.GysinCollapse
import TopComb.EquivariantHomotopy.LocalizationLie.GysinSequence
import TopComb.EquivariantHomotopy.LocalizationLie.InfiniteRepresentation
import TopComb.EquivariantHomotopy.LocalizationLie.InfiniteSphere
import TopComb.EquivariantHomotopy.LocalizationLie.LocalAction
import TopComb.EquivariantHomotopy.LocalizationLie.LocalPairs
import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationExcision
import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationIso
import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationPairs
import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationSuspension
import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationTheorem
import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationTriangle
import TopComb.EquivariantHomotopy.LocalizationLie.LocalizedAction
import TopComb.EquivariantHomotopy.LocalizationLie.OrbitGauge
import TopComb.EquivariantHomotopy.LocalizationLie.OrbitLayers
import TopComb.EquivariantHomotopy.LocalizationLie.OrbitSphere
import TopComb.EquivariantHomotopy.LocalizationLie.OrbitSphereCofibre
import TopComb.EquivariantHomotopy.LocalizationLie.RepresentationCancellation
import TopComb.EquivariantHomotopy.LocalizationLie.SphereLimit
import TopComb.EquivariantHomotopy.LocalizationLie.ZeroSets

/-! Localization of Borel cohomology and of stable equivariant theories for topological groups, in
particular for compact Lie groups; tom Dieck, *Transformation Groups*, III (3.9)–(3.12), p. 194–195,
and III (3.15), Exercises 2 and 4, p. 197. Each `#print axioms` is guarded to list only
axioms among Lean's three standard axioms. -/

#check @TopComb.isFamilyNumerable_of_top_mem
/--
info: 'TopComb.isFamilyNumerable_of_top_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_of_top_mem

#check @TopComb.isFamilyClassifying_iff_univ
/--
info: 'TopComb.isFamilyClassifying_iff_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_iff_univ

#check @TopComb.isFamilyPair_iff_univ
/--
info: 'TopComb.isFamilyPair_iff_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyPair_iff_univ

#check @TopComb.JoinBorel.ModuleCohomology
/--
info: 'TopComb.JoinBorel.ModuleCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.ModuleCohomology

#check @TopComb.JoinBorel.modulePull
/--
info: 'TopComb.JoinBorel.modulePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.modulePull

#check @TopComb.JoinBorel.baseMul
/--
info: 'TopComb.JoinBorel.baseMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseMul

#check @TopComb.JoinBorel.modulePull_comp
/--
info: 'TopComb.JoinBorel.modulePull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.modulePull_comp

#check @TopComb.JoinBorel.modulePull_id
/--
info: 'TopComb.JoinBorel.modulePull_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.modulePull_id

#check @TopComb.JoinBorel.modulePull_eq_of_homotopic
/--
info: 'TopComb.JoinBorel.modulePull_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.modulePull_eq_of_homotopic

#check @TopComb.JoinBorel.pull_pull_proj
/--
info: 'TopComb.JoinBorel.pull_pull_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pull_pull_proj

#check @TopComb.JoinBorel.modulePull_baseMul
/--
info: 'TopComb.JoinBorel.modulePull_baseMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.modulePull_baseMul

#check @TopComb.JoinBorel.annihilatorFamily
/--
info: 'TopComb.JoinBorel.annihilatorFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.annihilatorFamily

#check @TopComb.JoinBorel.zeroFamily
/--
info: 'TopComb.JoinBorel.zeroFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.zeroFamily

#check @TopComb.JoinBorel.zeroFamily_subset_annihilatorFamily
/--
info: 'TopComb.JoinBorel.zeroFamily_subset_annihilatorFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.zeroFamily_subset_annihilatorFamily

#check @TopComb.JoinBorel.annihilatorFamily_self
/--
info: 'TopComb.JoinBorel.annihilatorFamily_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.annihilatorFamily_self

#check @TopComb.JoinBorel.IsLocalIso
/--
info: 'TopComb.JoinBorel.IsLocalIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsLocalIso

#check @TopComb.JoinBorel.IsModuleTaut
/--
info: 'TopComb.JoinBorel.IsModuleTaut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsModuleTaut

#check @TopComb.JoinBorel.isModuleTaut_of_cofibration
/--
info: 'TopComb.JoinBorel.isModuleTaut_of_cofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isModuleTaut_of_cofibration

#check @TopComb.JoinBorel.isModuleTaut_self_iff
/--
info: 'TopComb.JoinBorel.isModuleTaut_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isModuleTaut_self_iff

#check @TopComb.JoinBorel.kills_range_incl
/--
info: 'TopComb.JoinBorel.kills_range_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.kills_range_incl

#check @TopComb.JoinBorel.exists_denominator
/--
info: 'TopComb.JoinBorel.exists_denominator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_denominator

#check @TopComb.JoinBorel.localization_of_nhds
/--
info: 'TopComb.JoinBorel.localization_of_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localization_of_nhds

#check @TopComb.JoinBorel.exists_image_orbitMap
/--
info: 'TopComb.JoinBorel.exists_image_orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_image_orbitMap

#check @TopComb.JoinBorel.localization_of_orbitCover
/--
info: 'TopComb.JoinBorel.localization_of_orbitCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localization_of_orbitCover

#check @TopComb.JoinBorel.localization_of_relGCWComplex
/--
info: 'TopComb.JoinBorel.localization_of_relGCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localization_of_relGCWComplex

#check @TopComb.ClassLocalization.mul
/--
info: 'TopComb.ClassLocalization.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.mul

#check @TopComb.ClassLocalization.relMul
/--
info: 'TopComb.ClassLocalization.relMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.relMul

#check @TopComb.ClassLocalization.cup
/--
info: 'TopComb.ClassLocalization.cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.cup

#check @TopComb.ClassLocalization.mul_cup
/--
info: 'TopComb.ClassLocalization.mul_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.mul_cup

#check @TopComb.ClassLocalization.pull_mul
/--
info: 'TopComb.ClassLocalization.pull_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.pull_mul

#check @TopComb.ClassLocalization.pull_cup
/--
info: 'TopComb.ClassLocalization.pull_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.pull_cup

#check @TopComb.ClassLocalization.pull_pull
/--
info: 'TopComb.ClassLocalization.pull_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.pull_pull

#check @TopComb.ClassLocalization.pull_id
/--
info: 'TopComb.ClassLocalization.pull_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.pull_id

#check @TopComb.ClassLocalization.rel_relMul
/--
info: 'TopComb.ClassLocalization.rel_relMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.rel_relMul

#check @TopComb.ClassLocalization.forget_relMul
/--
info: 'TopComb.ClassLocalization.forget_relMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.forget_relMul

#check @TopComb.ClassLocalization.relMul_delta
/--
info: 'TopComb.ClassLocalization.relMul_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.relMul_delta

#check @TopComb.ClassLocalization.relMul_relMul_eq_zero
/--
info: 'TopComb.ClassLocalization.relMul_relMul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.relMul_relMul_eq_zero

#check @TopComb.ClassLocalization.relMul_relMul_eq_zero_of_isIso
/--
info: 'TopComb.ClassLocalization.relMul_relMul_eq_zero_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.relMul_relMul_eq_zero_of_isIso

#check @TopComb.ClassLocalization.kernel_and_extension_of_pair
/--
info: 'TopComb.ClassLocalization.kernel_and_extension_of_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.kernel_and_extension_of_pair

#check @TopComb.ClassLocalization.Kills
/--
info: 'TopComb.ClassLocalization.Kills' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.Kills

#check @TopComb.ClassLocalization.Kills.mono
/--
info: 'TopComb.ClassLocalization.Kills.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.Kills.mono

#check @TopComb.ClassLocalization.Kills.comp
/--
info: 'TopComb.ClassLocalization.Kills.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.Kills.comp

#check @TopComb.ClassLocalization.kills_cup_self
/--
info: 'TopComb.ClassLocalization.kills_cup_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.kills_cup_self

#check @TopComb.ClassLocalization.openPair
/--
info: 'TopComb.ClassLocalization.openPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.openPair

#check @TopComb.ClassLocalization.openPairIncl
/--
info: 'TopComb.ClassLocalization.openPairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.openPairIncl

#check @TopComb.ClassLocalization.isIso_openPairIncl
/--
info: 'TopComb.ClassLocalization.isIso_openPairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.isIso_openPairIncl

#check @TopComb.ClassLocalization.kills_range
/--
info: 'TopComb.ClassLocalization.kills_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.kills_range

#check @TopComb.ClassLocalization.kernel_and_extension
/--
info: 'TopComb.ClassLocalization.kernel_and_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.kernel_and_extension

#check @TopComb.ClassLocalization.Kills.union
/--
info: 'TopComb.ClassLocalization.Kills.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.Kills.union

#check @TopComb.ClassLocalization.BaseClass
/--
info: 'TopComb.ClassLocalization.BaseClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.BaseClass

#check @TopComb.ClassLocalization.IsMultiplicativeSet
/--
info: 'TopComb.ClassLocalization.IsMultiplicativeSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.IsMultiplicativeSet

#check @TopComb.ClassLocalization.exists_kernel_and_extension
/--
info: 'TopComb.ClassLocalization.exists_kernel_and_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.exists_kernel_and_extension

#check @TopComb.ClassLocalization.exists_kernel_and_extension_isOpenEmbedding
/--
info: 'TopComb.ClassLocalization.exists_kernel_and_extension_isOpenEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassLocalization.exists_kernel_and_extension_isOpenEmbedding

#check @TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_retract
/--
info: 'TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_retract

#check @TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_field
/--
info: 'TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.annihilatorFamily_eq_zeroFamily_of_field

#check @TopComb.CofinalSequence.nonempty_of_isLieGroup
/--
info: 'TopComb.CofinalSequence.nonempty_of_isLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.nonempty_of_isLieGroup

#check @TopComb.CofinalSequence.continuousSMul
/--
info: 'TopComb.CofinalSequence.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuousSMul

#check @TopComb.CofinalSequence.ofContinuousInjective
/--
info: 'TopComb.CofinalSequence.ofContinuousInjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.ofContinuousInjective

#check @TopComb.CofinalSequence.ofContinuousInjective_iso
/--
info: 'TopComb.CofinalSequence.ofContinuousInjective_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.ofContinuousInjective_iso

#check @TopComb.CofinalSequence.continuousSMul_W
/--
info: 'TopComb.CofinalSequence.continuousSMul_W' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuousSMul_W

#check @TopComb.StableCohomologyTheoryOver.toLocalizedPiece
/--
info: 'TopComb.StableCohomologyTheoryOver.toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toLocalizedPiece

#check @TopComb.StableCohomologyTheoryOver.localizedPieceMap
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedPieceMap

#check @TopComb.StableCohomologyTheoryOver.coe_localizedPieceMap
/--
info: 'TopComb.StableCohomologyTheoryOver.coe_localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.coe_localizedPieceMap

#check @TopComb.StableCohomologyTheoryOver.toLocalizedPiece_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.toLocalizedPiece_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toLocalizedPiece_naturality

#check @TopComb.StableCohomologyTheoryOver.eulerMapAt
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerMapAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerMapAt

#check @TopComb.StableCohomologyTheoryOver.eulerAction_op_ofAt
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerAction_op_ofAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerAction_op_ofAt

#check @TopComb.StableCohomologyTheoryOver.gysinBoundaryAt
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundaryAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundaryAt

#check @TopComb.StableCohomologyTheoryOver.exact_euler_sphereAt
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_euler_sphereAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_euler_sphereAt

#check @TopComb.StableCohomologyTheoryOver.exact_sphere_gysinBoundaryAt
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_sphere_gysinBoundaryAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_sphere_gysinBoundaryAt

#check @TopComb.StableCohomologyTheoryOver.exact_gysinBoundary_eulerAt
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_gysinBoundary_eulerAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_gysinBoundary_eulerAt

#check @TopComb.StableCohomologyTheoryOver.gysinBoundaryAt_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundaryAt_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundaryAt_naturality

#check @TopComb.StableCohomologyTheoryOver.gysinBoundaryAt_gysin
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundaryAt_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundaryAt_gysin

#check @TopComb.StableCohomologyTheoryOver.sphereGroup
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereGroup

#check @TopComb.StableCohomologyTheoryOver.degree_eq
/--
info: 'TopComb.StableCohomologyTheoryOver.degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.degree_eq

#check @TopComb.StableCohomologyTheoryOver.degree_succ
/--
info: 'TopComb.StableCohomologyTheoryOver.degree_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.degree_succ

#check @TopComb.StableCohomologyTheoryOver.gysinStep
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinStep

#check @TopComb.StableCohomologyTheoryOver.of_gysinStep
/--
info: 'TopComb.StableCohomologyTheoryOver.of_gysinStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.of_gysinStep

#check @TopComb.StableCohomologyTheoryOver.gysinTransition
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinTransition

#check @TopComb.StableCohomologyTheoryOver.gysinTransition_self
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinTransition_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinTransition_self

#check @TopComb.StableCohomologyTheoryOver.gysinTransition_succ
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinTransition_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinTransition_succ

#check @TopComb.StableCohomologyTheoryOver.directedSystem_gysinTransition
/--
info: 'TopComb.StableCohomologyTheoryOver.directedSystem_gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.directedSystem_gysinTransition

#check @TopComb.StableCohomologyTheoryOver.SphereLimit
/--
info: 'TopComb.StableCohomologyTheoryOver.SphereLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.SphereLimit

#check @TopComb.StableCohomologyTheoryOver.sphereRes
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereRes

#check @TopComb.StableCohomologyTheoryOver.gysinTransition_sphereRes
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinTransition_sphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinTransition_sphereRes

#check @TopComb.StableCohomologyTheoryOver.gysinBoundary_gysinTransition
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundary_gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundary_gysinTransition

#check @TopComb.StableCohomologyTheoryOver.toSphereLimitAt
/--
info: 'TopComb.StableCohomologyTheoryOver.toSphereLimitAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toSphereLimitAt

#check @TopComb.StableCohomologyTheoryOver.toSphereLimitAt_eulerTransition
/--
info: 'TopComb.StableCohomologyTheoryOver.toSphereLimitAt_eulerTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toSphereLimitAt_eulerTransition

#check @TopComb.StableCohomologyTheoryOver.toSphereLimit
/--
info: 'TopComb.StableCohomologyTheoryOver.toSphereLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toSphereLimit

#check @TopComb.StableCohomologyTheoryOver.toSphereLimit_of
/--
info: 'TopComb.StableCohomologyTheoryOver.toSphereLimit_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toSphereLimit_of

#check @TopComb.StableCohomologyTheoryOver.toSphereLimit_frac
/--
info: 'TopComb.StableCohomologyTheoryOver.toSphereLimit_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toSphereLimit_frac

#check @TopComb.StableCohomologyTheoryOver.sphereLimitBoundary
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereLimitBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereLimitBoundary

#check @TopComb.StableCohomologyTheoryOver.sphereLimitBoundary_of
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereLimitBoundary_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereLimitBoundary_of

#check @TopComb.StableCohomologyTheoryOver.toLocalizedPiece_eq
/--
info: 'TopComb.StableCohomologyTheoryOver.toLocalizedPiece_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toLocalizedPiece_eq

#check @TopComb.StableCohomologyTheoryOver.exact_toLocalizedPiece
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_toLocalizedPiece

#check @TopComb.StableCohomologyTheoryOver.exact_toSphereLimit
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_toSphereLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_toSphereLimit

#check @TopComb.StableCohomologyTheoryOver.exact_sphereLimitBoundary
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_sphereLimitBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_sphereLimitBoundary

#check @TopComb.StableCohomologyTheoryOver.sphereGroupMap
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereGroupMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereGroupMap

#check @TopComb.StableCohomologyTheoryOver.gysinTransition_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinTransition_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinTransition_naturality

#check @TopComb.StableCohomologyTheoryOver.sphereLimitMapAt
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereLimitMapAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereLimitMapAt

#check @TopComb.StableCohomologyTheoryOver.sphereLimitMapAt_gysinTransition
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereLimitMapAt_gysinTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereLimitMapAt_gysinTransition

#check @TopComb.StableCohomologyTheoryOver.sphereLimitMap
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereLimitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereLimitMap

#check @TopComb.StableCohomologyTheoryOver.sphereLimitMap_of
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereLimitMap_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereLimitMap_of

#check @TopComb.StableCohomologyTheoryOver.toSphereLimit_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.toSphereLimit_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toSphereLimit_naturality

#check @TopComb.StableCohomologyTheoryOver.sphereLimitBoundary_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereLimitBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereLimitBoundary_naturality

#check @TopComb.CofinalSequence.V_mem
/--
info: 'TopComb.CofinalSequence.V_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.V_mem

#check @TopComb.CofinalSequence.W_mem
/--
info: 'TopComb.CofinalSequence.W_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.W_mem

#check @TopComb.CofinalSequence.degree
/--
info: 'TopComb.CofinalSequence.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.degree

#check @TopComb.CofinalSequence.classMk_succ
/--
info: 'TopComb.CofinalSequence.classMk_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.classMk_succ

#check @TopComb.CofinalSequence.exists_classMk_eq_add
/--
info: 'TopComb.CofinalSequence.exists_classMk_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.exists_classMk_eq_add

#check @TopComb.StableCohomologyTheoryOver.eulerTransition
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerTransition

#check @TopComb.StableCohomologyTheoryOver.of_eulerTransition
/--
info: 'TopComb.StableCohomologyTheoryOver.of_eulerTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.of_eulerTransition

#check @TopComb.StableCohomologyTheoryOver.of_eulerTransition_succ
/--
info: 'TopComb.StableCohomologyTheoryOver.of_eulerTransition_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.of_eulerTransition_succ

#check @TopComb.StableCohomologyTheoryOver.directLimitEquiv
/--
info: 'TopComb.StableCohomologyTheoryOver.directLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.directLimitEquiv

#check @TopComb.StableCohomologyTheoryOver.directLimitEquiv_of
/--
info: 'TopComb.StableCohomologyTheoryOver.directLimitEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.directLimitEquiv_of

#check @TopComb.StableHomologyTheoryOver.eulerTransition
/--
info: 'TopComb.StableHomologyTheoryOver.eulerTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerTransition

#check @TopComb.StableHomologyTheoryOver.of_eulerTransition
/--
info: 'TopComb.StableHomologyTheoryOver.of_eulerTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.of_eulerTransition

#check @TopComb.StableHomologyTheoryOver.of_eulerTransition_succ
/--
info: 'TopComb.StableHomologyTheoryOver.of_eulerTransition_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.of_eulerTransition_succ

#check @TopComb.StableHomologyTheoryOver.directLimitEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.directLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.directLimitEquiv

#check @TopComb.StableHomologyTheoryOver.directLimitEquiv_of
/--
info: 'TopComb.StableHomologyTheoryOver.directLimitEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.directLimitEquiv_of

#check @TopComb.StableHomologyTheoryOver.push_sphereIncl_susp
/--
info: 'TopComb.StableHomologyTheoryOver.push_sphereIncl_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_sphereIncl_susp

#check @TopComb.StableHomologyTheoryOver.push_spheres_susp
/--
info: 'TopComb.StableHomologyTheoryOver.push_spheres_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_spheres_susp

#check @TopComb.StableHomologyTheoryOver.sphereTransition
/--
info: 'TopComb.StableHomologyTheoryOver.sphereTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.sphereTransition

#check @TopComb.StableHomologyTheoryOver.suspEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.suspEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.suspEquiv

#check @TopComb.StableHomologyTheoryOver.of_suspEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.of_suspEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.of_suspEquiv

#check @TopComb.StableHomologyTheoryOver.of_sphereTransition
/--
info: 'TopComb.StableHomologyTheoryOver.of_sphereTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.of_sphereTransition

#check @TopComb.StableHomologyTheoryOver.suspEquiv_eulerTransition
/--
info: 'TopComb.StableHomologyTheoryOver.suspEquiv_eulerTransition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.suspEquiv_eulerTransition

#check @TopComb.StableHomologyTheoryOver.suspLimitEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.suspLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.suspLimitEquiv

#check @TopComb.StableHomologyTheoryOver.suspLimitEquiv_of
/--
info: 'TopComb.StableHomologyTheoryOver.suspLimitEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.suspLimitEquiv_of

#check @TopComb.StableHomologyTheoryOver.sphereLimitEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.sphereLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.sphereLimitEquiv

#check @TopComb.StableHomologyTheoryOver.sphereLimitEquiv_of
/--
info: 'TopComb.StableHomologyTheoryOver.sphereLimitEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.sphereLimitEquiv_of

#check @TopComb.StableHomologyTheoryOver.sphereLimitEquiv_of_zeroHom
/--
info: 'TopComb.StableHomologyTheoryOver.sphereLimitEquiv_of_zeroHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.sphereLimitEquiv_of_zeroHom

#check @TopComb.JoinBorel.weakClass
/--
info: 'TopComb.JoinBorel.weakClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.weakClass

#check @TopComb.JoinBorel.toWeak
/--
info: 'TopComb.JoinBorel.toWeak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toWeak

#check @TopComb.JoinBorel.bijective_toWeak
/--
info: 'TopComb.JoinBorel.bijective_toWeak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_toWeak

#check @TopComb.JoinBorel.bijective_weakClass
/--
info: 'TopComb.JoinBorel.bijective_weakClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_weakClass

#check @TopComb.JoinBorel.toWeak_modulePull
/--
info: 'TopComb.JoinBorel.toWeak_modulePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toWeak_modulePull

#check @TopComb.JoinBorel.toWeak_baseMul
/--
info: 'TopComb.JoinBorel.toWeak_baseMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toWeak_baseMul

#check @TopComb.JoinBorel.isMultiplicative_image_weakClass
/--
info: 'TopComb.JoinBorel.isMultiplicative_image_weakClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isMultiplicative_image_weakClass

#check @TopComb.JoinBorel.mem_annihilatorFamily_weakClass_iff
/--
info: 'TopComb.JoinBorel.mem_annihilatorFamily_weakClass_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mem_annihilatorFamily_weakClass_iff

#check @TopComb.JoinBorel.isBorelLocalIso_iff
/--
info: 'TopComb.JoinBorel.isBorelLocalIso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isBorelLocalIso_iff

#check @TopComb.JoinBorel.isBorelTaut_iff
/--
info: 'TopComb.JoinBorel.isBorelTaut_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isBorelTaut_iff

#check @TopComb.AdmissibleReps.classMk
/--
info: 'TopComb.AdmissibleReps.classMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classMk

#check @TopComb.AdmissibleReps.exists_classMk_eq
/--
info: 'TopComb.AdmissibleReps.exists_classMk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.exists_classMk_eq

#check @TopComb.AdmissibleReps.rep
/--
info: 'TopComb.AdmissibleReps.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.rep

#check @TopComb.AdmissibleReps.rep_mem
/--
info: 'TopComb.AdmissibleReps.rep_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.rep_mem

#check @TopComb.AdmissibleReps.classMk_rep
/--
info: 'TopComb.AdmissibleReps.classMk_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classMk_rep

#check @TopComb.AdmissibleReps.rep_classMk
/--
info: 'TopComb.AdmissibleReps.rep_classMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.rep_classMk

#check @TopComb.AdmissibleReps.rep_add
/--
info: 'TopComb.AdmissibleReps.rep_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.rep_add

#check @TopComb.AdmissibleReps.rep_zero
/--
info: 'TopComb.AdmissibleReps.rep_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.rep_zero

#check @TopComb.AdmissibleReps.classHom
/--
info: 'TopComb.AdmissibleReps.classHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classHom

#check @TopComb.AdmissibleReps.classHom_classMk
/--
info: 'TopComb.AdmissibleReps.classHom_classMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classHom_classMk

#check @TopComb.GradedMonoidAction.ofRepOver
/--
info: 'TopComb.GradedMonoidAction.ofRepOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.ofRepOver

#check @TopComb.GradedMonoidAction.ofRepOver_op
/--
info: 'TopComb.GradedMonoidAction.ofRepOver_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.ofRepOver_op

#check @TopComb.StableCohomologyTheoryOver.eulerMap
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerMap

#check @TopComb.StableCohomologyTheoryOver.eulerMap_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerMap_naturality

#check @TopComb.StableCohomologyTheoryOver.eulerMap_addBasepoint_eq_zero
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerMap_addBasepoint_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerMap_addBasepoint_eq_zero

#check @TopComb.StableCohomologyTheoryOver.Total
/--
info: 'TopComb.StableCohomologyTheoryOver.Total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Total

#check @TopComb.StableCohomologyTheoryOver.res
/--
info: 'TopComb.StableCohomologyTheoryOver.res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res

#check @TopComb.StableCohomologyTheoryOver.res_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.res_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_comp

#check @TopComb.StableCohomologyTheoryOver.res_id
/--
info: 'TopComb.StableCohomologyTheoryOver.res_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_id

#check @TopComb.StableCohomologyTheoryOver.res_congr
/--
info: 'TopComb.StableCohomologyTheoryOver.res_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_congr

#check @TopComb.StableCohomologyTheoryOver.res_injective
/--
info: 'TopComb.StableCohomologyTheoryOver.res_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_injective

#check @TopComb.StableCohomologyTheoryOver.susp
/--
info: 'TopComb.StableCohomologyTheoryOver.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp

#check @TopComb.StableCohomologyTheoryOver.susp_of
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_of

#check @TopComb.StableCohomologyTheoryOver.res_of
/--
info: 'TopComb.StableCohomologyTheoryOver.res_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_of

#check @TopComb.StableCohomologyTheoryOver.exists_res_of
/--
info: 'TopComb.StableCohomologyTheoryOver.exists_res_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exists_res_of

#check @TopComb.StableCohomologyTheoryOver.susp_injective
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_injective

#check @TopComb.StableCohomologyTheoryOver.susp_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_naturality

#check @TopComb.StableCohomologyTheoryOver.susp_prod
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_prod

#check @TopComb.StableCohomologyTheoryOver.susp_congr
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_congr

#check @TopComb.StableCohomologyTheoryOver.euler
/--
info: 'TopComb.StableCohomologyTheoryOver.euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.euler

#check @TopComb.StableCohomologyTheoryOver.euler_apply
/--
info: 'TopComb.StableCohomologyTheoryOver.euler_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.euler_apply

#check @TopComb.StableCohomologyTheoryOver.euler_of
/--
info: 'TopComb.StableCohomologyTheoryOver.euler_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.euler_of

#check @TopComb.StableCohomologyTheoryOver.euler_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.euler_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.euler_naturality

#check @TopComb.StableCohomologyTheoryOver.euler_congr
/--
info: 'TopComb.StableCohomologyTheoryOver.euler_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.euler_congr

#check @TopComb.StableCohomologyTheoryOver.euler_prod
/--
info: 'TopComb.StableCohomologyTheoryOver.euler_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.euler_prod

#check @TopComb.StableCohomologyTheoryOver.euler_zero
/--
info: 'TopComb.StableCohomologyTheoryOver.euler_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.euler_zero

#check @TopComb.StableCohomologyTheoryOver.eulerAction
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerAction

#check @TopComb.StableCohomologyTheoryOver.eulerAction_op
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerAction_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerAction_op

#check @TopComb.StableCohomologyTheoryOver.eulerAction_deg
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerAction_deg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerAction_deg

#check @TopComb.StableCohomologyTheoryOver.res_op
/--
info: 'TopComb.StableCohomologyTheoryOver.res_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_op

#check @TopComb.StableHomologyTheoryOver.map_eq_zero_of_homotopic_const
/--
info: 'TopComb.StableHomologyTheoryOver.map_eq_zero_of_homotopic_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.map_eq_zero_of_homotopic_const

#check @TopComb.StableHomologyTheoryOver.eulerMap
/--
info: 'TopComb.StableHomologyTheoryOver.eulerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerMap

#check @TopComb.StableHomologyTheoryOver.eulerMap_comp_σRep
/--
info: 'TopComb.StableHomologyTheoryOver.eulerMap_comp_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerMap_comp_σRep

#check @TopComb.StableHomologyTheoryOver.eulerMap_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.eulerMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerMap_naturality

#check @TopComb.StableHomologyTheoryOver.eulerMap_addBasepoint_eq_zero
/--
info: 'TopComb.StableHomologyTheoryOver.eulerMap_addBasepoint_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerMap_addBasepoint_eq_zero

#check @TopComb.StableHomologyTheoryOver.Total
/--
info: 'TopComb.StableHomologyTheoryOver.Total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Total

#check @TopComb.StableHomologyTheoryOver.push
/--
info: 'TopComb.StableHomologyTheoryOver.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push

#check @TopComb.StableHomologyTheoryOver.push_comp
/--
info: 'TopComb.StableHomologyTheoryOver.push_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_comp

#check @TopComb.StableHomologyTheoryOver.push_id
/--
info: 'TopComb.StableHomologyTheoryOver.push_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_id

#check @TopComb.StableHomologyTheoryOver.push_congr
/--
info: 'TopComb.StableHomologyTheoryOver.push_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_congr

#check @TopComb.StableHomologyTheoryOver.push_injective
/--
info: 'TopComb.StableHomologyTheoryOver.push_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_injective

#check @TopComb.StableHomologyTheoryOver.push_of
/--
info: 'TopComb.StableHomologyTheoryOver.push_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_of

#check @TopComb.StableHomologyTheoryOver.exists_push_of
/--
info: 'TopComb.StableHomologyTheoryOver.exists_push_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exists_push_of

#check @TopComb.StableHomologyTheoryOver.susp
/--
info: 'TopComb.StableHomologyTheoryOver.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp

#check @TopComb.StableHomologyTheoryOver.susp_of
/--
info: 'TopComb.StableHomologyTheoryOver.susp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_of

#check @TopComb.StableHomologyTheoryOver.susp_injective
/--
info: 'TopComb.StableHomologyTheoryOver.susp_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_injective

#check @TopComb.StableHomologyTheoryOver.susp_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.susp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_naturality

#check @TopComb.StableHomologyTheoryOver.susp_prod
/--
info: 'TopComb.StableHomologyTheoryOver.susp_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_prod

#check @TopComb.StableHomologyTheoryOver.susp_congr
/--
info: 'TopComb.StableHomologyTheoryOver.susp_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_congr

#check @TopComb.StableHomologyTheoryOver.euler
/--
info: 'TopComb.StableHomologyTheoryOver.euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler

#check @TopComb.StableHomologyTheoryOver.euler_of
/--
info: 'TopComb.StableHomologyTheoryOver.euler_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_of

#check @TopComb.StableHomologyTheoryOver.susp_euler
/--
info: 'TopComb.StableHomologyTheoryOver.susp_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_euler

#check @TopComb.StableHomologyTheoryOver.euler_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.euler_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_naturality

#check @TopComb.StableHomologyTheoryOver.euler_congr
/--
info: 'TopComb.StableHomologyTheoryOver.euler_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_congr

#check @TopComb.StableHomologyTheoryOver.euler_prod'
/--
info: 'TopComb.StableHomologyTheoryOver.euler_prod'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_prod'

#check @TopComb.StableHomologyTheoryOver.euler_prod
/--
info: 'TopComb.StableHomologyTheoryOver.euler_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_prod

#check @TopComb.StableHomologyTheoryOver.euler_zero
/--
info: 'TopComb.StableHomologyTheoryOver.euler_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_zero

#check @TopComb.StableHomologyTheoryOver.eulerAction
/--
info: 'TopComb.StableHomologyTheoryOver.eulerAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerAction

#check @TopComb.StableHomologyTheoryOver.eulerAction_op
/--
info: 'TopComb.StableHomologyTheoryOver.eulerAction_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerAction_op

#check @TopComb.StableHomologyTheoryOver.eulerAction_deg
/--
info: 'TopComb.StableHomologyTheoryOver.eulerAction_deg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerAction_deg

#check @TopComb.StableHomologyTheoryOver.push_op
/--
info: 'TopComb.StableHomologyTheoryOver.push_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_op

#check @TopComb.StableHomologyTheoryOver.isConeExact
/--
info: 'TopComb.StableHomologyTheoryOver.isConeExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.isConeExact

#check @TopComb.StableHomologyTheoryOver.IsAdditive.isWedgeAdditive
/--
info: 'TopComb.StableHomologyTheoryOver.IsAdditive.isWedgeAdditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsAdditive.isWedgeAdditive

#check @TopComb.StableHomologyTheoryOver.eulerTorsion
/--
info: 'TopComb.StableHomologyTheoryOver.eulerTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.eulerTorsion

#check @TopComb.StableHomologyTheoryOver.mem_eulerTorsion_iff
/--
info: 'TopComb.StableHomologyTheoryOver.mem_eulerTorsion_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.mem_eulerTorsion_iff

#check @TopComb.StableHomologyTheoryOver.mem_eulerTorsion_iff_op
/--
info: 'TopComb.StableHomologyTheoryOver.mem_eulerTorsion_iff_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.mem_eulerTorsion_iff_op

#check @TopComb.StableHomologyTheoryOver.map_mem_eulerTorsion
/--
info: 'TopComb.StableHomologyTheoryOver.map_mem_eulerTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.map_mem_eulerTorsion

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.subsingleton_localized
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.subsingleton_localized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.subsingleton_localized

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_retract
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_retract

#check @TopComb.StableHomologyTheoryOver.exists_op_of
/--
info: 'TopComb.StableHomologyTheoryOver.exists_op_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exists_op_of

#check @TopComb.StableHomologyTheoryOver.mem_eulerTorsion_of_exact
/--
info: 'TopComb.StableHomologyTheoryOver.mem_eulerTorsion_of_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.mem_eulerTorsion_of_exact

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_exact
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_exact

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.line
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.line

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.cone
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.cone

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_map
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_map

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_fibres
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_fibres

#check @TopComb.IsConeExact
/--
info: 'TopComb.IsConeExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact

#check @TopComb.IsWedgeAdditive
/--
info: 'TopComb.IsWedgeAdditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeAdditive

#check @TopComb.IsConeExact.map_apply_id
/--
info: 'TopComb.IsConeExact.map_apply_id' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.map_apply_id

#check @TopComb.IsConeExact.map_apply_comp
/--
info: 'TopComb.IsConeExact.map_apply_comp' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.map_apply_comp

#check @TopComb.IsConeExact.map_apply_congr
/--
info: 'TopComb.IsConeExact.map_apply_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.map_apply_congr

#check @TopComb.IsConeExact.bijective_map_of_homotopic
/--
info: 'TopComb.IsConeExact.bijective_map_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.bijective_map_of_homotopic

#check @TopComb.IsConeExact.map_apply_eq_zero
/--
info: 'TopComb.IsConeExact.map_apply_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.map_apply_eq_zero

#check @TopComb.IsConeExact.exact_map_coneIncl
/--
info: 'TopComb.IsConeExact.exact_map_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.exact_map_coneIncl

#check @TopComb.IsConeExact.exact_coneIncl_collapse
/--
info: 'TopComb.IsConeExact.exact_coneIncl_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.exact_coneIncl_collapse

#check @TopComb.IsConeExact.exact_collapse_suspension
/--
info: 'TopComb.IsConeExact.exact_collapse_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.exact_collapse_suspension

#check @TopComb.IsConeExact.bijective_map_familyConeHom
/--
info: 'TopComb.IsConeExact.bijective_map_familyConeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.bijective_map_familyConeHom

#check @TopComb.IsConeExact.map_familyConeHom_pointHom
/--
info: 'TopComb.IsConeExact.map_familyConeHom_pointHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.map_familyConeHom_pointHom

#check @TopComb.IsConeExact.exact_proj_point
/--
info: 'TopComb.IsConeExact.exact_proj_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.exact_proj_point

#check @TopComb.IsConeExact.map_familyBoundaryHom
/--
info: 'TopComb.IsConeExact.map_familyBoundaryHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.map_familyBoundaryHom

#check @TopComb.IsConeExact.exact_point_familyBoundary
/--
info: 'TopComb.IsConeExact.exact_point_familyBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.exact_point_familyBoundary

#check @TopComb.IsConeExact.exact_familyBoundary_lineProj
/--
info: 'TopComb.IsConeExact.exact_familyBoundary_lineProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.exact_familyBoundary_lineProj

#check @TopComb.IsConeExact.bijective_map_smashHom_of_isFamilyExcisive
/--
info: 'TopComb.IsConeExact.bijective_map_smashHom_of_isFamilyExcisive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConeExact.bijective_map_smashHom_of_isFamilyExcisive

#check @TopComb.IsWedgeAdditive.sigma_induction
/--
info: 'TopComb.IsWedgeAdditive.sigma_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeAdditive.sigma_induction

#check @TopComb.continuous_of_norm_le_of_continuousOn
/--
info: 'TopComb.continuous_of_norm_le_of_continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_norm_le_of_continuousOn

#check @TopComb.exists_le_ne_zero_of_finsum_le
/--
info: 'TopComb.exists_le_ne_zero_of_finsum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_le_ne_zero_of_finsum_le

#check @TopComb.exists_equivariantMap_common_zeros_of_forall
/--
info: 'TopComb.exists_equivariantMap_common_zeros_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_common_zeros_of_forall

#check @TopComb.ComplexRep.exists_smul_norm_le_one
/--
info: 'TopComb.ComplexRep.exists_smul_norm_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.exists_smul_norm_le_one

#check @TopComb.IsFamilyNumerable.exists_exhaustion_of_countable
/--
info: 'TopComb.IsFamilyNumerable.exists_exhaustion_of_countable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.exists_exhaustion_of_countable

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.slabSum
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.slabSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.slabSum

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_exhaustion
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_exhaustion

#check @TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_isFamilyNumerable
/--
info: 'TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.IsEulerAcyclic.of_isFamilyNumerable

#check @TopComb.nonempty_equivariantMap_of_orbitType_eq
/--
info: 'TopComb.nonempty_equivariantMap_of_orbitType_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantMap_of_orbitType_eq

#check @TopComb.exists_finite_orbitCover_of_finitistic
/--
info: 'TopComb.exists_finite_orbitCover_of_finitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_orbitCover_of_finitistic

#check @TopComb.exists_invariant_separation
/--
info: 'TopComb.exists_invariant_separation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_separation

#check @TopComb.JoinBorel.localization_of_isEquivariantlyFinitistic
/--
info: 'TopComb.JoinBorel.localization_of_isEquivariantlyFinitistic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localization_of_isEquivariantlyFinitistic

#check @TopComb.OrbitSphereCofibre.exists_orbitGauge_le
/--
info: 'TopComb.OrbitSphereCofibre.exists_orbitGauge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.exists_orbitGauge_le

#check @TopComb.OrbitSphereCofibre.excess
/--
info: 'TopComb.OrbitSphereCofibre.excess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.excess

#check @TopComb.OrbitSphereCofibre.continuous_excess
/--
info: 'TopComb.OrbitSphereCofibre.continuous_excess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_excess

#check @TopComb.OrbitSphereCofibre.collapseFun
/--
info: 'TopComb.OrbitSphereCofibre.collapseFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.collapseFun

#check @TopComb.OrbitSphereCofibre.continuous_collapseFun
/--
info: 'TopComb.OrbitSphereCofibre.continuous_collapseFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_collapseFun

#check @TopComb.OrbitSphereCofibre.excess_smul
/--
info: 'TopComb.OrbitSphereCofibre.excess_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.excess_smul

#check @TopComb.OrbitSphereCofibre.orbitDirElim_smul
/--
info: 'TopComb.OrbitSphereCofibre.orbitDirElim_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.orbitDirElim_smul

#check @TopComb.OrbitSphereCofibre.collapse
/--
info: 'TopComb.OrbitSphereCofibre.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.collapse

#check @TopComb.OrbitSphereCofibre.collapse_pt
/--
info: 'TopComb.OrbitSphereCofibre.collapse_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.collapse_pt

#check @TopComb.OrbitSphereCofibre.collapse_naturality
/--
info: 'TopComb.OrbitSphereCofibre.collapse_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.collapse_naturality

#check @TopComb.OrbitSphereCofibre.collapse_comp_proj
/--
info: 'TopComb.OrbitSphereCofibre.collapse_comp_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.collapse_comp_proj

#check @TopComb.OrbitSphereCofibre.target
/--
info: 'TopComb.OrbitSphereCofibre.target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.target

#check @TopComb.OrbitSphereCofibre.compressFun
/--
info: 'TopComb.OrbitSphereCofibre.compressFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.compressFun

#check @TopComb.OrbitSphereCofibre.compressFun_of_nonpos
/--
info: 'TopComb.OrbitSphereCofibre.compressFun_of_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.compressFun_of_nonpos

#check @TopComb.OrbitSphereCofibre.compressFun_of_fade
/--
info: 'TopComb.OrbitSphereCofibre.compressFun_of_fade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.compressFun_of_fade

#check @TopComb.OrbitSphereCofibre.compressFun_of_le
/--
info: 'TopComb.OrbitSphereCofibre.compressFun_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.compressFun_of_le

#check @TopComb.OrbitSphereCofibre.compressFun_of_ge
/--
info: 'TopComb.OrbitSphereCofibre.compressFun_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.compressFun_of_ge

#check @TopComb.OrbitSphereCofibre.compressFun_pt
/--
info: 'TopComb.OrbitSphereCofibre.compressFun_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.compressFun_pt

#check @TopComb.OrbitSphereCofibre.compressFun_smul
/--
info: 'TopComb.OrbitSphereCofibre.compressFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.compressFun_smul

#check @TopComb.OrbitSphereCofibre.homotopic_of_compressFun
/--
info: 'TopComb.OrbitSphereCofibre.homotopic_of_compressFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.homotopic_of_compressFun

#check @TopComb.OrbitSphereCofibre.shrinkFun
/--
info: 'TopComb.OrbitSphereCofibre.shrinkFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.shrinkFun

#check @TopComb.OrbitSphereCofibre.continuous_shrinkFun
/--
info: 'TopComb.OrbitSphereCofibre.continuous_shrinkFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_shrinkFun

#check @TopComb.OrbitSphereCofibre.shrinkFun_smul
/--
info: 'TopComb.OrbitSphereCofibre.shrinkFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.shrinkFun_smul

#check @TopComb.OrbitSphereCofibre.shrink
/--
info: 'TopComb.OrbitSphereCofibre.shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.shrink

#check @TopComb.OrbitSphereCofibre.homotopic_shrink
/--
info: 'TopComb.OrbitSphereCofibre.homotopic_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.homotopic_shrink

#check @TopComb.OrbitSphereCofibre.suspension_boundary_mk
/--
info: 'TopComb.OrbitSphereCofibre.suspension_boundary_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.suspension_boundary_mk

#check @TopComb.OrbitSphereCofibre.boundary_collapse_mk
/--
info: 'TopComb.OrbitSphereCofibre.boundary_collapse_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.boundary_collapse_mk

#check @TopComb.OrbitSphereCofibre.boundary_comp_collapse
/--
info: 'TopComb.OrbitSphereCofibre.boundary_comp_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.boundary_comp_collapse

#check @TopComb.StableCohomologyTheoryOver.map_op_comp_apply
/--
info: 'TopComb.StableCohomologyTheoryOver.map_op_comp_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.map_op_comp_apply

#check @TopComb.StableCohomologyTheoryOver.map_op_id_apply
/--
info: 'TopComb.StableCohomologyTheoryOver.map_op_id_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.map_op_id_apply

#check @TopComb.StableCohomologyTheoryOver.map_op_congr
/--
info: 'TopComb.StableCohomologyTheoryOver.map_op_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.map_op_congr

#check @TopComb.StableCohomologyTheoryOver.bijective_map_op_of_homotopic
/--
info: 'TopComb.StableCohomologyTheoryOver.bijective_map_op_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.bijective_map_op_of_homotopic

#check @TopComb.StableCohomologyTheoryOver.map_op_apply_eq_zero
/--
info: 'TopComb.StableCohomologyTheoryOver.map_op_apply_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.map_op_apply_eq_zero

#check @TopComb.StableCohomologyTheoryOver.inclCone
/--
info: 'TopComb.StableCohomologyTheoryOver.inclCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.inclCone

#check @TopComb.StableCohomologyTheoryOver.collapseCone
/--
info: 'TopComb.StableCohomologyTheoryOver.collapseCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.collapseCone

#check @TopComb.StableCohomologyTheoryOver.lineMap
/--
info: 'TopComb.StableCohomologyTheoryOver.lineMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineMap

#check @TopComb.StableCohomologyTheoryOver.exact_map_cone
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_map_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_map_cone

#check @TopComb.StableCohomologyTheoryOver.exact_coneToLine
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_coneToLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_coneToLine

#check @TopComb.StableCohomologyTheoryOver.exact_lineMap
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_lineMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_lineMap

#check @TopComb.StableCohomologyTheoryOver.lineSusp
/--
info: 'TopComb.StableCohomologyTheoryOver.lineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineSusp

#check @TopComb.StableCohomologyTheoryOver.lineSusp_of
/--
info: 'TopComb.StableCohomologyTheoryOver.lineSusp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineSusp_of

#check @TopComb.StableCohomologyTheoryOver.lineSusp_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.lineSusp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineSusp_naturality

#check @TopComb.StableCohomologyTheoryOver.lineSusp_susp
/--
info: 'TopComb.StableCohomologyTheoryOver.lineSusp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineSusp_susp

#check @TopComb.StableCohomologyTheoryOver.sphereObj
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereObj

#check @TopComb.StableCohomologyTheoryOver.sphereProj
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereProj

#check @TopComb.StableCohomologyTheoryOver.sphereMap
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereMap

#check @TopComb.StableCohomologyTheoryOver.boundaryHom
/--
info: 'TopComb.StableCohomologyTheoryOver.boundaryHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.boundaryHom

#check @TopComb.StableCohomologyTheoryOver.bijective_map_toCone
/--
info: 'TopComb.StableCohomologyTheoryOver.bijective_map_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.bijective_map_toCone

#check @TopComb.StableCohomologyTheoryOver.exact_zeroHom_sphereProj
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_zeroHom_sphereProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_zeroHom_sphereProj

#check @TopComb.StableCohomologyTheoryOver.exact_boundary_zeroHom
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_boundary_zeroHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_boundary_zeroHom

#check @TopComb.StableCohomologyTheoryOver.exact_lineMap_boundary
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_lineMap_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_lineMap_boundary

#check @TopComb.StableCohomologyTheoryOver.gysinBoundary
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundary

#check @TopComb.StableCohomologyTheoryOver.gysinBoundary_comp_σRep
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundary_comp_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundary_comp_σRep

#check @TopComb.StableCohomologyTheoryOver.exact_sphere_gysinBoundary
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_sphere_gysinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_sphere_gysinBoundary

#check @TopComb.StableCohomologyTheoryOver.exact_gysinBoundary_euler
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_gysinBoundary_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_gysinBoundary_euler

#check @TopComb.StableCohomologyTheoryOver.exact_euler_sphere
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_euler_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_euler_sphere

#check @TopComb.StableCohomologyTheoryOver.susp_gysinBoundary
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_gysinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_gysinBoundary

#check @TopComb.StableCohomologyTheoryOver.collapseHom
/--
info: 'TopComb.StableCohomologyTheoryOver.collapseHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.collapseHom

#check @TopComb.StableCohomologyTheoryOver.gysin
/--
info: 'TopComb.StableCohomologyTheoryOver.gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysin

#check @TopComb.StableCohomologyTheoryOver.gysin_apply
/--
info: 'TopComb.StableCohomologyTheoryOver.gysin_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysin_apply

#check @TopComb.StableCohomologyTheoryOver.gysinMap
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinMap

#check @TopComb.StableCohomologyTheoryOver.gysin_of
/--
info: 'TopComb.StableCohomologyTheoryOver.gysin_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysin_of

#check @TopComb.StableCohomologyTheoryOver.gysin_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.gysin_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysin_naturality

#check @TopComb.StableCohomologyTheoryOver.gysin_sphereRes
/--
info: 'TopComb.StableCohomologyTheoryOver.gysin_sphereRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysin_sphereRes

#check @TopComb.StableCohomologyTheoryOver.res_boundaryHom_gysin
/--
info: 'TopComb.StableCohomologyTheoryOver.res_boundaryHom_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_boundaryHom_gysin

#check @TopComb.StableCohomologyTheoryOver.gysinBoundary_gysin
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundary_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundary_gysin

#check @TopComb.StableCohomologyTheoryOver.gysinBoundary_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.gysinBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.gysinBoundary_naturality

#check @TopComb.CofinalSequence.exists_embedding_of_cancel
/--
info: 'TopComb.CofinalSequence.exists_embedding_of_cancel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.exists_embedding_of_cancel

#check @TopComb.CofinalSequence.exists_shift_of_cancel
/--
info: 'TopComb.CofinalSequence.exists_shift_of_cancel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.exists_shift_of_cancel

#check @TopComb.CofinalSequence.continuousSMul_block
/--
info: 'TopComb.CofinalSequence.continuousSMul_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuousSMul_block

#check @TopComb.CofinalSequence.continuousSMul_union_of_compactSpace
/--
info: 'TopComb.CofinalSequence.continuousSMul_union_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuousSMul_union_of_compactSpace

#check @TopComb.CofinalSequence.orbitNorm
/--
info: 'TopComb.CofinalSequence.orbitNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm

#check @TopComb.CofinalSequence.orbitNorm_eq_sum
/--
info: 'TopComb.CofinalSequence.orbitNorm_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_eq_sum

#check @TopComb.CofinalSequence.orbitNorm_nonneg
/--
info: 'TopComb.CofinalSequence.orbitNorm_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_nonneg

#check @TopComb.CofinalSequence.orbitNorm_smul
/--
info: 'TopComb.CofinalSequence.orbitNorm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_smul

#check @TopComb.CofinalSequence.orbitNorm_real_smul
/--
info: 'TopComb.CofinalSequence.orbitNorm_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_real_smul

#check @TopComb.CofinalSequence.orbitNorm_zero
/--
info: 'TopComb.CofinalSequence.orbitNorm_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_zero

#check @TopComb.CofinalSequence.eq_zero_of_orbitNorm
/--
info: 'TopComb.CofinalSequence.eq_zero_of_orbitNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.eq_zero_of_orbitNorm

#check @TopComb.CofinalSequence.orbitNorm_pos
/--
info: 'TopComb.CofinalSequence.orbitNorm_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_pos

#check @TopComb.CofinalSequence.continuous_orbitNorm
/--
info: 'TopComb.CofinalSequence.continuous_orbitNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuous_orbitNorm

#check @TopComb.CofinalSequence.orbitSphere
/--
info: 'TopComb.CofinalSequence.orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitSphere

#check @TopComb.CofinalSequence.mem_orbitSphere_iff
/--
info: 'TopComb.CofinalSequence.mem_orbitSphere_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.mem_orbitSphere_iff

#check @TopComb.CofinalSequence.ne_zero_of_mem_orbitSphere
/--
info: 'TopComb.CofinalSequence.ne_zero_of_mem_orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.ne_zero_of_mem_orbitSphere

#check @TopComb.CofinalSequence.orbitNormalize
/--
info: 'TopComb.CofinalSequence.orbitNormalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNormalize

#check @TopComb.CofinalSequence.orbitNormalize_congr
/--
info: 'TopComb.CofinalSequence.orbitNormalize_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNormalize_congr

#check @TopComb.CofinalSequence.orbitNormalize_smul
/--
info: 'TopComb.CofinalSequence.orbitNormalize_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNormalize_smul

#check @TopComb.CofinalSequence.orbitNormalize_coe
/--
info: 'TopComb.CofinalSequence.orbitNormalize_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNormalize_coe

#check @TopComb.CofinalSequence.continuous_orbitNormalize
/--
info: 'TopComb.CofinalSequence.continuous_orbitNormalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuous_orbitNormalize

#check @TopComb.CofinalSequence.subgroupContractible_orbitSphere
/--
info: 'TopComb.CofinalSequence.subgroupContractible_orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.subgroupContractible_orbitSphere

#check @TopComb.CofinalSequence.isFamilyNumerable_orbitSphere
/--
info: 'TopComb.CofinalSequence.isFamilyNumerable_orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyNumerable_orbitSphere

#check @TopComb.CofinalSequence.orbitDisk
/--
info: 'TopComb.CofinalSequence.orbitDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitDisk

#check @TopComb.CofinalSequence.orbitUnionPair
/--
info: 'TopComb.CofinalSequence.orbitUnionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitUnionPair

#check @TopComb.CofinalSequence.orbitDiskPoint
/--
info: 'TopComb.CofinalSequence.orbitDiskPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitDiskPoint

#check @TopComb.CofinalSequence.orbitVector
/--
info: 'TopComb.CofinalSequence.orbitVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitVector

#check @TopComb.CofinalSequence.orbitVector_orbitDiskPoint
/--
info: 'TopComb.CofinalSequence.orbitVector_orbitDiskPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitVector_orbitDiskPoint

#check @TopComb.CofinalSequence.orbitNorm_orbitVector_le
/--
info: 'TopComb.CofinalSequence.orbitNorm_orbitVector_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_orbitVector_le

#check @TopComb.CofinalSequence.mem_orbitUnionPair_sub
/--
info: 'TopComb.CofinalSequence.mem_orbitUnionPair_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.mem_orbitUnionPair_sub

#check @TopComb.CofinalSequence.orbitVector_smul
/--
info: 'TopComb.CofinalSequence.orbitVector_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitVector_smul

#check @TopComb.CofinalSequence.orbitVector_injective
/--
info: 'TopComb.CofinalSequence.orbitVector_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitVector_injective

#check @TopComb.CofinalSequence.continuous_orbitVector
/--
info: 'TopComb.CofinalSequence.continuous_orbitVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuous_orbitVector

#check @TopComb.CofinalSequence.continuous_orbitDiskPoint
/--
info: 'TopComb.CofinalSequence.continuous_orbitDiskPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuous_orbitDiskPoint

#check @TopComb.CofinalSequence.isFamilyClassifying_orbitDisk
/--
info: 'TopComb.CofinalSequence.isFamilyClassifying_orbitDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyClassifying_orbitDisk

#check @TopComb.CofinalSequence.isFamilyClassifying_orbitSphere
/--
info: 'TopComb.CofinalSequence.isFamilyClassifying_orbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyClassifying_orbitSphere

#check @TopComb.CofinalSequence.isGCofibration_orbitUnionPair
/--
info: 'TopComb.CofinalSequence.isGCofibration_orbitUnionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isGCofibration_orbitUnionPair

#check @TopComb.CofinalSequence.isFamilyPair_orbitUnionPair
/--
info: 'TopComb.CofinalSequence.isFamilyPair_orbitUnionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyPair_orbitUnionPair

#check @TopComb.CofinalSequence.orbitInclScale
/--
info: 'TopComb.CofinalSequence.orbitInclScale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitInclScale

#check @TopComb.CofinalSequence.orbitInclScale_pos
/--
info: 'TopComb.CofinalSequence.orbitInclScale_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitInclScale_pos

#check @TopComb.CofinalSequence.orbitNorm_orbitInclScale_le
/--
info: 'TopComb.CofinalSequence.orbitNorm_orbitInclScale_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitNorm_orbitInclScale_le

#check @TopComb.CofinalSequence.continuous_orbitInclScale
/--
info: 'TopComb.CofinalSequence.continuous_orbitInclScale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuous_orbitInclScale

#check @TopComb.CofinalSequence.orbitInclPair
/--
info: 'TopComb.CofinalSequence.orbitInclPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitInclPair

#check @TopComb.CofinalSequence.orbitVector_orbitInclPair
/--
info: 'TopComb.CofinalSequence.orbitVector_orbitInclPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.orbitVector_orbitInclPair

#check @TopComb.CofinalSequence.smul_orbitDiskPoint_zero
/--
info: 'TopComb.CofinalSequence.smul_orbitDiskPoint_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.smul_orbitDiskPoint_zero

#check @TopComb.StableHomologyTheoryOver.orbitSphereUnionEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.orbitSphereUnionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.orbitSphereUnionEquiv

#check @TopComb.StableHomologyTheoryOver.orbitSphereUnionEquiv_of
/--
info: 'TopComb.StableHomologyTheoryOver.orbitSphereUnionEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.orbitSphereUnionEquiv_of

#check @TopComb.StableHomologyTheoryOver.push_prodHom_injective
/--
info: 'TopComb.StableHomologyTheoryOver.push_prodHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_prodHom_injective

#check @TopComb.StableHomologyTheoryOver.euler_susp
/--
info: 'TopComb.StableHomologyTheoryOver.euler_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_susp

#check @TopComb.StableHomologyTheoryOver.susp_op
/--
info: 'TopComb.StableHomologyTheoryOver.susp_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_op

#check @TopComb.StableHomologyTheoryOver.lineSusp
/--
info: 'TopComb.StableHomologyTheoryOver.lineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineSusp

#check @TopComb.StableHomologyTheoryOver.lineSusp_of
/--
info: 'TopComb.StableHomologyTheoryOver.lineSusp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineSusp_of

#check @TopComb.StableHomologyTheoryOver.lineSusp_bijective
/--
info: 'TopComb.StableHomologyTheoryOver.lineSusp_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineSusp_bijective

#check @TopComb.StableHomologyTheoryOver.lineSusp_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.lineSusp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineSusp_naturality

#check @TopComb.StableHomologyTheoryOver.susp_lineSusp
/--
info: 'TopComb.StableHomologyTheoryOver.susp_lineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_lineSusp

#check @TopComb.StableHomologyTheoryOver.euler_lineSusp
/--
info: 'TopComb.StableHomologyTheoryOver.euler_lineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.euler_lineSusp

#check @TopComb.StableHomologyTheoryOver.lineSusp_op
/--
info: 'TopComb.StableHomologyTheoryOver.lineSusp_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineSusp_op

#check @TopComb.StableHomologyTheoryOver.bijective_euler_of_retraction
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_euler_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_euler_of_retraction

#check @TopComb.StableHomologyTheoryOver.localized_hom_ext
/--
info: 'TopComb.StableHomologyTheoryOver.localized_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localized_hom_ext

#check @TopComb.StableHomologyTheoryOver.toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheoryOver.toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.toLocalizedPiece

#check @TopComb.StableHomologyTheoryOver.coe_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheoryOver.coe_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.coe_toLocalizedPiece

#check @TopComb.StableHomologyTheoryOver.toLocalizedPiece_bijective
/--
info: 'TopComb.StableHomologyTheoryOver.toLocalizedPiece_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.toLocalizedPiece_bijective

#check @TopComb.StableHomologyTheoryOver.localizedPieceMap
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPieceMap

#check @TopComb.StableHomologyTheoryOver.coe_localizedPieceMap
/--
info: 'TopComb.StableHomologyTheoryOver.coe_localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.coe_localizedPieceMap

#check @TopComb.StableHomologyTheoryOver.localizedPieceMap_id
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPieceMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPieceMap_id

#check @TopComb.StableHomologyTheoryOver.localizedPieceMap_comp
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPieceMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPieceMap_comp

#check @TopComb.StableHomologyTheoryOver.localizedPieceMap_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPieceMap_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPieceMap_toLocalizedPiece

#check @TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap

#check @TopComb.gaugePair
/--
info: 'TopComb.gaugePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePair

#check @TopComb.gaugePairEquiv
/--
info: 'TopComb.gaugePairEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairEquiv

#check @TopComb.continuous_gaugePair_fst
/--
info: 'TopComb.continuous_gaugePair_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_gaugePair_fst

#check @TopComb.continuous_gaugePair_snd
/--
info: 'TopComb.continuous_gaugePair_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_gaugePair_snd

#check @TopComb.mem_gaugePair_sub
/--
info: 'TopComb.mem_gaugePair_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_gaugePair_sub

#check @TopComb.isGHaloRetract_gaugePair
/--
info: 'TopComb.isGHaloRetract_gaugePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGHaloRetract_gaugePair

#check @TopComb.isFamilyNumerable_gaugePair
/--
info: 'TopComb.isFamilyNumerable_gaugePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_gaugePair

#check @TopComb.IsFamilyPair.nonempty_hom_gaugePair
/--
info: 'TopComb.IsFamilyPair.nonempty_hom_gaugePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.nonempty_hom_gaugePair

#check @TopComb.gaugePairFun
/--
info: 'TopComb.gaugePairFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairFun

#check @TopComb.gaugePairFun_infty
/--
info: 'TopComb.gaugePairFun_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairFun_infty

#check @TopComb.gaugePairFun_mk
/--
info: 'TopComb.gaugePairFun_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairFun_mk

#check @TopComb.gaugePairFun_pt
/--
info: 'TopComb.gaugePairFun_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairFun_pt

#check @TopComb.gaugePairFun_smul
/--
info: 'TopComb.gaugePairFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairFun_smul

#check @TopComb.continuous_gaugePairFun
/--
info: 'TopComb.continuous_gaugePairFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_gaugePairFun

#check @TopComb.gaugePairSmash
/--
info: 'TopComb.gaugePairSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairSmash

#check @TopComb.gaugePairZero
/--
info: 'TopComb.gaugePairZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairZero

#check @TopComb.zeroSection_comp_gaugePairSmash
/--
info: 'TopComb.zeroSection_comp_gaugePairSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSection_comp_gaugePairSmash

#check @TopComb.gaugePairSmash_comp_map
/--
info: 'TopComb.gaugePairSmash_comp_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugePairSmash_comp_map

#check @TopComb.homotopic_gaugePairSmash
/--
info: 'TopComb.homotopic_gaugePairSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_gaugePairSmash

#check @TopComb.IsFamilyPair.exists_retraction_zeroSection_of_isLieGroup
/--
info: 'TopComb.IsFamilyPair.exists_retraction_zeroSection_of_isLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.exists_retraction_zeroSection_of_isLieGroup

#check @TopComb.StableHomologyTheoryOver.bijective_euler_relSmash
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_euler_relSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_euler_relSmash

#check @TopComb.isFamilyExcisive_localizedSub_of_isTopologicalGroup
/--
info: 'TopComb.isFamilyExcisive_localizedSub_of_isTopologicalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyExcisive_localizedSub_of_isTopologicalGroup

#check @TopComb.StableHomologyTheoryOver.bijective_map_smashHom_localizedSub
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_map_smashHom_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_map_smashHom_localizedSub

#check @TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap_localizedSub
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap_localizedSub

#check @TopComb.AdmissibleReps.countable_continuous_of_isLieGroup
/--
info: 'TopComb.AdmissibleReps.countable_continuous_of_isLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.countable_continuous_of_isLieGroup

#check @TopComb.StableHomologyTheoryOver.isEulerAcyclic_sub
/--
info: 'TopComb.StableHomologyTheoryOver.isEulerAcyclic_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.isEulerAcyclic_sub

#check @TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap_pointHom
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap_pointHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap_pointHom

#check @TopComb.StableHomologyTheoryOver.bijective_toLocalizedPiece_smashObj
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_toLocalizedPiece_smashObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_toLocalizedPiece_smashObj

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv

#check @TopComb.StableHomologyTheoryOver.toLocalizedPiece_localizationFamilyEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.toLocalizedPiece_localizationFamilyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.toLocalizedPiece_localizationFamilyEquiv

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_toLocalizedPiece

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_naturality

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_congr
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_congr

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_unique
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_unique

#check @TopComb.StableHomologyTheoryOver.exact_localizedPieceMap
/--
info: 'TopComb.StableHomologyTheoryOver.exact_localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_localizedPieceMap

#check @TopComb.StableHomologyTheoryOver.localizedLineEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.localizedLineEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedLineEquiv

#check @TopComb.StableHomologyTheoryOver.coe_localizedLineEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.coe_localizedLineEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.coe_localizedLineEquiv

#check @TopComb.StableHomologyTheoryOver.pairBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.pairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.pairBoundary

#check @TopComb.StableHomologyTheoryOver.localizedPairBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPairBoundary

#check @TopComb.StableHomologyTheoryOver.bijective_smashLineTwistHom
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_smashLineTwistHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_smashLineTwistHom

#check @TopComb.StableHomologyTheoryOver.familyLineEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.familyLineEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.familyLineEquiv

#check @TopComb.StableHomologyTheoryOver.familyPairBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.familyPairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.familyPairBoundary

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_pairBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_pairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_pairBoundary

#check @TopComb.StableHomologyTheoryOver.localizedPairBoundary_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPairBoundary_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPairBoundary_toLocalizedPiece

#check @TopComb.StableHomologyTheoryOver.exact_localized_coneIncl
/--
info: 'TopComb.StableHomologyTheoryOver.exact_localized_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_localized_coneIncl

#check @TopComb.StableHomologyTheoryOver.exact_localized_pairBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.exact_localized_pairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_localized_pairBoundary

#check @TopComb.StableHomologyTheoryOver.exact_localizedPairBoundary_map
/--
info: 'TopComb.StableHomologyTheoryOver.exact_localizedPairBoundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_localizedPairBoundary_map

#check @TopComb.StableHomologyTheoryOver.exact_family_coneIncl
/--
info: 'TopComb.StableHomologyTheoryOver.exact_family_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_family_coneIncl

#check @TopComb.StableHomologyTheoryOver.exact_familyPairBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.exact_familyPairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_familyPairBoundary

#check @TopComb.StableHomologyTheoryOver.exact_familyPairBoundary_map
/--
info: 'TopComb.StableHomologyTheoryOver.exact_familyPairBoundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_familyPairBoundary_map

#check @TopComb.StableHomologyTheoryOver.localizedSusp
/--
info: 'TopComb.StableHomologyTheoryOver.localizedSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedSusp

#check @TopComb.StableHomologyTheoryOver.localizedSusp_frac
/--
info: 'TopComb.StableHomologyTheoryOver.localizedSusp_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedSusp_frac

#check @TopComb.StableHomologyTheoryOver.localizedLineSusp
/--
info: 'TopComb.StableHomologyTheoryOver.localizedLineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedLineSusp

#check @TopComb.StableHomologyTheoryOver.localizedLineSusp_frac
/--
info: 'TopComb.StableHomologyTheoryOver.localizedLineSusp_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedLineSusp_frac

#check @TopComb.StableHomologyTheoryOver.localizedSusp_bijective
/--
info: 'TopComb.StableHomologyTheoryOver.localizedSusp_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedSusp_bijective

#check @TopComb.StableHomologyTheoryOver.localizedLineSusp_bijective
/--
info: 'TopComb.StableHomologyTheoryOver.localizedLineSusp_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedLineSusp_bijective

#check @TopComb.StableHomologyTheoryOver.localizedSusp_mem
/--
info: 'TopComb.StableHomologyTheoryOver.localizedSusp_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedSusp_mem

#check @TopComb.StableHomologyTheoryOver.localizedLineSusp_mem
/--
info: 'TopComb.StableHomologyTheoryOver.localizedLineSusp_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedLineSusp_mem

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_shift
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_shift

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_susp
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_susp

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_lineSusp
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_lineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_lineSusp

#check @AddSubmonoid.within
/--
info: 'AddSubmonoid.within' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AddSubmonoid.within

#check @TopComb.StableCohomologyTheoryOver.Localized
/--
info: 'TopComb.StableCohomologyTheoryOver.Localized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Localized

#check @TopComb.StableCohomologyTheoryOver.localizedPiece
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedPiece

#check @TopComb.StableCohomologyTheoryOver.localizedRes
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedRes

#check @TopComb.StableCohomologyTheoryOver.localizedRes_frac
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedRes_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedRes_frac

#check @TopComb.StableCohomologyTheoryOver.localizedRes_id
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedRes_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedRes_id

#check @TopComb.StableCohomologyTheoryOver.localizedRes_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedRes_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedRes_comp

#check @TopComb.StableCohomologyTheoryOver.localizedRes_congr
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedRes_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedRes_congr

#check @TopComb.StableCohomologyTheoryOver.toLocalized
/--
info: 'TopComb.StableCohomologyTheoryOver.toLocalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toLocalized

#check @TopComb.StableCohomologyTheoryOver.toLocalized_mem
/--
info: 'TopComb.StableCohomologyTheoryOver.toLocalized_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toLocalized_mem

#check @TopComb.StableCohomologyTheoryOver.toLocalized_eq_zero_iff
/--
info: 'TopComb.StableCohomologyTheoryOver.toLocalized_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toLocalized_eq_zero_iff

#check @TopComb.StableCohomologyTheoryOver.bijective_denominator_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.bijective_denominator_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.bijective_denominator_smul

#check @TopComb.StableCohomologyTheoryOver.bijective_localizedRes_of_map
/--
info: 'TopComb.StableCohomologyTheoryOver.bijective_localizedRes_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.bijective_localizedRes_of_map

#check @TopComb.StableCohomologyTheoryOver.bijective_localizedRes_sub
/--
info: 'TopComb.StableCohomologyTheoryOver.bijective_localizedRes_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.bijective_localizedRes_sub

#check @TopComb.StableCohomologyTheoryOver.bijective_localizedRes_localizedSub
/--
info: 'TopComb.StableCohomologyTheoryOver.bijective_localizedRes_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.bijective_localizedRes_localizedSub

#check @TopComb.StableCohomologyTheoryOver.localizedPieceEquiv
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedPieceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedPieceEquiv

#check @TopComb.StableCohomologyTheoryOver.coe_localizedPieceEquiv
/--
info: 'TopComb.StableCohomologyTheoryOver.coe_localizedPieceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.coe_localizedPieceEquiv

#check @TopComb.StableHomologyTheoryOver.Localized
/--
info: 'TopComb.StableHomologyTheoryOver.Localized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Localized

#check @TopComb.StableHomologyTheoryOver.localizedPiece
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPiece

#check @TopComb.StableHomologyTheoryOver.localizedPush
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPush

#check @TopComb.StableHomologyTheoryOver.localizedPush_frac
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPush_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPush_frac

#check @TopComb.StableHomologyTheoryOver.localizedPush_id
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPush_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPush_id

#check @TopComb.StableHomologyTheoryOver.localizedPush_comp
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPush_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPush_comp

#check @TopComb.StableHomologyTheoryOver.localizedPush_congr
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPush_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPush_congr

#check @TopComb.StableHomologyTheoryOver.toLocalized
/--
info: 'TopComb.StableHomologyTheoryOver.toLocalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.toLocalized

#check @TopComb.StableHomologyTheoryOver.toLocalized_mem
/--
info: 'TopComb.StableHomologyTheoryOver.toLocalized_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.toLocalized_mem

#check @TopComb.StableHomologyTheoryOver.toLocalized_eq_zero_iff
/--
info: 'TopComb.StableHomologyTheoryOver.toLocalized_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.toLocalized_eq_zero_iff

#check @TopComb.StableHomologyTheoryOver.bijective_denominator_smul
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_denominator_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_denominator_smul

#check @TopComb.StableHomologyTheoryOver.susp_bijective
/--
info: 'TopComb.StableHomologyTheoryOver.susp_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.susp_bijective

#check @TopComb.StableHomologyTheoryOver.bijective_localizedPush_of_map
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_localizedPush_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_localizedPush_of_map

#check @TopComb.StableHomologyTheoryOver.bijective_localizedPush_sub
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_localizedPush_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_localizedPush_sub

#check @TopComb.StableHomologyTheoryOver.bijective_localizedPush_localizedSub
/--
info: 'TopComb.StableHomologyTheoryOver.bijective_localizedPush_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.bijective_localizedPush_localizedSub

#check @TopComb.StableHomologyTheoryOver.localizedPieceEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.localizedPieceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizedPieceEquiv

#check @TopComb.StableHomologyTheoryOver.coe_localizedPieceEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.coe_localizedPieceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.coe_localizedPieceEquiv

#check @TopComb.StableHomologyTheoryOver.lineEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.lineEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineEquiv

#check @TopComb.StableHomologyTheoryOver.localizationBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.localizationBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationBoundary

#check @TopComb.StableHomologyTheoryOver.σ_localizationBoundary
/--
info: 'TopComb.StableHomologyTheoryOver.σ_localizationBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σ_localizationBoundary

#check @TopComb.StableHomologyTheoryOver.exact_proj_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheoryOver.exact_proj_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_proj_toLocalizedPiece

#check @TopComb.StableHomologyTheoryOver.exact_toLocalizedPiece_boundary
/--
info: 'TopComb.StableHomologyTheoryOver.exact_toLocalizedPiece_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_toLocalizedPiece_boundary

#check @TopComb.StableHomologyTheoryOver.exact_boundary_proj
/--
info: 'TopComb.StableHomologyTheoryOver.exact_boundary_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_boundary_proj

#check @TopComb.StableHomologyTheoryOver.localizationBoundary_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.localizationBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationBoundary_naturality

#check @TopComb.StableCohomologyTheoryOver.susp_bijective
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_bijective

#check @TopComb.StableCohomologyTheoryOver.sphereOp
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp

#check @TopComb.StableCohomologyTheoryOver.susp_sphereOp
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_sphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_sphereOp

#check @TopComb.StableCohomologyTheoryOver.exists_sphereOp_of
/--
info: 'TopComb.StableCohomologyTheoryOver.exists_sphereOp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exists_sphereOp_of

#check @TopComb.StableCohomologyTheoryOver.sphereOp_congr
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp_congr

#check @TopComb.StableCohomologyTheoryOver.sphereOp_id
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp_id

#check @TopComb.StableCohomologyTheoryOver.sphereOp_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp_comp

#check @TopComb.StableCohomologyTheoryOver.sphereOp_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp_naturality

#check @TopComb.StableCohomologyTheoryOver.susp_euler_comm
/--
info: 'TopComb.StableCohomologyTheoryOver.susp_euler_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.susp_euler_comm

#check @TopComb.StableCohomologyTheoryOver.sphereOp_euler
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp_euler

#check @TopComb.StableCohomologyTheoryOver.sphereOp_op
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp_op

#check @TopComb.StableCohomologyTheoryOver.sphereOp_eq_euler
/--
info: 'TopComb.StableCohomologyTheoryOver.sphereOp_eq_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.sphereOp_eq_euler

#check @TopComb.StableCohomologyTheoryOver.localizedSphereOp
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedSphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedSphereOp

#check @TopComb.StableCohomologyTheoryOver.localizedSphereOp_frac
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedSphereOp_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedSphereOp_frac

#check @TopComb.StableCohomologyTheoryOver.localizedSphereOp_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedSphereOp_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedSphereOp_naturality

#check @TopComb.StableCohomologyTheoryOver.localizedSphereOp_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedSphereOp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedSphereOp_comp

#check @TopComb.StableCohomologyTheoryOver.bijective_localizedSphereOp
/--
info: 'TopComb.StableCohomologyTheoryOver.bijective_localizedSphereOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.bijective_localizedSphereOp

#check @TopComb.StableCohomologyTheoryOver.eulerMap_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.eulerMap_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.eulerMap_stem_smul

#check @TopComb.StableCohomologyTheoryOver.scalar_op
/--
info: 'TopComb.StableCohomologyTheoryOver.scalar_op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.scalar_op

#check @TopComb.StableCohomologyTheoryOver.localizedStemModule
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedStemModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedStemModule

#check @TopComb.StableCohomologyTheoryOver.coe_stem_smul_frac
/--
info: 'TopComb.StableCohomologyTheoryOver.coe_stem_smul_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.coe_stem_smul_frac

#check @TopComb.StableCohomologyTheoryOver.toLocalizedPiece_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.toLocalizedPiece_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.toLocalizedPiece_stem_smul

#check @TopComb.StableCohomologyTheoryOver.localizedPieceMap_stem_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.localizedPieceMap_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.localizedPieceMap_stem_smul

#check @TopComb.ComplexRep.orbitMap
/--
info: 'TopComb.ComplexRep.orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitMap

#check @TopComb.ComplexRep.continuous_orbitMap
/--
info: 'TopComb.ComplexRep.continuous_orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_orbitMap

#check @TopComb.ComplexRep.orbitGauge
/--
info: 'TopComb.ComplexRep.orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge

#check @TopComb.ComplexRep.continuous_orbitGauge
/--
info: 'TopComb.ComplexRep.continuous_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_orbitGauge

#check @TopComb.ComplexRep.norm_smul_le_orbitGauge
/--
info: 'TopComb.ComplexRep.norm_smul_le_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.norm_smul_le_orbitGauge

#check @TopComb.ComplexRep.orbitGauge_le
/--
info: 'TopComb.ComplexRep.orbitGauge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge_le

#check @TopComb.ComplexRep.orbitGauge_nonneg
/--
info: 'TopComb.ComplexRep.orbitGauge_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge_nonneg

#check @TopComb.ComplexRep.norm_le_orbitGauge
/--
info: 'TopComb.ComplexRep.norm_le_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.norm_le_orbitGauge

#check @TopComb.ComplexRep.orbitGauge_smul
/--
info: 'TopComb.ComplexRep.orbitGauge_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge_smul

#check @TopComb.ComplexRep.orbitGauge_zero
/--
info: 'TopComb.ComplexRep.orbitGauge_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge_zero

#check @TopComb.ComplexRep.eq_zero_of_orbitGauge
/--
info: 'TopComb.ComplexRep.eq_zero_of_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.eq_zero_of_orbitGauge

#check @TopComb.ComplexRep.orbitGauge_real_smul
/--
info: 'TopComb.ComplexRep.orbitGauge_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge_real_smul

#check @TopComb.ComplexRep.orbitGauge_add_le
/--
info: 'TopComb.ComplexRep.orbitGauge_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge_add_le

#check @TopComb.ComplexRep.isCompact_orbitGauge_le
/--
info: 'TopComb.ComplexRep.isCompact_orbitGauge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.isCompact_orbitGauge_le

#check @TopComb.ComplexRep.isFamilyNumerable_nonzero_of_isLieGroup
/--
info: 'TopComb.ComplexRep.isFamilyNumerable_nonzero_of_isLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.isFamilyNumerable_nonzero_of_isLieGroup

#check @TopComb.orbitLayer
/--
info: 'TopComb.orbitLayer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitLayer

#check @TopComb.exists_orbitLayers
/--
info: 'TopComb.exists_orbitLayers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbitLayers

#check @TopComb.exists_finite_orbitCover
/--
info: 'TopComb.exists_finite_orbitCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_orbitCover

#check @TopComb.ComplexRep.OrbitSphere
/--
info: 'TopComb.ComplexRep.OrbitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere

#check @TopComb.ComplexRep.OrbitSphere.vec
/--
info: 'TopComb.ComplexRep.OrbitSphere.vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere.vec

#check @TopComb.ComplexRep.OrbitSphere.orbitGauge_vec
/--
info: 'TopComb.ComplexRep.OrbitSphere.orbitGauge_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere.orbitGauge_vec

#check @TopComb.ComplexRep.OrbitSphere.ext
/--
info: 'TopComb.ComplexRep.OrbitSphere.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere.ext

#check @TopComb.ComplexRep.OrbitSphere.continuous_vec
/--
info: 'TopComb.ComplexRep.OrbitSphere.continuous_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere.continuous_vec

#check @TopComb.ComplexRep.OrbitSphere.vec_smul
/--
info: 'TopComb.ComplexRep.OrbitSphere.vec_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere.vec_smul

#check @TopComb.ComplexRep.OrbitSphere.continuous_iff
/--
info: 'TopComb.ComplexRep.OrbitSphere.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere.continuous_iff

#check @TopComb.ComplexRep.orbitGauge_pos
/--
info: 'TopComb.ComplexRep.orbitGauge_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitGauge_pos

#check @TopComb.ComplexRep.OrbitSphere.vec_ne_zero
/--
info: 'TopComb.ComplexRep.OrbitSphere.vec_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.OrbitSphere.vec_ne_zero

#check @TopComb.ComplexRep.orbitDir
/--
info: 'TopComb.ComplexRep.orbitDir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDir

#check @TopComb.ComplexRep.vec_orbitDir
/--
info: 'TopComb.ComplexRep.vec_orbitDir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.vec_orbitDir

#check @TopComb.ComplexRep.orbitDir_real_smul
/--
info: 'TopComb.ComplexRep.orbitDir_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDir_real_smul

#check @TopComb.ComplexRep.orbitDir_smul
/--
info: 'TopComb.ComplexRep.orbitDir_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDir_smul

#check @TopComb.ComplexRep.orbitDir_vec
/--
info: 'TopComb.ComplexRep.orbitDir_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDir_vec

#check @TopComb.ComplexRep.orbitDir_congr
/--
info: 'TopComb.ComplexRep.orbitDir_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDir_congr

#check @TopComb.ComplexRep.orbitDirElim
/--
info: 'TopComb.ComplexRep.orbitDirElim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDirElim

#check @TopComb.ComplexRep.orbitDirElim_of_ne
/--
info: 'TopComb.ComplexRep.orbitDirElim_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDirElim_of_ne

#check @TopComb.ComplexRep.orbitDirElim_zero
/--
info: 'TopComb.ComplexRep.orbitDirElim_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDirElim_zero

#check @TopComb.ComplexRep.orbitDirElim_of_eq_zero
/--
info: 'TopComb.ComplexRep.orbitDirElim_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDirElim_of_eq_zero

#check @TopComb.ComplexRep.orbitDirElim_real_smul
/--
info: 'TopComb.ComplexRep.orbitDirElim_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDirElim_real_smul

#check @TopComb.ComplexRep.orbitDirElim_eq
/--
info: 'TopComb.ComplexRep.orbitDirElim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.orbitDirElim_eq

#check @TopComb.ComplexRep.apply_orbitDirElim
/--
info: 'TopComb.ComplexRep.apply_orbitDirElim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.apply_orbitDirElim

#check @TopComb.ComplexRep.continuous_orbitDirElim
/--
info: 'TopComb.ComplexRep.continuous_orbitDirElim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_orbitDirElim

#check @TopComb.ComplexRep.tendsto_infty_of_orbitGauge
/--
info: 'TopComb.ComplexRep.tendsto_infty_of_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.tendsto_infty_of_orbitGauge

#check @TopComb.ComplexRep.lt_orbitGauge_of_homog_eq
/--
info: 'TopComb.ComplexRep.lt_orbitGauge_of_homog_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.lt_orbitGauge_of_homog_eq

#check @TopComb.ComplexRep.continuous_homog_orbitGauge
/--
info: 'TopComb.ComplexRep.continuous_homog_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_homog_orbitGauge

#check @TopComb.ComplexRep.eventually_orbitGauge_infty_prod
/--
info: 'TopComb.ComplexRep.eventually_orbitGauge_infty_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.eventually_orbitGauge_infty_prod

#check @TopComb.ComplexRep.continuous_homog_extend_orbitGauge
/--
info: 'TopComb.ComplexRep.continuous_homog_extend_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_homog_extend_orbitGauge

#check @TopComb.ComplexRep.continuous_extend_const_orbitGauge
/--
info: 'TopComb.ComplexRep.continuous_extend_const_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuous_extend_const_orbitGauge

#check @TopComb.OrbitSphereCofibre.half
/--
info: 'TopComb.OrbitSphereCofibre.half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.half

#check @TopComb.OrbitSphereCofibre.proj
/--
info: 'TopComb.OrbitSphereCofibre.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.proj

#check @TopComb.OrbitSphereCofibre.pt
/--
info: 'TopComb.OrbitSphereCofibre.pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.pt

#check @TopComb.OrbitSphereCofibre.pt_base
/--
info: 'TopComb.OrbitSphereCofibre.pt_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.pt_base

#check @TopComb.OrbitSphereCofibre.smul_pt
/--
info: 'TopComb.OrbitSphereCofibre.smul_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.smul_pt

#check @TopComb.OrbitSphereCofibre.continuous_pt
/--
info: 'TopComb.OrbitSphereCofibre.continuous_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_pt

#check @TopComb.OrbitSphereCofibre.toConeFun
/--
info: 'TopComb.OrbitSphereCofibre.toConeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toConeFun

#check @TopComb.OrbitSphereCofibre.toConeFun_infty
/--
info: 'TopComb.OrbitSphereCofibre.toConeFun_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toConeFun_infty

#check @TopComb.OrbitSphereCofibre.toConeFun_coe
/--
info: 'TopComb.OrbitSphereCofibre.toConeFun_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toConeFun_coe

#check @TopComb.OrbitSphereCofibre.toConeFun_of_le
/--
info: 'TopComb.OrbitSphereCofibre.toConeFun_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toConeFun_of_le

#check @TopComb.OrbitSphereCofibre.toConeFun_of_ge
/--
info: 'TopComb.OrbitSphereCofibre.toConeFun_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toConeFun_of_ge

#check @TopComb.OrbitSphereCofibre.continuous_toConeFun
/--
info: 'TopComb.OrbitSphereCofibre.continuous_toConeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_toConeFun

#check @TopComb.OrbitSphereCofibre.toConeFun_smul
/--
info: 'TopComb.OrbitSphereCofibre.toConeFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toConeFun_smul

#check @TopComb.OrbitSphereCofibre.toConeFun_pt
/--
info: 'TopComb.OrbitSphereCofibre.toConeFun_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toConeFun_pt

#check @TopComb.OrbitSphereCofibre.toCone
/--
info: 'TopComb.OrbitSphereCofibre.toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toCone

#check @TopComb.OrbitSphereCofibre.toCone_mk
/--
info: 'TopComb.OrbitSphereCofibre.toCone_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toCone_mk

#check @TopComb.OrbitSphereCofibre.zeroSection_comp_toCone
/--
info: 'TopComb.OrbitSphereCofibre.zeroSection_comp_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.zeroSection_comp_toCone

#check @TopComb.OrbitSphereCofibre.slice
/--
info: 'TopComb.OrbitSphereCofibre.slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.slice

#check @TopComb.OrbitSphereCofibre.slice_pt
/--
info: 'TopComb.OrbitSphereCofibre.slice_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.slice_pt

#check @TopComb.OrbitSphereCofibre.continuous_slice
/--
info: 'TopComb.OrbitSphereCofibre.continuous_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_slice

#check @TopComb.OrbitSphereCofibre.slice_zero
/--
info: 'TopComb.OrbitSphereCofibre.slice_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.slice_zero

#check @TopComb.OrbitSphereCofibre.slice_one
/--
info: 'TopComb.OrbitSphereCofibre.slice_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.slice_one

#check @TopComb.OrbitSphereCofibre.slice_base
/--
info: 'TopComb.OrbitSphereCofibre.slice_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.slice_base

#check @TopComb.OrbitSphereCofibre.continuous_slice_swap
/--
info: 'TopComb.OrbitSphereCofibre.continuous_slice_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_slice_swap

#check @TopComb.OrbitSphereCofibre.ofCone
/--
info: 'TopComb.OrbitSphereCofibre.ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.ofCone

#check @TopComb.OrbitSphereCofibre.ofCone_conePoint
/--
info: 'TopComb.OrbitSphereCofibre.ofCone_conePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.ofCone_conePoint

#check @TopComb.OrbitSphereCofibre.coneIncl_comp_ofCone
/--
info: 'TopComb.OrbitSphereCofibre.coneIncl_comp_ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.coneIncl_comp_ofCone

#check @TopComb.OrbitSphereCofibre.radial
/--
info: 'TopComb.OrbitSphereCofibre.radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.radial

#check @TopComb.OrbitSphereCofibre.radial_coe
/--
info: 'TopComb.OrbitSphereCofibre.radial_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.radial_coe

#check @TopComb.OrbitSphereCofibre.continuous_radial
/--
info: 'TopComb.OrbitSphereCofibre.continuous_radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.continuous_radial

#check @TopComb.OrbitSphereCofibre.radial_smul
/--
info: 'TopComb.OrbitSphereCofibre.radial_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.radial_smul

#check @TopComb.OrbitSphereCofibre.toCone_comp_ofCone
/--
info: 'TopComb.OrbitSphereCofibre.toCone_comp_ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toCone_comp_ofCone

#check @TopComb.OrbitSphereCofibre.ofCone_comp_toCone
/--
info: 'TopComb.OrbitSphereCofibre.ofCone_comp_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.ofCone_comp_toCone

#check @TopComb.OrbitSphereCofibre.boundary
/--
info: 'TopComb.OrbitSphereCofibre.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.boundary

#check @TopComb.OrbitSphereCofibre.boundary_mk
/--
info: 'TopComb.OrbitSphereCofibre.boundary_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.boundary_mk

#check @TopComb.OrbitSphereCofibre.toCone_naturality
/--
info: 'TopComb.OrbitSphereCofibre.toCone_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.toCone_naturality

#check @TopComb.OrbitSphereCofibre.boundary_naturality
/--
info: 'TopComb.OrbitSphereCofibre.boundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitSphereCofibre.boundary_naturality

#check @TopComb.ComplexRep.IsIsomorphic.nonempty_asModule_equiv
/--
info: 'TopComb.ComplexRep.IsIsomorphic.nonempty_asModule_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.IsIsomorphic.nonempty_asModule_equiv

#check @TopComb.ComplexRep.isIsomorphic_of_asModule_equiv
/--
info: 'TopComb.ComplexRep.isIsomorphic_of_asModule_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.isIsomorphic_of_asModule_equiv

#check @TopComb.ComplexRep.isIsomorphic_of_prod_right
/--
info: 'TopComb.ComplexRep.isIsomorphic_of_prod_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.isIsomorphic_of_prod_right

#check @TopComb.ComplexRepClass.isCancelAdd
/--
info: 'TopComb.ComplexRepClass.isCancelAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRepClass.isCancelAdd

#check @TopComb.AdmissibleReps.isCancelAdd_toAddSubmonoid
/--
info: 'TopComb.AdmissibleReps.isCancelAdd_toAddSubmonoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.isCancelAdd_toAddSubmonoid

#check @TopComb.gaugeDiskPair
/--
info: 'TopComb.gaugeDiskPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskPair

#check @TopComb.gaugeDiskPair.mk
/--
info: 'TopComb.gaugeDiskPair.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskPair.mk

#check @TopComb.gaugeDiskPair.smul_mk
/--
info: 'TopComb.gaugeDiskPair.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskPair.smul_mk

#check @TopComb.gaugeDiskPair.mk_mem
/--
info: 'TopComb.gaugeDiskPair.mk_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskPair.mk_mem

#check @TopComb.isGHaloRetract_gaugeDiskPair
/--
info: 'TopComb.isGHaloRetract_gaugeDiskPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGHaloRetract_gaugeDiskPair

#check @TopComb.gaugeDiskSmash
/--
info: 'TopComb.gaugeDiskSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskSmash

#check @TopComb.gaugeDiskSmash_mk
/--
info: 'TopComb.gaugeDiskSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskSmash_mk

#check @TopComb.gaugeDiskSmash_mk_infty
/--
info: 'TopComb.gaugeDiskSmash_mk_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskSmash_mk_infty

#check @TopComb.gaugeDiskSmash_naturality
/--
info: 'TopComb.gaugeDiskSmash_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gaugeDiskSmash_naturality

#check @TopComb.homotopic_gaugeDiskSmash
/--
info: 'TopComb.homotopic_gaugeDiskSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_gaugeDiskSmash

#check @TopComb.IsFamilyPair.nonempty_hom_gaugeDiskPair
/--
info: 'TopComb.IsFamilyPair.nonempty_hom_gaugeDiskPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.nonempty_hom_gaugeDiskPair

#check @TopComb.IsFamilyPair.homotopic_gaugeDiskSmash
/--
info: 'TopComb.IsFamilyPair.homotopic_gaugeDiskSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.homotopic_gaugeDiskSmash

#check @TopComb.StableHomologyTheoryOver.gaugeDiskSmashHom
/--
info: 'TopComb.StableHomologyTheoryOver.gaugeDiskSmashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.gaugeDiskSmashHom

#check @TopComb.StableHomologyTheoryOver.push_zeroHom_gaugeDiskSmashHom
/--
info: 'TopComb.StableHomologyTheoryOver.push_zeroHom_gaugeDiskSmashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_zeroHom_gaugeDiskSmashHom

#check @TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_frac
/--
info: 'TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_frac

#check @TopComb.StableHomologyTheoryOver.sphereFamilyEquiv
/--
info: 'TopComb.StableHomologyTheoryOver.sphereFamilyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.sphereFamilyEquiv

#check @TopComb.StableHomologyTheoryOver.sphereFamilyEquiv_of
/--
info: 'TopComb.StableHomologyTheoryOver.sphereFamilyEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.sphereFamilyEquiv_of

#check @TopComb.StableHomologyTheoryOver.sphereFamilyEquiv_zeroHom
/--
info: 'TopComb.StableHomologyTheoryOver.sphereFamilyEquiv_zeroHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.sphereFamilyEquiv_zeroHom

#check @TopComb.ComplexRep.continuousSMul_copies
/--
info: 'TopComb.ComplexRep.continuousSMul_copies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.continuousSMul_copies

#check @TopComb.GCellAttachment.exists_extend_zeroSet_of_continuousSMul
/--
info: 'TopComb.GCellAttachment.exists_extend_zeroSet_of_continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_extend_zeroSet_of_continuousSMul

#check @TopComb.RelGCWComplex.exists_map_copies_zeroSet_of_continuousSMul
/--
info: 'TopComb.RelGCWComplex.exists_map_copies_zeroSet_of_continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_map_copies_zeroSet_of_continuousSMul

#check @TopComb.movableSubgroups_of_le
/--
info: 'TopComb.movableSubgroups_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.movableSubgroups_of_le

#check @TopComb.exists_common_rep_of_finite_orbitTypes
/--
info: 'TopComb.exists_common_rep_of_finite_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_rep_of_finite_orbitTypes

#check @TopComb.RelGCWComplex.exists_equivariantMap_zeroSet_of_finite_orbitTypes
/--
info: 'TopComb.RelGCWComplex.exists_equivariantMap_zeroSet_of_finite_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariantMap_zeroSet_of_finite_orbitTypes

#check @TopComb.notMem_localizedSet_iff_of_compactSpace
/--
info: 'TopComb.notMem_localizedSet_iff_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_localizedSet_iff_of_compactSpace

#check @TopComb.continuousWithoutTrivialSummand
/--
info: 'TopComb.continuousWithoutTrivialSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousWithoutTrivialSummand

#check @TopComb.mk_mem_continuousWithoutTrivialSummand
/--
info: 'TopComb.mk_mem_continuousWithoutTrivialSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_continuousWithoutTrivialSummand

#check @TopComb.mem_movableSubgroups_of_smul_ne
/--
info: 'TopComb.mem_movableSubgroups_of_smul_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_movableSubgroups_of_smul_ne

#check @TopComb.exists_complexRep_stabilizer_eq
/--
info: 'TopComb.exists_complexRep_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complexRep_stabilizer_eq

#check @TopComb.mem_movableSubgroups_continuousWithoutTrivialSummand
/--
info: 'TopComb.mem_movableSubgroups_continuousWithoutTrivialSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_movableSubgroups_continuousWithoutTrivialSummand

#check @TopComb.top_notMem_movableSubgroups_continuousWithoutTrivialSummand
/--
info: 'TopComb.top_notMem_movableSubgroups_continuousWithoutTrivialSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.top_notMem_movableSubgroups_continuousWithoutTrivialSummand

#check @TopComb.localizedSet_continuousWithoutTrivialSummand
/--
info: 'TopComb.localizedSet_continuousWithoutTrivialSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedSet_continuousWithoutTrivialSummand

#check @TopComb.PointedGSpace.coe_localizedSub_continuousWithoutTrivialSummand
/--
info: 'TopComb.PointedGSpace.coe_localizedSub_continuousWithoutTrivialSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coe_localizedSub_continuousWithoutTrivialSummand

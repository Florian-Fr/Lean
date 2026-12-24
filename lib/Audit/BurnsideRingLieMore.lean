module

import TopComb.BurnsideRingLie.Restriction.BalancedProducts
import TopComb.BurnsideRingLie.Restriction.ComponentReduction
import TopComb.BurnsideRingLie.Restriction.FiniteQuotients
import TopComb.BurnsideRingLie.Restriction.FixedOrbitBundles
import TopComb.BurnsideRingLie.Restriction.FixedPointEquivalence
import TopComb.BurnsideRingLie.Restriction.GlobalCategoryLie
import TopComb.BurnsideRingLie.Restriction.IndexDegrees
import TopComb.BurnsideRingLie.Restriction.MappingConeInvariants
import TopComb.BurnsideRingLie.Restriction.MultiplicativeDegrees
import TopComb.BurnsideRingLie.Restriction.OrbitTypeDecomposition
import TopComb.BurnsideRingLie.Restriction.OrbitTypeParts
import TopComb.BurnsideRingLie.Restriction.PowerOperation
import TopComb.BurnsideRingLie.Restriction.Powers
import TopComb.BurnsideRingLie.Restriction.QuotientClasses
import TopComb.BurnsideRingLie.Restriction.RetractConstructions
import TopComb.BurnsideRingLie.Restriction.RetractPushforward
import TopComb.BurnsideRingLie.Restriction.RightFreeClasses
import TopComb.BurnsideRingLie.Restriction.SimplyConnectedInvariants
import TopComb.BurnsideRingLie.Restriction.SmashInvariants
import TopComb.BurnsideRingLie.Restriction.SymmetricOperations
import TopComb.BurnsideRingLie.Restriction.TwistedFibres

/-! Operations on the Burnside ring of a compact Lie group, classes of compact `G`-ENRs with a free
action, constructions on compact `G`-ENRs over a space, and universal additive invariants of classes
of pointed `G`-spaces with mapping cones; tom Dieck, *Transformation Groups*, (2.17)–(2.21) and the
Exercises (1.34) and (8.14) of Chapter IV. Each `#print axioms` is guarded to list at most Lean's
three standard axioms. -/

#check @TopComb.CompactGENR.balanced
/--
info: 'TopComb.CompactGENR.balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.balanced

#check @TopComb.LieMackey.balancedHom
/--
info: 'TopComb.LieMackey.balancedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.balancedHom

#check @TopComb.LieMackey.balancedHom_of
/--
info: 'TopComb.LieMackey.balancedHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.balancedHom_of

#check @TopComb.LieMackey.balancedHom_assoc
/--
info: 'TopComb.LieMackey.balancedHom_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.balancedHom_assoc

#check @TopComb.LieMackey.balancedHom_one_left
/--
info: 'TopComb.LieMackey.balancedHom_one_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.balancedHom_one_left

#check @TopComb.LieMackey.balancedHom_one_right
/--
info: 'TopComb.LieMackey.balancedHom_one_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.balancedHom_one_right

#check @TopComb.LieBurnsideRing.res_powerOperation
/--
info: 'TopComb.LieBurnsideRing.res_powerOperation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.res_powerOperation

#check @TopComb.LieBurnsideRing.weylFixed_powerOperation
/--
info: 'TopComb.LieBurnsideRing.weylFixed_powerOperation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.weylFixed_powerOperation

#check @TopComb.LieBurnsideRing.ComponentGroup
/--
info: 'TopComb.LieBurnsideRing.ComponentGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ComponentGroup

#check @TopComb.LieBurnsideRing.componentHom
/--
info: 'TopComb.LieBurnsideRing.componentHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentHom

#check @TopComb.LieBurnsideRing.ext_componentHom
/--
info: 'TopComb.LieBurnsideRing.ext_componentHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ext_componentHom

#check @TopComb.Cech.cohomologyFG_union
/--
info: 'TopComb.Cech.cohomologyFG_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_union

#check @TopComb.fixedUnion
/--
info: 'TopComb.fixedUnion' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedUnion

#check @TopComb.IsGENR.eulerChar_fixedUnion_congr
/--
info: 'TopComb.IsGENR.eulerChar_fixedUnion_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedUnion_congr

#check @TopComb.finite_setOf_isClosed_finiteIndex
/--
info: 'TopComb.finite_setOf_isClosed_finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_isClosed_finiteIndex

#check @TopComb.IsGENR.card_ker_mul_fixedEulerChar
/--
info: 'TopComb.IsGENR.card_ker_mul_fixedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.card_ker_mul_fixedEulerChar

#check @TopComb.CompactGENR.kernelQuotient
/--
info: 'TopComb.CompactGENR.kernelQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.kernelQuotient

#check @TopComb.LieBurnsideRing.fixedEulerChar_eq_of_quotientMap
/--
info: 'TopComb.LieBurnsideRing.fixedEulerChar_eq_of_quotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.fixedEulerChar_eq_of_quotientMap

#check @TopComb.LieBurnsideRing.finiteQuotientFun
/--
info: 'TopComb.LieBurnsideRing.finiteQuotientFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteQuotientFun

#check @TopComb.LieBurnsideRing.finiteQuotient
/--
info: 'TopComb.LieBurnsideRing.finiteQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteQuotient

#check @TopComb.LieBurnsideRing.finiteQuotient_ofGENR
/--
info: 'TopComb.LieBurnsideRing.finiteQuotient_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteQuotient_ofGENR

#check @TopComb.fixedStratumEulerChar
/--
info: 'TopComb.fixedStratumEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedStratumEulerChar

#check @TopComb.IsGENR.eulerChar_fixedOrbitSpace_eq_sum
/--
info: 'TopComb.IsGENR.eulerChar_fixedOrbitSpace_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedOrbitSpace_eq_sum

#check @TopComb.exists_trivialization_fixedOrbitProj
/--
info: 'TopComb.exists_trivialization_fixedOrbitProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trivialization_fixedOrbitProj

#check @TopComb.finite_orbitTypes_pow
/--
info: 'TopComb.finite_orbitTypes_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbitTypes_pow

#check @TopComb.PointedGSpace.fixedFunctor
/--
info: 'TopComb.PointedGSpace.fixedFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixedFunctor

#check @TopComb.PointedGSpace.induced
/--
info: 'TopComb.PointedGSpace.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.induced

#check @TopComb.PointedGSpace.inducedFunctor
/--
info: 'TopComb.PointedGSpace.inducedFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inducedFunctor

#check @TopComb.PointedGSpace.Homotopic.induced
/--
info: 'TopComb.PointedGSpace.Homotopic.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.Homotopic.induced

#check @TopComb.PointedGSpace.inducedConeIso
/--
info: 'TopComb.PointedGSpace.inducedConeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inducedConeIso

#check @TopComb.PointedGSpace.inducedFixedIso
/--
info: 'TopComb.PointedGSpace.inducedFixedIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.inducedFixedIso

#check @TopComb.PointedGSpace.fixedInducedIso
/--
info: 'TopComb.PointedGSpace.fixedInducedIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.fixedInducedIso

#check @TopComb.MappingConeInvariant.fixed
/--
info: 'TopComb.MappingConeInvariant.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.fixed

#check @TopComb.ConeGroup.fixedPointsEquiv
/--
info: 'TopComb.ConeGroup.fixedPointsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.fixedPointsEquiv

#check @TopComb.CompactGENR.tensor
/--
info: 'TopComb.CompactGENR.tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.tensor

#check @TopComb.CompactGENR.induced
/--
info: 'TopComb.CompactGENR.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.induced

#check @TopComb.LieMackey.tensorHom
/--
info: 'TopComb.LieMackey.tensorHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.tensorHom

#check @TopComb.LieMackey.tensorHom_of
/--
info: 'TopComb.LieMackey.tensorHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.tensorHom_of

#check @TopComb.LieMackey.tensorHom_bundleClass
/--
info: 'TopComb.LieMackey.tensorHom_bundleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.tensorHom_bundleClass

#check @TopComb.LieMackey.tensorHom_graphClass
/--
info: 'TopComb.LieMackey.tensorHom_graphClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.tensorHom_graphClass

#check @TopComb.LieMackey.bundleClass_eq_balancedHom
/--
info: 'TopComb.LieMackey.bundleClass_eq_balancedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.bundleClass_eq_balancedHom

#check @TopComb.CompactLieGroup
/--
info: 'TopComb.CompactLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieGroup

#check @TopComb.CompactLieGroup.inductionHom
/--
info: 'TopComb.CompactLieGroup.inductionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieGroup.inductionHom

#check @TopComb.CompactLieGroup.restrictionHom
/--
info: 'TopComb.CompactLieGroup.restrictionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieGroup.restrictionHom

#check @TopComb.CompactLieGroup.bundleHom_eq_comp
/--
info: 'TopComb.CompactLieGroup.bundleHom_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieGroup.bundleHom_eq_comp

#check @TopComb.CompactLieGroup.globalClasses
/--
info: 'TopComb.CompactLieGroup.globalClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieGroup.globalClasses

#check @TopComb.LieBurnsideRing.HasMarkDegrees
/--
info: 'TopComb.LieBurnsideRing.HasMarkDegrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.HasMarkDegrees

#check @TopComb.LieBurnsideRing.hasMarkDegrees_finiteEquiv_iff
/--
info: 'TopComb.LieBurnsideRing.hasMarkDegrees_finiteEquiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.hasMarkDegrees_finiteEquiv_iff

#check @TopComb.LieBurnsideRing.HasMarkDegrees.res
/--
info: 'TopComb.LieBurnsideRing.HasMarkDegrees.res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.HasMarkDegrees.res

#check @TopComb.LieBurnsideRing.HasMarkDegrees.weylFixed
/--
info: 'TopComb.LieBurnsideRing.HasMarkDegrees.weylFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.HasMarkDegrees.weylFixed

#check @TopComb.PointedGSpace.IsCofibrationSequence
/--
info: 'TopComb.PointedGSpace.IsCofibrationSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsCofibrationSequence

#check @TopComb.PointedGSpace.coneSusp
/--
info: 'TopComb.PointedGSpace.coneSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneSusp

#check @TopComb.PointedGSpace.Homotopic.susp
/--
info: 'TopComb.PointedGSpace.Homotopic.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.Homotopic.susp

#check @TopComb.PointedGSpace.IsHomotopyEquivalence.susp
/--
info: 'TopComb.PointedGSpace.IsHomotopyEquivalence.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsHomotopyEquivalence.susp

#check @TopComb.PointedGSpace.HomotopyEquivalent.susp
/--
info: 'TopComb.PointedGSpace.HomotopyEquivalent.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HomotopyEquivalent.susp

#check @TopComb.PointedGSpace.suspCone
/--
info: 'TopComb.PointedGSpace.suspCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspCone

#check @TopComb.PointedGSpace.IsCofibrationSequence.susp
/--
info: 'TopComb.PointedGSpace.IsCofibrationSequence.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsCofibrationSequence.susp

#check @TopComb.PointedGSpace.IsConeClass
/--
info: 'TopComb.PointedGSpace.IsConeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeClass

#check @TopComb.PointedGSpace.IsConeClass.susp
/--
info: 'TopComb.PointedGSpace.IsConeClass.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeClass.susp

#check @TopComb.MappingConeInvariant
/--
info: 'TopComb.MappingConeInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant

#check @TopComb.MappingConeInvariant.k_susp
/--
info: 'TopComb.MappingConeInvariant.k_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.k_susp

#check @TopComb.ConeGroup
/--
info: 'TopComb.ConeGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup

#check @TopComb.ConeGroup.univ
/--
info: 'TopComb.ConeGroup.univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.univ

#check @TopComb.ConeGroup.existsUnique_lift
/--
info: 'TopComb.ConeGroup.existsUnique_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.existsUnique_lift

#check @TopComb.ConeGroup.small
/--
info: 'TopComb.ConeGroup.small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.small

#check @TopComb.FiniteIndexRep
/--
info: 'TopComb.FiniteIndexRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteIndexRep

#check @TopComb.finiteIndexSphereMap
/--
info: 'TopComb.finiteIndexSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndexSphereMap

#check @TopComb.sphereFixedDegree_finiteIndexSphereMap
/--
info: 'TopComb.sphereFixedDegree_finiteIndexSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_finiteIndexSphereMap

#check @TopComb.LieBurnsideRing.HasMarkDegrees.mulInd
/--
info: 'TopComb.LieBurnsideRing.HasMarkDegrees.mulInd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.HasMarkDegrees.mulInd

#check @TopComb.PointedGSpace.ofType
/--
info: 'TopComb.PointedGSpace.ofType' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.ofType

#check @TopComb.PointedGSpace.IsOrbitTypeClass
/--
info: 'TopComb.PointedGSpace.IsOrbitTypeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsOrbitTypeClass

#check @TopComb.PointedGSpace.IsOrbitTypeClass.orbitPart
/--
info: 'TopComb.PointedGSpace.IsOrbitTypeClass.orbitPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsOrbitTypeClass.orbitPart

#check @TopComb.MappingConeInvariant.orbitPart
/--
info: 'TopComb.MappingConeInvariant.orbitPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.orbitPart

#check @TopComb.MappingConeInvariant.eq_zero_of_ofType
/--
info: 'TopComb.MappingConeInvariant.eq_zero_of_ofType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.eq_zero_of_ofType

#check @TopComb.MappingConeInvariant.total
/--
info: 'TopComb.MappingConeInvariant.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.total

#check @TopComb.MappingConeInvariant.existsUnique_total
/--
info: 'TopComb.MappingConeInvariant.existsUnique_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.existsUnique_total

#check @TopComb.ConeGroup.orbitTypeEquiv
/--
info: 'TopComb.ConeGroup.orbitTypeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.orbitTypeEquiv

#check @TopComb.PointedGSpace.isFiniteGComplex
/--
info: 'TopComb.PointedGSpace.isFiniteGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isFiniteGComplex

#check @TopComb.PointedGSpace.part
/--
info: 'TopComb.PointedGSpace.part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.part

#check @TopComb.PointedGSpace.Homotopic.part
/--
info: 'TopComb.PointedGSpace.Homotopic.part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.Homotopic.part

#check @TopComb.PointedGSpace.cut
/--
info: 'TopComb.PointedGSpace.cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cut

#check @TopComb.PointedGSpace.Homotopic.cut
/--
info: 'TopComb.PointedGSpace.Homotopic.cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.Homotopic.cut

#check @TopComb.PointedGSpace.cone_isClosedEmbedding
/--
info: 'TopComb.PointedGSpace.cone_isClosedEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cone_isClosedEmbedding

#check @TopComb.PointedGSpace.partConeIso
/--
info: 'TopComb.PointedGSpace.partConeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.partConeIso

#check @TopComb.PointedGSpace.cutConeIso
/--
info: 'TopComb.PointedGSpace.cutConeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.cutConeIso

#check @TopComb.PointedGSpace.isCofibrationSequence_part
/--
info: 'TopComb.PointedGSpace.isCofibrationSequence_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isCofibrationSequence_part

#check @TopComb.PointedGSpace.orbitPart
/--
info: 'TopComb.PointedGSpace.orbitPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.orbitPart

#check @TopComb.CompactGENR.ofFinite
/--
info: 'TopComb.CompactGENR.ofFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.ofFinite

#check @TopComb.CompactGENR.powerQuotient
/--
info: 'TopComb.CompactGENR.powerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.powerQuotient

#check @TopComb.LieBurnsideRing.orbitSpaceHom
/--
info: 'TopComb.LieBurnsideRing.orbitSpaceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbitSpaceHom

#check @TopComb.LieBurnsideRing.powerOperation
/--
info: 'TopComb.LieBurnsideRing.powerOperation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.powerOperation

#check @TopComb.LieBurnsideRing.powerOperation_ofGENR
/--
info: 'TopComb.LieBurnsideRing.powerOperation_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.powerOperation_ofGENR

#check @TopComb.LieBurnsideRing.finiteEquiv_powerQuotient
/--
info: 'TopComb.LieBurnsideRing.finiteEquiv_powerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteEquiv_powerQuotient

#check @TopComb.exists_homeomorph_permutationPower
/--
info: 'TopComb.exists_homeomorph_permutationPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_permutationPower

#check @TopComb.CompactGENR.permutationPower
/--
info: 'TopComb.CompactGENR.permutationPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.permutationPower

#check @TopComb.LieBurnsideRing.powerOperation_quotient
/--
info: 'TopComb.LieBurnsideRing.powerOperation_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.powerOperation_quotient

#check @TopComb.finitePowerAction
/--
info: 'TopComb.finitePowerAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finitePowerAction

#check @TopComb.powerStabilizer
/--
info: 'TopComb.powerStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerStabilizer

#check @TopComb.exists_homeomorph_fixedPoints_finitePower
/--
info: 'TopComb.exists_homeomorph_fixedPoints_finitePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_fixedPoints_finitePower

#check @TopComb.IsGENR.finitePower
/--
info: 'TopComb.IsGENR.finitePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.finitePower

#check @TopComb.CompactGENR.finitePower
/--
info: 'TopComb.CompactGENR.finitePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.finitePower

#check @TopComb.CompactGENR.fixedEulerChar_finitePower
/--
info: 'TopComb.CompactGENR.fixedEulerChar_finitePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.fixedEulerChar_finitePower

#check @TopComb.LieBurnsideRing.finitePower
/--
info: 'TopComb.LieBurnsideRing.finitePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finitePower

#check @TopComb.LieBurnsideRing.mark_finitePower
/--
info: 'TopComb.LieBurnsideRing.mark_finitePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_finitePower

#check @TopComb.LieBurnsideRing.finitePower_mul
/--
info: 'TopComb.LieBurnsideRing.finitePower_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finitePower_mul

#check @TopComb.IsGENR.fixedOrbitEulerChar_quotient_step
/--
info: 'TopComb.IsGENR.fixedOrbitEulerChar_quotient_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedOrbitEulerChar_quotient_step

#check @TopComb.IsGENR.fixedOrbitEulerChar_quotient
/--
info: 'TopComb.IsGENR.fixedOrbitEulerChar_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedOrbitEulerChar_quotient

#check @TopComb.EulerClassGroup.map_of_eq_sum
/--
info: 'TopComb.EulerClassGroup.map_of_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.map_of_eq_sum

#check @TopComb.EulerClassGroup.quotientHom
/--
info: 'TopComb.EulerClassGroup.quotientHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.quotientHom

#check @TopComb.EulerClassGroup.quotientHom_of
/--
info: 'TopComb.EulerClassGroup.quotientHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.quotientHom_of

#check @TopComb.EulerClassGroup.inflate
/--
info: 'TopComb.EulerClassGroup.inflate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.inflate

#check @TopComb.RetractClassGroupOver.of_res_congr
/--
info: 'TopComb.RetractClassGroupOver.of_res_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_res_congr

#check @TopComb.RetractClassGroupOver.restrict
/--
info: 'TopComb.RetractClassGroupOver.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.restrict

#check @TopComb.CompactGENROver.extProd
/--
info: 'TopComb.CompactGENROver.extProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.extProd

#check @TopComb.RetractClassGroupOver.of_extProd_congr
/--
info: 'TopComb.RetractClassGroupOver.of_extProd_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_extProd_congr

#check @TopComb.RetractClassGroupOver.extMul
/--
info: 'TopComb.RetractClassGroupOver.extMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.extMul

#check @TopComb.RetractClassGroupOver.of_diagProd_congr
/--
info: 'TopComb.RetractClassGroupOver.of_diagProd_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_diagProd_congr

#check @TopComb.RetractClassGroupOver.restrict_extMul_of
/--
info: 'TopComb.RetractClassGroupOver.restrict_extMul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.restrict_extMul_of

#check @TopComb.pointComponentClass_induceHom
/--
info: 'TopComb.pointComponentClass_induceHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointComponentClass_induceHom

#check @TopComb.CompactGENROver.induce
/--
info: 'TopComb.CompactGENROver.induce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.induce

#check @TopComb.componentEulerChar_induce
/--
info: 'TopComb.componentEulerChar_induce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentEulerChar_induce

#check @TopComb.RetractClassGroupOver.induceEquiv
/--
info: 'TopComb.RetractClassGroupOver.induceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.induceEquiv

#check @TopComb.RetractClassGroupOver.induceEquiv_of
/--
info: 'TopComb.RetractClassGroupOver.induceEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.induceEquiv_of

#check @TopComb.CompactGENROver.comp
/--
info: 'TopComb.CompactGENROver.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENROver.comp

#check @TopComb.fiberEulerChar_comp
/--
info: 'TopComb.fiberEulerChar_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberEulerChar_comp

#check @TopComb.RetractClassGroupOver.of_comp_congr
/--
info: 'TopComb.RetractClassGroupOver.of_comp_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.of_comp_congr

#check @TopComb.RetractClassGroupOver.map
/--
info: 'TopComb.RetractClassGroupOver.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.map

#check @TopComb.LieMackey.rightFreeClasses
/--
info: 'TopComb.LieMackey.rightFreeClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.rightFreeClasses

#check @TopComb.LieMackey.rightFreeClassBasis
/--
info: 'TopComb.LieMackey.rightFreeClassBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.rightFreeClassBasis

#check @TopComb.LieMackey.exists_rightFree_complex
/--
info: 'TopComb.LieMackey.exists_rightFree_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.exists_rightFree_complex

#check @TopComb.LieMackey.RightFreeInvariant
/--
info: 'TopComb.LieMackey.RightFreeInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.RightFreeInvariant

#check @TopComb.UniversalAdditiveGroupOver.exists_toEulerClassGroup
/--
info: 'TopComb.UniversalAdditiveGroupOver.exists_toEulerClassGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.exists_toEulerClassGroup

#check @TopComb.LieMackey.existsUnique_rightFreeInvariant
/--
info: 'TopComb.LieMackey.existsUnique_rightFreeInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.existsUnique_rightFreeInvariant

#check @TopComb.LieMackey.balancedHom_mem_rightFreeClasses
/--
info: 'TopComb.LieMackey.balancedHom_mem_rightFreeClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieMackey.balancedHom_mem_rightFreeClasses

#check @TopComb.PointedGSpace.isWellPointed_of_isGComplex
/--
info: 'TopComb.PointedGSpace.isWellPointed_of_isGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isWellPointed_of_isGComplex

#check @TopComb.PointedGSpace.simplyConnectedPart
/--
info: 'TopComb.PointedGSpace.simplyConnectedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.simplyConnectedPart

#check @TopComb.PointedGSpace.IsConeClass.simplyConnected_susp_susp
/--
info: 'TopComb.PointedGSpace.IsConeClass.simplyConnected_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeClass.simplyConnected_susp_susp

#check @TopComb.MappingConeInvariant.extend
/--
info: 'TopComb.MappingConeInvariant.extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.extend

#check @TopComb.MappingConeInvariant.k_susp_susp
/--
info: 'TopComb.MappingConeInvariant.k_susp_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.k_susp_susp

#check @TopComb.ConeGroup.simplyConnectedEquiv
/--
info: 'TopComb.ConeGroup.simplyConnectedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.simplyConnectedEquiv

#check @TopComb.MappingConeInvariant.isUniversal_extend
/--
info: 'TopComb.MappingConeInvariant.isUniversal_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingConeInvariant.isUniversal_extend

#check @TopComb.PointedGSpace.smashAssoc
/--
info: 'TopComb.PointedGSpace.smashAssoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smashAssoc

#check @TopComb.PointedGSpace.smashConeIso
/--
info: 'TopComb.PointedGSpace.smashConeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smashConeIso

#check @TopComb.PointedGSpace.IsSmashClass
/--
info: 'TopComb.PointedGSpace.IsSmashClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsSmashClass

#check @TopComb.ConeGroup.commRing
/--
info: 'TopComb.ConeGroup.commRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.commRing

#check @TopComb.LieBurnsideRing.setOperation
/--
info: 'TopComb.LieBurnsideRing.setOperation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.setOperation

#check @TopComb.LieBurnsideRing.setOperation_classOf
/--
info: 'TopComb.LieBurnsideRing.setOperation_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.setOperation_classOf

#check @TopComb.LieBurnsideRing.componentHom_setOperation
/--
info: 'TopComb.LieBurnsideRing.componentHom_setOperation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentHom_setOperation

#check @TopComb.LieBurnsideRing.symmetricAction
/--
info: 'TopComb.LieBurnsideRing.symmetricAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.symmetricAction

#check @TopComb.LieBurnsideRing.symmetricAction_juxtapose
/--
info: 'TopComb.LieBurnsideRing.symmetricAction_juxtapose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.symmetricAction_juxtapose

#check @TopComb.LieBurnsideRing.symmetricAction_plethysm
/--
info: 'TopComb.LieBurnsideRing.symmetricAction_plethysm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.symmetricAction_plethysm

#check @TopComb.LieBurnsideRing.symmetricOperation
/--
info: 'TopComb.LieBurnsideRing.symmetricOperation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.symmetricOperation

#check @TopComb.LieBurnsideRing.symmetricOperation_plethysmHom
/--
info: 'TopComb.LieBurnsideRing.symmetricOperation_plethysmHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.symmetricOperation_plethysmHom

#check @TopComb.LieBurnsideRing.permutationPower
/--
info: 'TopComb.LieBurnsideRing.permutationPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.permutationPower

#check @TopComb.LieBurnsideRing.permutationPower_ofGENR
/--
info: 'TopComb.LieBurnsideRing.permutationPower_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.permutationPower_ofGENR

#check @TopComb.IsGENR.eulerChar_orbit_prod_of_kernel
/--
info: 'TopComb.IsGENR.eulerChar_orbit_prod_of_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_orbit_prod_of_kernel

#check @TopComb.TwistedOrbit
/--
info: 'TopComb.TwistedOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedOrbit

#check @TopComb.twistedCosetAction
/--
info: 'TopComb.twistedCosetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedCosetAction

#check @TopComb.fibreCosetMap
/--
info: 'TopComb.fibreCosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fibreCosetMap

#check @TopComb.IsGENR.eulerChar_twisted_stratum
/--
info: 'TopComb.IsGENR.eulerChar_twisted_stratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_twisted_stratum

#check @TopComb.twistedNumber
/--
info: 'TopComb.twistedNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedNumber

#check @TopComb.IsGENR.eulerChar_twistedTypeIn_pair
/--
info: 'TopComb.IsGENR.eulerChar_twistedTypeIn_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_twistedTypeIn_pair

#check @TopComb.IsGENR.eulerChar_twistedOrbit
/--
info: 'TopComb.IsGENR.eulerChar_twistedOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_twistedOrbit

#check @TopComb.RetractClassGroupOver.eulerChar_twistedOrbit_congr
/--
info: 'TopComb.RetractClassGroupOver.eulerChar_twistedOrbit_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractClassGroupOver.eulerChar_twistedOrbit_congr

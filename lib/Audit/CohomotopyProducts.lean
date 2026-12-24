module

import TopComb.EquivariantHomotopy.CohomotopyProducts.CapMaps
import TopComb.EquivariantHomotopy.CohomotopyProducts.GradedCommutativity
import TopComb.EquivariantHomotopy.CohomotopyProducts.GradedComposition
import TopComb.EquivariantHomotopy.CohomotopyProducts.LineExchange
import TopComb.EquivariantHomotopy.CohomotopyProducts.LineSign
import TopComb.EquivariantHomotopy.CohomotopyProducts.PairDiagonals
import TopComb.EquivariantHomotopy.CohomotopyProducts.RealGradings
import TopComb.EquivariantHomotopy.CohomotopyProducts.RealUnits
import TopComb.EquivariantHomotopy.CohomotopyProducts.Regrading
import TopComb.EquivariantHomotopy.CohomotopyProducts.SignedProducts
import TopComb.EquivariantHomotopy.CohomotopyProducts.SpaceRings
import TopComb.EquivariantHomotopy.CohomotopyProducts.SuspendedDiagonals
import TopComb.EquivariantHomotopy.CohomotopyProducts.TheoryProducts

/-! # Axiom audit: products with the stable cohomotopy of a space

Prints the main definitions and results of `EquivariantHomotopy/CohomotopyProducts/`: the graded
ring of the stable equivariant cohomotopy of a space, its action on stable homology and cohomology
theories and on the groups of pairs, the sign in the compatibility with the suspension isomorphism
of the line, the graded commutativity of the ring of a point, and theories graded over `RO(G)`,
after T. tom Dieck, *Transformation Groups*, Sections II.6 and III.3. Checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/CohomotopyProducts.lean`.
-/

#check @TopComb.capMap
/--
info: 'TopComb.capMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capMap

#check @TopComb.StableClasses.cap
/--
info: 'TopComb.StableClasses.cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cap

#check @TopComb.StableClasses.cap_shift
/--
info: 'TopComb.StableClasses.cap_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cap_shift

#check @TopComb.StableClasses.cap_compose
/--
info: 'TopComb.StableClasses.cap_compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cap_compose

#check @TopComb.StableClasses.map_cap
/--
info: 'TopComb.StableClasses.map_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_cap

#check @TopComb.SuspensionFunctor.stableMap_action
/--
info: 'TopComb.SuspensionFunctor.stableMap_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.stableMap_action

#check @TopComb.CohomotopyRing.ofPair_mul_comm
/--
info: 'TopComb.CohomotopyRing.ofPair_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.ofPair_mul_comm

#check @TopComb.CohomotopyRing.commute_of_sign_eq
/--
info: 'TopComb.CohomotopyRing.commute_of_sign_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.commute_of_sign_eq

#check @TopComb.ClassSum.comp
/--
info: 'TopComb.ClassSum.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.comp

#check @TopComb.ClassSum.comp_degreeClass
/--
info: 'TopComb.ClassSum.comp_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.comp_degreeClass

#check @TopComb.ClassSum.comp_assoc
/--
info: 'TopComb.ClassSum.comp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.comp_assoc

#check @TopComb.ClassSum.id_comp
/--
info: 'TopComb.ClassSum.id_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.id_comp

#check @TopComb.ClassSum.comp_id
/--
info: 'TopComb.ClassSum.comp_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.comp_id

#check @TopComb.ClassSum.push
/--
info: 'TopComb.ClassSum.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.push

#check @TopComb.ClassSum.pull
/--
info: 'TopComb.ClassSum.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.pull

#check @TopComb.SuspensionFunctor.total
/--
info: 'TopComb.SuspensionFunctor.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.total

#check @TopComb.SuspensionFunctor.total_comp
/--
info: 'TopComb.SuspensionFunctor.total_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.total_comp

#check @TopComb.lineInv_coe
/--
info: 'TopComb.lineInv_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineInv_coe

#check @TopComb.lineRotation
/--
info: 'TopComb.lineRotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineRotation

#check @TopComb.classOfMap_twist_line
/--
info: 'TopComb.classOfMap_twist_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classOfMap_twist_line

#check @TopComb.SuspensionFunctor.map_twist_line
/--
info: 'TopComb.SuspensionFunctor.map_twist_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.map_twist_line

#check @TopComb.SuspensionFunctor.line_sph_twist
/--
info: 'TopComb.SuspensionFunctor.line_sph_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.line_sph_twist

#check @TopComb.SuspensionFunctor.line_stableMap
/--
info: 'TopComb.SuspensionFunctor.line_stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.line_stableMap

#check @TopComb.DiagonalMap.suspend
/--
info: 'TopComb.DiagonalMap.suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalMap.suspend

#check @TopComb.GTopPair.coneDiagonal
/--
info: 'TopComb.GTopPair.coneDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneDiagonal

#check @TopComb.GTopPair.quotDiagonal
/--
info: 'TopComb.GTopPair.quotDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.quotDiagonal

#check @TopComb.GTopPair.subDiagonal
/--
info: 'TopComb.GTopPair.subDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subDiagonal

#check @TopComb.quotientDiagonal
/--
info: 'TopComb.quotientDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientDiagonal

#check @TopComb.realDegree
/--
info: 'TopComb.realDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realDegree

#check @TopComb.StableCohomologyTheory.realTransitions
/--
info: 'TopComb.StableCohomologyTheory.realTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.realTransitions

#check @TopComb.StableCohomologyTheory.realGrading
/--
info: 'TopComb.StableCohomologyTheory.realGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.realGrading

#check @TopComb.StableCohomologyTheory.realGradingIso
/--
info: 'TopComb.StableCohomologyTheory.realGradingIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.realGradingIso

#check @TopComb.StableHomologyTheory.realTransitions
/--
info: 'TopComb.StableHomologyTheory.realTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.realTransitions

#check @TopComb.StableHomologyTheory.realGrading
/--
info: 'TopComb.StableHomologyTheory.realGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.realGrading

#check @TopComb.StableHomologyTheory.realGradingIso
/--
info: 'TopComb.StableHomologyTheory.realGradingIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.realGradingIso

#check @TopComb.exists_realIso_of_degree
/--
info: 'TopComb.exists_realIso_of_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_realIso_of_degree

#check @TopComb.CohomotopyRing.exists_unit_of_gradingToReal
/--
info: 'TopComb.CohomotopyRing.exists_unit_of_gradingToReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.exists_unit_of_gradingToReal

#check @TopComb.CohomotopyRing.exists_unitHom
/--
info: 'TopComb.CohomotopyRing.exists_unitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.exists_unitHom

#check @TopComb.StableCohomologyTheory.Transitions
/--
info: 'TopComb.StableCohomologyTheory.Transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Transitions

#check @TopComb.StableCohomologyTheory.regrade
/--
info: 'TopComb.StableCohomologyTheory.regrade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.regrade

#check @TopComb.StableHomologyTheory.Transitions
/--
info: 'TopComb.StableHomologyTheory.Transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Transitions

#check @TopComb.StableHomologyTheory.regrade
/--
info: 'TopComb.StableHomologyTheory.regrade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.regrade

#check @TopComb.ClassSum.sign
/--
info: 'TopComb.ClassSum.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.sign

#check @TopComb.ClassSum.sign_comp
/--
info: 'TopComb.ClassSum.sign_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.sign_comp

#check @TopComb.SpaceCohomotopy.sign
/--
info: 'TopComb.SpaceCohomotopy.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopy.sign

#check @TopComb.CohomotopyRing.sign
/--
info: 'TopComb.CohomotopyRing.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.sign

#check @TopComb.SuspensionFunctor.line_along
/--
info: 'TopComb.SuspensionFunctor.line_along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.line_along

#check @TopComb.SuspensionFunctor.rep_along
/--
info: 'TopComb.SuspensionFunctor.rep_along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.rep_along

#check @TopComb.SuspensionFunctor.line_action
/--
info: 'TopComb.SuspensionFunctor.line_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.line_action

#check @TopComb.StableCohomologyTheory.lineShift_capProduct
/--
info: 'TopComb.StableCohomologyTheory.lineShift_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineShift_capProduct

#check @TopComb.StableCohomologyTheory.susp_capProduct
/--
info: 'TopComb.StableCohomologyTheory.susp_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.susp_capProduct

#check @TopComb.StableCohomologyTheory.lineShift_smul_sign
/--
info: 'TopComb.StableCohomologyTheory.lineShift_smul_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineShift_smul_sign

#check @TopComb.StableCohomologyTheory.pairDelta_smul
/--
info: 'TopComb.StableCohomologyTheory.pairDelta_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.pairDelta_smul

#check @TopComb.StableHomologyTheory.lineSusp_capProduct
/--
info: 'TopComb.StableHomologyTheory.lineSusp_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.lineSusp_capProduct

#check @TopComb.StableHomologyTheory.lineSusp_smul_sign
/--
info: 'TopComb.StableHomologyTheory.lineSusp_smul_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.lineSusp_smul_sign

#check @TopComb.SmashMap
/--
info: 'TopComb.SmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmashMap

#check @TopComb.ClassSum.capSum
/--
info: 'TopComb.ClassSum.capSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.capSum

#check @TopComb.ClassSum.capSum_comp
/--
info: 'TopComb.ClassSum.capSum_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.capSum_comp

#check @TopComb.ClassSum.pull_capSum
/--
info: 'TopComb.ClassSum.pull_capSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSum.pull_capSum

#check @TopComb.DiagonalMap
/--
info: 'TopComb.DiagonalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiagonalMap

#check @TopComb.SpaceCohomotopy
/--
info: 'TopComb.SpaceCohomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopy

#check @TopComb.SpaceCohomotopy.ofPair_mul
/--
info: 'TopComb.SpaceCohomotopy.ofPair_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopy.ofPair_mul

#check @TopComb.SpaceCohomotopy.restrict
/--
info: 'TopComb.SpaceCohomotopy.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopy.restrict

#check @TopComb.SpaceCohomotopy.ofPoint
/--
info: 'TopComb.SpaceCohomotopy.ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopy.ofPoint

#check @TopComb.smashExchange
/--
info: 'TopComb.smashExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashExchange

#check @TopComb.suspendSmash
/--
info: 'TopComb.suspendSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendSmash

#check @TopComb.StableClasses.map_twistMap_cap
/--
info: 'TopComb.StableClasses.map_twistMap_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_twistMap_cap

#check @TopComb.SuspensionFunctor.along
/--
info: 'TopComb.SuspensionFunctor.along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.along

#check @TopComb.StableCohomologyTheory.capProduct
/--
info: 'TopComb.StableCohomologyTheory.capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.capProduct

#check @TopComb.StableCohomologyTheory.susp_capProduct_ofMap
/--
info: 'TopComb.StableCohomologyTheory.susp_capProduct_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.susp_capProduct_ofMap

#check @TopComb.StableCohomologyTheory.capProduct_ofPair
/--
info: 'TopComb.StableCohomologyTheory.capProduct_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.capProduct_ofPair

#check @TopComb.StableCohomologyTheory.spaceModule
/--
info: 'TopComb.StableCohomologyTheory.spaceModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.spaceModule

#check @TopComb.StableHomologyTheory.capProduct
/--
info: 'TopComb.StableHomologyTheory.capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.capProduct

#check @TopComb.StableHomologyTheory.spaceModule
/--
info: 'TopComb.StableHomologyTheory.spaceModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.spaceModule

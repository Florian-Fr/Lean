module

import TopComb.EquivariantHomotopy.InductionCategoryLie.OrbitClassGroups
import TopComb.EquivariantHomotopy.InductionCategoryLie.UniversalGreenFunctor

/-! The induction category of a compact Lie group: ordinary morphisms, transfers and duality,
Mackey functors, and the universal Green functor. Each
`#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.RetractSpans.orbit
/--
info: 'TopComb.RetractSpans.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbit

#check @TopComb.RetractSpans.homOf
/--
info: 'TopComb.RetractSpans.homOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.homOf

#check @TopComb.RetractSpans.homOf_surjective
/--
info: 'TopComb.RetractSpans.homOf_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.homOf_surjective

#check @TopComb.RetractSpans.homOf_comp_eq
/--
info: 'TopComb.RetractSpans.homOf_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.homOf_comp_eq

#check @TopComb.RetractSpans.orbitOver
/--
info: 'TopComb.RetractSpans.orbitOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitOver

#check @TopComb.RetractSpans.span
/--
info: 'TopComb.RetractSpans.span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.span

#check @TopComb.RetractSpans.ordinary
/--
info: 'TopComb.RetractSpans.ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.ordinary

#check @TopComb.RetractSpans.transfer
/--
info: 'TopComb.RetractSpans.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.transfer

#check @TopComb.RetractSpans.gHomotopic_lift
/--
info: 'TopComb.RetractSpans.gHomotopic_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.gHomotopic_lift

#check @TopComb.RetractSpans.span_eq_of_isGHomotopyEquiv
/--
info: 'TopComb.RetractSpans.span_eq_of_isGHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.span_eq_of_isGHomotopyEquiv

#check @TopComb.RetractSpans.span_congr
/--
info: 'TopComb.RetractSpans.span_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.span_congr

#check @TopComb.RetractSpans.span_comp_ordinary
/--
info: 'TopComb.RetractSpans.span_comp_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.span_comp_ordinary

#check @TopComb.RetractSpans.transfer_comp_span
/--
info: 'TopComb.RetractSpans.transfer_comp_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.transfer_comp_span

#check @TopComb.RetractSpans.span_eq_transfer_comp_ordinary
/--
info: 'TopComb.RetractSpans.span_eq_transfer_comp_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.span_eq_transfer_comp_ordinary

#check @TopComb.RetractSpans.ordinary_id
/--
info: 'TopComb.RetractSpans.ordinary_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.ordinary_id

#check @TopComb.RetractSpans.transfer_id
/--
info: 'TopComb.RetractSpans.transfer_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.transfer_id

#check @TopComb.RetractSpans.ordinary_comp
/--
info: 'TopComb.RetractSpans.ordinary_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.ordinary_comp

#check @TopComb.RetractSpans.transfer_comp
/--
info: 'TopComb.RetractSpans.transfer_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.transfer_comp

#check @TopComb.RetractSpans.ordinary_congr
/--
info: 'TopComb.RetractSpans.ordinary_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.ordinary_congr

#check @TopComb.RetractSpans.transfer_congr
/--
info: 'TopComb.RetractSpans.transfer_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.transfer_congr

#check @TopComb.RetractSpans.dual
/--
info: 'TopComb.RetractSpans.dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual

#check @TopComb.RetractSpans.dual_homOf
/--
info: 'TopComb.RetractSpans.dual_homOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_homOf

#check @TopComb.RetractSpans.dual_dual
/--
info: 'TopComb.RetractSpans.dual_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_dual

#check @TopComb.RetractSpans.dual_add
/--
info: 'TopComb.RetractSpans.dual_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_add

#check @TopComb.RetractSpans.dual_comp
/--
info: 'TopComb.RetractSpans.dual_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_comp

#check @TopComb.RetractSpans.dual_span
/--
info: 'TopComb.RetractSpans.dual_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_span

#check @TopComb.RetractSpans.dual_ordinary
/--
info: 'TopComb.RetractSpans.dual_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_ordinary

#check @TopComb.RetractSpans.dual_transfer
/--
info: 'TopComb.RetractSpans.dual_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_transfer

#check @TopComb.RetractSpans.dual_id
/--
info: 'TopComb.RetractSpans.dual_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_id

#check @TopComb.RetractSpans.dualFunctor
/--
info: 'TopComb.RetractSpans.dualFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dualFunctor

#check @TopComb.RetractSpans.dualFunctor_comp_leftOp
/--
info: 'TopComb.RetractSpans.dualFunctor_comp_leftOp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dualFunctor_comp_leftOp

#check @TopComb.RetractSpans.leftOp_comp_dualFunctor
/--
info: 'TopComb.RetractSpans.leftOp_comp_dualFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.leftOp_comp_dualFunctor

#check @TopComb.RetractSpans.dualEquivalence
/--
info: 'TopComb.RetractSpans.dualEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dualEquivalence

#check @TopComb.orbitHomotopyRel
/--
info: 'TopComb.orbitHomotopyRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitHomotopyRel

#check @TopComb.HomotopyOrbitCat
/--
info: 'TopComb.HomotopyOrbitCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat

#check @TopComb.HomotopyOrbitCat.of
/--
info: 'TopComb.HomotopyOrbitCat.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.of

#check @TopComb.HomotopyOrbitCat.homMk
/--
info: 'TopComb.HomotopyOrbitCat.homMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.homMk

#check @TopComb.HomotopyOrbitCat.homMk_eq_iff
/--
info: 'TopComb.HomotopyOrbitCat.homMk_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.homMk_eq_iff

#check @TopComb.HomotopyOrbitCat.homMk_surjective
/--
info: 'TopComb.HomotopyOrbitCat.homMk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.homMk_surjective

#check @TopComb.HomotopyOrbitCat.homEquiv
/--
info: 'TopComb.HomotopyOrbitCat.homEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.homEquiv

#check @TopComb.HomotopyOrbitCat.homEquiv_mk
/--
info: 'TopComb.HomotopyOrbitCat.homEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.homEquiv_mk

#check @TopComb.OrbitCat.toSpans
/--
info: 'TopComb.OrbitCat.toSpans' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCat.toSpans

#check @TopComb.OrbitCat.toGMap
/--
info: 'TopComb.OrbitCat.toGMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCat.toGMap

#check @TopComb.OrbitCat.ordinaryFunctor
/--
info: 'TopComb.OrbitCat.ordinaryFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCat.ordinaryFunctor

#check @TopComb.HomotopyOrbitCat.ordinaryFunctor
/--
info: 'TopComb.HomotopyOrbitCat.ordinaryFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.ordinaryFunctor

#check @TopComb.HomotopyOrbitCat.ordinaryFunctor_map
/--
info: 'TopComb.HomotopyOrbitCat.ordinaryFunctor_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.ordinaryFunctor_map

#check @TopComb.HomotopyOrbitCat.transferFunctor
/--
info: 'TopComb.HomotopyOrbitCat.transferFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.transferFunctor

#check @TopComb.HomotopyOrbitCat.transferFunctor_map
/--
info: 'TopComb.HomotopyOrbitCat.transferFunctor_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyOrbitCat.transferFunctor_map

#check @TopComb.RetractSpans.OrbitDiagram
/--
info: 'TopComb.RetractSpans.OrbitDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram

#check @TopComb.RetractSpans.OrbitDiagram.Equivalent
/--
info: 'TopComb.RetractSpans.OrbitDiagram.Equivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.Equivalent

#check @TopComb.RetractSpans.OrbitDiagram.equivalence_equivalent
/--
info: 'TopComb.RetractSpans.OrbitDiagram.equivalence_equivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.equivalence_equivalent

#check @TopComb.RetractSpans.OrbitDiagram.component
/--
info: 'TopComb.RetractSpans.OrbitDiagram.component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.component

#check @TopComb.RetractSpans.OrbitDiagram.point
/--
info: 'TopComb.RetractSpans.OrbitDiagram.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.point

#check @TopComb.RetractSpans.OrbitDiagram.point_mem
/--
info: 'TopComb.RetractSpans.OrbitDiagram.point_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.point_mem

#check @TopComb.RetractSpans.OrbitDiagram.component_eq_ofPoint
/--
info: 'TopComb.RetractSpans.OrbitDiagram.component_eq_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.component_eq_ofPoint

#check @TopComb.RetractSpans.OrbitDiagram.equivalent_iff
/--
info: 'TopComb.RetractSpans.OrbitDiagram.equivalent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.equivalent_iff

#check @TopComb.RetractSpans.OrbitDiagram.classEquiv
/--
info: 'TopComb.RetractSpans.OrbitDiagram.classEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.classEquiv

#check @TopComb.RetractSpans.OrbitDiagram.classEquiv_mk
/--
info: 'TopComb.RetractSpans.OrbitDiagram.classEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitDiagram.classEquiv_mk

#check @TopComb.RetractSpans.span_eq_orbitClass
/--
info: 'TopComb.RetractSpans.span_eq_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.span_eq_orbitClass

#check @TopComb.RetractSpans.diagramBasis
/--
info: 'TopComb.RetractSpans.diagramBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.diagramBasis

#check @TopComb.RetractSpans.diagramBasis_mk
/--
info: 'TopComb.RetractSpans.diagramBasis_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.diagramBasis_mk

#check @TopComb.RetractSpans.hom_induction
/--
info: 'TopComb.RetractSpans.hom_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.hom_induction

#check @TopComb.RetractSpans.point
/--
info: 'TopComb.RetractSpans.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.point

#check @TopComb.RetractSpans.OrbitClasses
/--
info: 'TopComb.RetractSpans.OrbitClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.OrbitClasses

#check @TopComb.RetractSpans.toPointOrbit
/--
info: 'TopComb.RetractSpans.toPointOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.toPointOrbit

#check @TopComb.RetractSpans.pointHomEquiv
/--
info: 'TopComb.RetractSpans.pointHomEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.pointHomEquiv

#check @TopComb.RetractSpans.pointHomEquiv_of
/--
info: 'TopComb.RetractSpans.pointHomEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.pointHomEquiv_of

#check @TopComb.RetractSpans.orbitAct
/--
info: 'TopComb.RetractSpans.orbitAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct

#check @TopComb.RetractSpans.pointHomEquiv_orbitAct
/--
info: 'TopComb.RetractSpans.pointHomEquiv_orbitAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.pointHomEquiv_orbitAct

#check @TopComb.RetractSpans.orbitAct_id
/--
info: 'TopComb.RetractSpans.orbitAct_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_id

#check @TopComb.RetractSpans.orbitAct_comp
/--
info: 'TopComb.RetractSpans.orbitAct_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_comp

#check @TopComb.RetractSpans.orbitAct_of_eq
/--
info: 'TopComb.RetractSpans.orbitAct_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_of_eq

#check @TopComb.RetractSpans.orbitDiagonal
/--
info: 'TopComb.RetractSpans.orbitDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitDiagonal

#check @TopComb.RetractSpans.orbitPullback
/--
info: 'TopComb.RetractSpans.orbitPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitPullback

#check @TopComb.RetractSpans.orbitAct_ordinary_of
/--
info: 'TopComb.RetractSpans.orbitAct_ordinary_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_ordinary_of

#check @TopComb.RetractSpans.orbitAct_transfer_of
/--
info: 'TopComb.RetractSpans.orbitAct_transfer_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_transfer_of

#check @TopComb.RetractSpans.orbitAct_transfer
/--
info: 'TopComb.RetractSpans.orbitAct_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_transfer

#check @TopComb.RetractSpans.delta
/--
info: 'TopComb.RetractSpans.delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.delta

#check @TopComb.RetractSpans.delta_of
/--
info: 'TopComb.RetractSpans.delta_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.delta_of

#check @TopComb.RetractSpans.orbitClasses_mul_def
/--
info: 'TopComb.RetractSpans.orbitClasses_mul_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClasses_mul_def

#check @TopComb.RetractSpans.orbitClasses_one_def
/--
info: 'TopComb.RetractSpans.orbitClasses_one_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClasses_one_def

#check @TopComb.RetractSpans.orbitClasses_mul_eq
/--
info: 'TopComb.RetractSpans.orbitClasses_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClasses_mul_eq

#check @TopComb.RetractSpans.orbitFibreProduct
/--
info: 'TopComb.RetractSpans.orbitFibreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitFibreProduct

#check @TopComb.RetractSpans.continuous_orbitFibreProduct
/--
info: 'TopComb.RetractSpans.continuous_orbitFibreProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.continuous_orbitFibreProduct

#check @TopComb.RetractSpans.orbitFibreProduct.fst
/--
info: 'TopComb.RetractSpans.orbitFibreProduct.fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitFibreProduct.fst

#check @TopComb.RetractSpans.orbitFibreProduct.snd
/--
info: 'TopComb.RetractSpans.orbitFibreProduct.snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitFibreProduct.snd

#check @TopComb.RetractSpans.orbitClasses_of_mul_of
/--
info: 'TopComb.RetractSpans.orbitClasses_of_mul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClasses_of_mul_of

#check @TopComb.RetractSpans.delta_mul
/--
info: 'TopComb.RetractSpans.delta_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.delta_mul

#check @TopComb.RetractSpans.delta_one
/--
info: 'TopComb.RetractSpans.delta_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.delta_one

#check @TopComb.RetractSpans.orbitClasses_mul_comm
/--
info: 'TopComb.RetractSpans.orbitClasses_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClasses_mul_comm

#check @TopComb.RetractSpans.deltaRingHom
/--
info: 'TopComb.RetractSpans.deltaRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.deltaRingHom

#check @TopComb.RetractSpans.deltaRingHom_apply
/--
info: 'TopComb.RetractSpans.deltaRingHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.deltaRingHom_apply

#check @TopComb.RetractSpans.dual_delta
/--
info: 'TopComb.RetractSpans.dual_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.dual_delta

#check @TopComb.RetractSpans.ordinary_comp_delta
/--
info: 'TopComb.RetractSpans.ordinary_comp_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.ordinary_comp_delta

#check @TopComb.RetractSpans.delta_comp_transfer
/--
info: 'TopComb.RetractSpans.delta_comp_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.delta_comp_transfer

#check @TopComb.RetractSpans.delta_map
/--
info: 'TopComb.RetractSpans.delta_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.delta_map

#check @TopComb.RetractSpans.orbitAct_ordinary_mul
/--
info: 'TopComb.RetractSpans.orbitAct_ordinary_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_ordinary_mul

#check @TopComb.RetractSpans.mul_orbitAct_transfer
/--
info: 'TopComb.RetractSpans.mul_orbitAct_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.mul_orbitAct_transfer

#check @TopComb.RetractSpans.orbitAct_transfer_mul
/--
info: 'TopComb.RetractSpans.orbitAct_transfer_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_transfer_mul

#check @TopComb.EulerClassGroup.of_eq_of_bijective
/--
info: 'TopComb.EulerClassGroup.of_eq_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_eq_of_bijective

#check @TopComb.RetractSpans.unitFibre
/--
info: 'TopComb.RetractSpans.unitFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.unitFibre

#check @TopComb.RetractSpans.orbitClassAddEquiv
/--
info: 'TopComb.RetractSpans.orbitClassAddEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassAddEquiv

#check @TopComb.RetractSpans.orbitClassAddEquiv_of
/--
info: 'TopComb.RetractSpans.orbitClassAddEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassAddEquiv_of

#check @TopComb.RetractSpans.orbitClassAddEquiv_of_eq
/--
info: 'TopComb.RetractSpans.orbitClassAddEquiv_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassAddEquiv_of_eq

#check @TopComb.RetractSpans.orbitClassEquiv
/--
info: 'TopComb.RetractSpans.orbitClassEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassEquiv

#check @TopComb.RetractSpans.orbitClassEquiv_apply
/--
info: 'TopComb.RetractSpans.orbitClassEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassEquiv_apply

#check @TopComb.RetractSpans.orbitClassEquiv_of
/--
info: 'TopComb.RetractSpans.orbitClassEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassEquiv_of

#check @TopComb.RetractSpans.orbitInduced
/--
info: 'TopComb.RetractSpans.orbitInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitInduced

#check @TopComb.RetractSpans.orbitInduced_map_mk
/--
info: 'TopComb.RetractSpans.orbitInduced_map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitInduced_map_mk

#check @TopComb.RetractSpans.orbitInducedPoint
/--
info: 'TopComb.RetractSpans.orbitInducedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitInducedPoint

#check @TopComb.RetractSpans.orbitClassEquiv_symm_of
/--
info: 'TopComb.RetractSpans.orbitClassEquiv_symm_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassEquiv_symm_of

#check @TopComb.RetractSpans.conj_mem_of_map_one
/--
info: 'TopComb.RetractSpans.conj_mem_of_map_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.conj_mem_of_map_one

#check @TopComb.RetractSpans.conjHom
/--
info: 'TopComb.RetractSpans.conjHom' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.conjHom

#check @TopComb.RetractSpans.continuous_conjHom
/--
info: 'TopComb.RetractSpans.continuous_conjHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.continuous_conjHom

#check @TopComb.RetractSpans.injective_conjHom
/--
info: 'TopComb.RetractSpans.injective_conjHom' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.injective_conjHom

#check @TopComb.RetractSpans.conjSubgroup
/--
info: 'TopComb.RetractSpans.conjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.conjSubgroup

#check @TopComb.RetractSpans.conjSubgroupEquiv
/--
info: 'TopComb.RetractSpans.conjSubgroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.conjSubgroupEquiv

#check @TopComb.RetractSpans.conjHom_conjSubgroupEquiv
/--
info: 'TopComb.RetractSpans.conjHom_conjSubgroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.conjHom_conjSubgroupEquiv

#check @TopComb.RetractSpans.conjSubgroupEquiv_mk
/--
info: 'TopComb.RetractSpans.conjSubgroupEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.conjSubgroupEquiv_mk

#check @TopComb.RetractSpans.continuous_conjSubgroupEquiv
/--
info: 'TopComb.RetractSpans.continuous_conjSubgroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.continuous_conjSubgroupEquiv

#check @TopComb.RetractSpans.conjSpace
/--
info: 'TopComb.RetractSpans.conjSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.conjSpace

#check @TopComb.RetractSpans.orbitClassEquiv_ordinary
/--
info: 'TopComb.RetractSpans.orbitClassEquiv_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassEquiv_ordinary

#check @TopComb.RetractSpans.orbitClassEquiv_transfer
/--
info: 'TopComb.RetractSpans.orbitClassEquiv_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClassEquiv_transfer

#check @TopComb.OrbitMackeyFunctor
/--
info: 'TopComb.OrbitMackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor

#check @TopComb.OrbitMackeyFunctor.value
/--
info: 'TopComb.OrbitMackeyFunctor.value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.value

#check @TopComb.OrbitMackeyFunctor.act
/--
info: 'TopComb.OrbitMackeyFunctor.act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.act

#check @TopComb.OrbitMackeyFunctor.act_id
/--
info: 'TopComb.OrbitMackeyFunctor.act_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.act_id

#check @TopComb.OrbitMackeyFunctor.act_comp
/--
info: 'TopComb.OrbitMackeyFunctor.act_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.act_comp

#check @TopComb.OrbitMackeyFunctor.act_add
/--
info: 'TopComb.OrbitMackeyFunctor.act_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.act_add

#check @TopComb.OrbitMackeyFunctor.act_zero
/--
info: 'TopComb.OrbitMackeyFunctor.act_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.act_zero

#check @TopComb.OrbitMackeyFunctor.act_neg
/--
info: 'TopComb.OrbitMackeyFunctor.act_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.act_neg

#check @TopComb.OrbitMackeyFunctor.app_act
/--
info: 'TopComb.OrbitMackeyFunctor.app_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.app_act

#check @TopComb.OrbitMackeyFunctor.pull
/--
info: 'TopComb.OrbitMackeyFunctor.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.pull

#check @TopComb.OrbitMackeyFunctor.push
/--
info: 'TopComb.OrbitMackeyFunctor.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.push

#check @TopComb.OrbitMackeyFunctor.contravariant
/--
info: 'TopComb.OrbitMackeyFunctor.contravariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.contravariant

#check @TopComb.OrbitMackeyFunctor.covariant
/--
info: 'TopComb.OrbitMackeyFunctor.covariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.covariant

#check @TopComb.OrbitMackeyFunctor.pull_id
/--
info: 'TopComb.OrbitMackeyFunctor.pull_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.pull_id

#check @TopComb.OrbitMackeyFunctor.push_id
/--
info: 'TopComb.OrbitMackeyFunctor.push_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.push_id

#check @TopComb.OrbitMackeyFunctor.pull_comp
/--
info: 'TopComb.OrbitMackeyFunctor.pull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.pull_comp

#check @TopComb.OrbitMackeyFunctor.push_comp
/--
info: 'TopComb.OrbitMackeyFunctor.push_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.push_comp

#check @TopComb.OrbitMackeyFunctor.act_span
/--
info: 'TopComb.OrbitMackeyFunctor.act_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.act_span

#check @TopComb.OrbitMackeyFunctor.restrictScalars
/--
info: 'TopComb.OrbitMackeyFunctor.restrictScalars' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.restrictScalars

#check @TopComb.OrbitMackeyPairing
/--
info: 'TopComb.OrbitMackeyPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyPairing

#check @TopComb.OrbitMackeyPairing.ofMaps
/--
info: 'TopComb.OrbitMackeyPairing.ofMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyPairing.ofMaps

#check @TopComb.OrbitGreenFunctor
/--
info: 'TopComb.OrbitGreenFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor

#check @TopComb.OrbitGreenFunctor.Value
/--
info: 'TopComb.OrbitGreenFunctor.Value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.Value

#check @TopComb.OrbitGreenFunctor.mul_def
/--
info: 'TopComb.OrbitGreenFunctor.mul_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.mul_def

#check @TopComb.OrbitGreenFunctor.one_def
/--
info: 'TopComb.OrbitGreenFunctor.one_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.one_def

#check @TopComb.OrbitGreenFunctor.pullAlgHom
/--
info: 'TopComb.OrbitGreenFunctor.pullAlgHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.pullAlgHom

#check @TopComb.OrbitGreenModule
/--
info: 'TopComb.OrbitGreenModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenModule

#check @TopComb.OrbitGreenModule.regular
/--
info: 'TopComb.OrbitGreenModule.regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenModule.regular

#check @TopComb.OrbitGreenModule.module
/--
info: 'TopComb.OrbitGreenModule.module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenModule.module

#check @TopComb.OrbitGreenHom
/--
info: 'TopComb.OrbitGreenHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenHom

#check @TopComb.RetractSpans.pointHomEquiv_one
/--
info: 'TopComb.RetractSpans.pointHomEquiv_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.pointHomEquiv_one

#check @TopComb.RetractSpans.orbitAct_ordinary_one
/--
info: 'TopComb.RetractSpans.orbitAct_ordinary_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitAct_ordinary_one

#check @TopComb.RetractSpans.orbitClasses_induction
/--
info: 'TopComb.RetractSpans.orbitClasses_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.orbitClasses_induction

#check @TopComb.RetractSpans.delta_transfer_one
/--
info: 'TopComb.RetractSpans.delta_transfer_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractSpans.delta_transfer_one

#check @TopComb.OrbitMackeyFunctor.classAct
/--
info: 'TopComb.OrbitMackeyFunctor.classAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classAct

#check @TopComb.OrbitMackeyFunctor.classAct_apply
/--
info: 'TopComb.OrbitMackeyFunctor.classAct_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classAct_apply

#check @TopComb.OrbitMackeyFunctor.classAct_transfer_one
/--
info: 'TopComb.OrbitMackeyFunctor.classAct_transfer_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classAct_transfer_one

#check @TopComb.OrbitMackeyFunctor.pull_classAct
/--
info: 'TopComb.OrbitMackeyFunctor.pull_classAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.pull_classAct

#check @TopComb.OrbitMackeyFunctor.classAct_push
/--
info: 'TopComb.OrbitMackeyFunctor.classAct_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classAct_push

#check @TopComb.OrbitMackeyFunctor.classAct_transfer
/--
info: 'TopComb.OrbitMackeyFunctor.classAct_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classAct_transfer

#check @TopComb.orbitClassMackey
/--
info: 'TopComb.orbitClassMackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassMackey

#check @TopComb.orbitClassMackey_act
/--
info: 'TopComb.orbitClassMackey_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassMackey_act

#check @TopComb.orbitClassMackey_pull
/--
info: 'TopComb.orbitClassMackey_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassMackey_pull

#check @TopComb.orbitClassMackey_push
/--
info: 'TopComb.orbitClassMackey_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassMackey_push

#check @TopComb.OrbitMackeyFunctor.classPairing
/--
info: 'TopComb.OrbitMackeyFunctor.classPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classPairing

#check @TopComb.OrbitMackeyFunctor.classPairing_mul
/--
info: 'TopComb.OrbitMackeyFunctor.classPairing_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classPairing_mul

#check @TopComb.OrbitMackeyFunctor.classPairing_mul_act
/--
info: 'TopComb.OrbitMackeyFunctor.classPairing_mul_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classPairing_mul_act

#check @TopComb.orbitClassMackey_mul
/--
info: 'TopComb.orbitClassMackey_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassMackey_mul

#check @TopComb.orbitClassGreen
/--
info: 'TopComb.orbitClassGreen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassGreen

#check @TopComb.orbitClassGreen_mul
/--
info: 'TopComb.orbitClassGreen_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassGreen_mul

#check @TopComb.orbitClassGreenValue
/--
info: 'TopComb.orbitClassGreenValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitClassGreenValue

#check @TopComb.OrbitMackeyFunctor.classModule
/--
info: 'TopComb.OrbitMackeyFunctor.classModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitMackeyFunctor.classModule

#check @TopComb.OrbitGreenFunctor.classAct_mul
/--
info: 'TopComb.OrbitGreenFunctor.classAct_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.classAct_mul

#check @TopComb.OrbitGreenFunctor.unitHom
/--
info: 'TopComb.OrbitGreenFunctor.unitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitHom

#check @TopComb.OrbitGreenFunctor.unitHom_apply
/--
info: 'TopComb.OrbitGreenFunctor.unitHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitHom_apply

#check @TopComb.OrbitGreenFunctor.unitHom_transfer_one
/--
info: 'TopComb.OrbitGreenFunctor.unitHom_transfer_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitHom_transfer_one

#check @TopComb.OrbitGreenFunctor.unitHom_pull
/--
info: 'TopComb.OrbitGreenFunctor.unitHom_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitHom_pull

#check @TopComb.OrbitGreenFunctor.unitHom_push
/--
info: 'TopComb.OrbitGreenFunctor.unitHom_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitHom_push

#check @TopComb.OrbitGreenFunctor.unitHom_act
/--
info: 'TopComb.OrbitGreenFunctor.unitHom_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitHom_act

#check @TopComb.OrbitGreenFunctor.unitGreenHom
/--
info: 'TopComb.OrbitGreenFunctor.unitGreenHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitGreenHom

#check @TopComb.OrbitGreenFunctor.unitGreenHom_app
/--
info: 'TopComb.OrbitGreenFunctor.unitGreenHom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitGreenFunctor.unitGreenHom_app

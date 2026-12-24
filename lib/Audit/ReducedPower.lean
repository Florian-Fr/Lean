module

import TopComb.CechBorel.PowerCech
import TopComb.CechBorel.PowerCochains
import TopComb.CechBorel.PowerOperations
import TopComb.CechBorel.PowerRing
import TopComb.CechBorel.PowerTuple
import TopComb.Cohomology.ReducedPower.Cartan
import TopComb.Cohomology.ReducedPower.Cyclic
import TopComb.Cohomology.ReducedPower.Detection
import TopComb.Cohomology.ReducedPower.LowestPower
import TopComb.Cohomology.ReducedPower.Multilinear
import TopComb.Cohomology.ReducedPower.Operations
import TopComb.Cohomology.ReducedPower.Products
import TopComb.Cohomology.ReducedPower.Rotation
import TopComb.Cohomology.ReducedPower.Shift
import TopComb.Cohomology.ReducedPower.Systems

/-! # Axiom audit of the library: reduced powers

Prints the statements on the reduced powers `Pⁱ`, `p` odd, of cocycles of even degree on simplicial
sets and of Čech–Borel and Čech cohomology classes, used for Section 3 of Chapter VII of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ReducedPower.lean`. -/

#check TopComb.Cech.reducedPower
/-- info: 'TopComb.Cech.reducedPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reducedPower

#check TopComb.Cech.trivialGroupIso_reducedPower
/-- info: 'TopComb.Cech.trivialGroupIso_reducedPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialGroupIso_reducedPower

#check TopComb.Cech.trivialGroupIso_reducedPower_apply
/-- info: 'TopComb.Cech.trivialGroupIso_reducedPower_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialGroupIso_reducedPower_apply

#check TopComb.Cech.exists_trivialGroupIso_eq_prime
/-- info: 'TopComb.Cech.exists_trivialGroupIso_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_trivialGroupIso_eq_prime

#check TopComb.Cech.reducedPower_zero
/-- info: 'TopComb.Cech.reducedPower_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reducedPower_zero

#check TopComb.Cech.reducedPower_eq_zero
/-- info: 'TopComb.Cech.reducedPower_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reducedPower_eq_zero

#check TopComb.Cech.reducedPower_cup
/-- info: 'TopComb.Cech.reducedPower_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reducedPower_cup

#check TopComb.Cech.reducedPower_naturality
/-- info: 'TopComb.Cech.reducedPower_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reducedPower_naturality

#check TopComb.Cech.cohomologyMap_reducedPower
/-- info: 'TopComb.Cech.cohomologyMap_reducedPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_reducedPower

#check TopComb.CechBorel.toCech_reducedPower
/-- info: 'TopComb.CechBorel.toCech_reducedPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCech_reducedPower

#check TopComb.CechBorel.fromBase_reducedPower
/-- info: 'TopComb.CechBorel.fromBase_reducedPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fromBase_reducedPower

#check TopComb.CechBorel.TupleFamily
/-- info: 'TopComb.CechBorel.TupleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleFamily

#check TopComb.CechBorel.TupleFamily.map
/-- info: 'TopComb.CechBorel.TupleFamily.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleFamily.map

#check TopComb.CechBorel.TupleFamily.pair
/-- info: 'TopComb.CechBorel.TupleFamily.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.TupleFamily.pair

#check TopComb.CechBorel.evalCochain
/-- info: 'TopComb.CechBorel.evalCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalCochain

#check TopComb.CechBorel.succAbove_eq_face
/-- info: 'TopComb.CechBorel.succAbove_eq_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.succAbove_eq_face

#check TopComb.CechBorel.coboundary_evalCochain
/-- info: 'TopComb.CechBorel.coboundary_evalCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coboundary_evalCochain

#check TopComb.CechBorel.cocycleClass_eq_zero_of_mem_cob
/-- info: 'TopComb.CechBorel.cocycleClass_eq_zero_of_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_eq_zero_of_mem_cob

#check TopComb.CechBorel.axisReduced
/-- info: 'TopComb.CechBorel.axisReduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.axisReduced

#check TopComb.CechBorel.cocycleClass_eq_zero_of_mem_cob_prod
/-- info: 'TopComb.CechBorel.cocycleClass_eq_zero_of_mem_cob_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_eq_zero_of_mem_cob_prod

#check TopComb.CechBorel.cochainFamily
/-- info: 'TopComb.CechBorel.cochainFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainFamily

#check TopComb.CechBorel.cochainFamily_eq_zero
/-- info: 'TopComb.CechBorel.cochainFamily_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainFamily_eq_zero

#check TopComb.CechBorel.cochainD_cochainFamily
/-- info: 'TopComb.CechBorel.cochainD_cochainFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cochainD_cochainFamily

#check TopComb.CechBorel.cocycleFamily
/-- info: 'TopComb.CechBorel.cocycleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleFamily

#check TopComb.CechBorel.cocycleFamily_eq_zero
/-- info: 'TopComb.CechBorel.cocycleFamily_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleFamily_eq_zero

#check TopComb.CechBorel.rawPowerDiagram
/-- info: 'TopComb.CechBorel.rawPowerDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPowerDiagram

#check TopComb.CechBorel.rawPower
/-- info: 'TopComb.CechBorel.rawPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPower

#check TopComb.CechBorel.toCohomologyIn_rawPower
/-- info: 'TopComb.CechBorel.toCohomologyIn_rawPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_rawPower

#check TopComb.CechBorel.rawPower_toCohomologyIn
/-- info: 'TopComb.CechBorel.rawPower_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPower_toCohomologyIn

#check TopComb.CechBorel.rawPower_eq_zero_of_gt
/-- info: 'TopComb.CechBorel.rawPower_eq_zero_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPower_eq_zero_of_gt

#check TopComb.CechBorel.rawPower_cup
/-- info: 'TopComb.CechBorel.rawPower_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPower_cup

#check TopComb.CechBorel.rawPower_cup_self
/-- info: 'TopComb.CechBorel.rawPower_cup_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPower_cup_self

#check TopComb.CechBorel.rawPower_naturality
/-- info: 'TopComb.CechBorel.rawPower_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPower_naturality

#check TopComb.CechBorel.exists_rawPower_self
/-- info: 'TopComb.CechBorel.exists_rawPower_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_rawPower_self

#check TopComb.CechBorel.exists_powerScalar
/-- info: 'TopComb.CechBorel.exists_powerScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_powerScalar

#check TopComb.CechBorel.powerScalar
/-- info: 'TopComb.CechBorel.powerScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.powerScalar

#check TopComb.CechBorel.powerScalar_ne_zero
/-- info: 'TopComb.CechBorel.powerScalar_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.powerScalar_ne_zero

#check TopComb.CechBorel.rawPower_self
/-- info: 'TopComb.CechBorel.rawPower_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rawPower_self

#check TopComb.CechBorel.reducedPower
/-- info: 'TopComb.CechBorel.reducedPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.reducedPower

#check TopComb.CechBorel.reducedPower_apply
/-- info: 'TopComb.CechBorel.reducedPower_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.reducedPower_apply

#check TopComb.CechBorel.reducedPower_zero
/-- info: 'TopComb.CechBorel.reducedPower_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.reducedPower_zero

#check TopComb.CechBorel.reducedPower_eq_zero
/-- info: 'TopComb.CechBorel.reducedPower_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.reducedPower_eq_zero

#check TopComb.CechBorel.reducedPower_cup
/-- info: 'TopComb.CechBorel.reducedPower_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.reducedPower_cup

#check TopComb.CechBorel.reducedPower_naturality
/-- info: 'TopComb.CechBorel.reducedPower_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.reducedPower_naturality

#check TopComb.CechBorel.cohomologyInMap_reducedPower
/-- info: 'TopComb.CechBorel.cohomologyInMap_reducedPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInMap_reducedPower

#check TopComb.CechBorel.of_toCohomologyIn_cast
/-- info: 'TopComb.CechBorel.of_toCohomologyIn_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_toCohomologyIn_cast

#check TopComb.CechBorel.of_reducedPower_top
/-- info: 'TopComb.CechBorel.of_reducedPower_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_reducedPower_top

#check TopComb.CechBorel.ringPower
/-- info: 'TopComb.CechBorel.ringPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower

#check TopComb.CechBorel.ringPower_of
/-- info: 'TopComb.CechBorel.ringPower_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower_of

#check TopComb.CechBorel.ringPower_eq_zero
/-- info: 'TopComb.CechBorel.ringPower_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower_eq_zero

#check TopComb.CechBorel.ringPower_top
/-- info: 'TopComb.CechBorel.ringPower_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower_top

#check TopComb.CechBorel.of_reducedPower_zero
/-- info: 'TopComb.CechBorel.of_reducedPower_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.of_reducedPower_zero

#check TopComb.CechBorel.ringPower_one_mul
/-- info: 'TopComb.CechBorel.ringPower_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower_one_mul

#check TopComb.CechBorel.borelRingMap_ringPower
/-- info: 'TopComb.CechBorel.borelRingMap_ringPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.borelRingMap_ringPower

#check TopComb.CechBorel.exists_pull_eq_of
/-- info: 'TopComb.CechBorel.exists_pull_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_pull_eq_of

#check TopComb.CechBorel.ringPower_one_pull
/-- info: 'TopComb.CechBorel.ringPower_one_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringPower_one_pull

#check TopComb.Cech.ringPower
/-- info: 'TopComb.Cech.ringPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringPower

#check TopComb.Cech.ringPower_of
/-- info: 'TopComb.Cech.ringPower_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringPower_of

#check TopComb.Cech.cohomologyRingMap_ringPower
/-- info: 'TopComb.Cech.cohomologyRingMap_ringPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRingMap_ringPower

#check TopComb.Cech.degreePart_ringPower_of_ne
/-- info: 'TopComb.Cech.degreePart_ringPower_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.degreePart_ringPower_of_ne

#check TopComb.Cech.ringPower_eq_zero
/-- info: 'TopComb.Cech.ringPower_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringPower_eq_zero

#check TopComb.CechBorel.fibreRingMap_ringPower
/-- info: 'TopComb.CechBorel.fibreRingMap_ringPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fibreRingMap_ringPower

#check TopComb.CechBorel.baseRingMap_ringPower
/-- info: 'TopComb.CechBorel.baseRingMap_ringPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.baseRingMap_ringPower

#check TopComb.Cech.ringPower_top
/-- info: 'TopComb.Cech.ringPower_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringPower_top

#check TopComb.Cech.ringPower_one_mul
/-- info: 'TopComb.Cech.ringPower_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringPower_one_mul

#check TopComb.CechBorel.dehomogenize_ringPower_one
/-- info: 'TopComb.CechBorel.dehomogenize_ringPower_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.dehomogenize_ringPower_one

#check TopComb.CechBorel.exists_linearMap_of_additive
/-- info: 'TopComb.CechBorel.exists_linearMap_of_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_linearMap_of_additive

#check TopComb.CechBorel.power_zero
/-- info: 'TopComb.CechBorel.power_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.power_zero

#check TopComb.CechBorel.powerCocycle
/-- info: 'TopComb.CechBorel.powerCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.powerCocycle

#check TopComb.CechBorel.powerCocycle_apply
/-- info: 'TopComb.CechBorel.powerCocycle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.powerCocycle_apply

#check TopComb.CechBorel.cupSpans_self
/-- info: 'TopComb.CechBorel.cupSpans_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupSpans_self

#check TopComb.CechBorel.cocycleClass_powerCocycle_add
/-- info: 'TopComb.CechBorel.cocycleClass_powerCocycle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_powerCocycle_add

#check TopComb.CechBorel.cocycleClass_powerCocycle_eq_zero
/-- info: 'TopComb.CechBorel.cocycleClass_powerCocycle_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_powerCocycle_eq_zero

#check TopComb.CechBorel.exists_tuplePower
/-- info: 'TopComb.CechBorel.exists_tuplePower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_tuplePower

#check TopComb.CechBorel.tuplePower
/-- info: 'TopComb.CechBorel.tuplePower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower

#check TopComb.CechBorel.tuplePower_cocycleClass
/-- info: 'TopComb.CechBorel.tuplePower_cocycleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_cocycleClass

#check TopComb.CechBorel.tuplePower_eq_zero_of_mem_cob
/-- info: 'TopComb.CechBorel.tuplePower_eq_zero_of_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_eq_zero_of_mem_cob

#check TopComb.CechBorel.tuplePower_eq_zero_of_lt
/-- info: 'TopComb.CechBorel.tuplePower_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_eq_zero_of_lt

#check TopComb.CechBorel.tuplePower_eq_zero_of_gt
/-- info: 'TopComb.CechBorel.tuplePower_eq_zero_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_eq_zero_of_gt

#check TopComb.CechBorel.tuplePower_eq_zero_of_not_dvd
/-- info: 'TopComb.CechBorel.tuplePower_eq_zero_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_eq_zero_of_not_dvd

#check TopComb.CechBorel.exists_tuplePower_self
/-- info: 'TopComb.CechBorel.exists_tuplePower_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_tuplePower_self

#check TopComb.CechBorel.tuplePower_naturality
/-- info: 'TopComb.CechBorel.tuplePower_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_naturality

#check TopComb.CechBorel.frontPos_eq_seg
/-- info: 'TopComb.CechBorel.frontPos_eq_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.frontPos_eq_seg

#check TopComb.CechBorel.backPos_eq_seg
/-- info: 'TopComb.CechBorel.backPos_eq_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.backPos_eq_seg

#check TopComb.CechBorel.cupPowerCocycle
/-- info: 'TopComb.CechBorel.cupPowerCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupPowerCocycle

#check TopComb.CechBorel.cupPowerCocycle_apply
/-- info: 'TopComb.CechBorel.cupPowerCocycle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupPowerCocycle_apply

#check TopComb.CechBorel.cupPowerCocycle_succ
/-- info: 'TopComb.CechBorel.cupPowerCocycle_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupPowerCocycle_succ

#check TopComb.CechBorel.cupPowerCocycle_one_apply
/-- info: 'TopComb.CechBorel.cupPowerCocycle_one_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupPowerCocycle_one_apply

#check TopComb.CechBorel.tuplePower_top
/-- info: 'TopComb.CechBorel.tuplePower_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_top

#check TopComb.CechBorel.cocycleFamily_cupCocycle
/-- info: 'TopComb.CechBorel.cocycleFamily_cupCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleFamily_cupCocycle

#check TopComb.CechBorel.cupCocycle_powerCocycle_apply
/-- info: 'TopComb.CechBorel.cupCocycle_powerCocycle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cupCocycle_powerCocycle_apply

#check TopComb.CechBorel.sum_up
/-- info: 'TopComb.CechBorel.sum_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sum_up

#check TopComb.CechBorel.cocycleClass_powerCocycle_cup
/-- info: 'TopComb.CechBorel.cocycleClass_powerCocycle_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cocycleClass_powerCocycle_cup

#check TopComb.CechBorel.exists_degree_of_tuplePower_ne_zero
/-- info: 'TopComb.CechBorel.exists_degree_of_tuplePower_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_degree_of_tuplePower_ne_zero

#check TopComb.CechBorel.tuplePower_cup
/-- info: 'TopComb.CechBorel.tuplePower_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tuplePower_cup

#check TopComb.ReducedPower.sum_triangle_right
/-- info: 'TopComb.ReducedPower.sum_triangle_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_triangle_right

#check TopComb.ReducedPower.sum_triangle_both
/-- info: 'TopComb.ReducedPower.sum_triangle_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_triangle_both

#check TopComb.ReducedPower.sum_zmod
/-- info: 'TopComb.ReducedPower.sum_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_zmod

#check TopComb.ReducedPower.PairOperations
/-- info: 'TopComb.ReducedPower.PairOperations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.PairOperations

#check TopComb.ReducedPower.pairRotation
/-- info: 'TopComb.ReducedPower.pairRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pairRotation

#check TopComb.ReducedPower.times
/-- info: 'TopComb.ReducedPower.times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.times

#check TopComb.ReducedPower.act_times
/-- info: 'TopComb.ReducedPower.act_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.act_times

#check TopComb.ReducedPower.mixed
/-- info: 'TopComb.ReducedPower.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mixed

#check TopComb.ReducedPower.mixed_of_even
/-- info: 'TopComb.ReducedPower.mixed_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mixed_of_even

#check TopComb.ReducedPower.mixed_of_odd_even
/-- info: 'TopComb.ReducedPower.mixed_of_odd_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mixed_of_odd_even

#check TopComb.ReducedPower.mixed_of_odd_odd
/-- info: 'TopComb.ReducedPower.mixed_of_odd_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mixed_of_odd_odd

#check TopComb.ReducedPower.times_zero_left
/-- info: 'TopComb.ReducedPower.times_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.times_zero_left

#check TopComb.ReducedPower.times_zero_right
/-- info: 'TopComb.ReducedPower.times_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.times_zero_right

#check TopComb.ReducedPower.mixed_zero_left
/-- info: 'TopComb.ReducedPower.mixed_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mixed_zero_left

#check TopComb.ReducedPower.mixed_zero_right
/-- info: 'TopComb.ReducedPower.mixed_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mixed_zero_right

#check TopComb.ReducedPower.d_mixed
/-- info: 'TopComb.ReducedPower.d_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.d_mixed

#check TopComb.ReducedPower.times_sum_left
/-- info: 'TopComb.ReducedPower.times_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.times_sum_left

#check TopComb.ReducedPower.times_sum_right
/-- info: 'TopComb.ReducedPower.times_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.times_sum_right

#check TopComb.ReducedPower.times_sub_left
/-- info: 'TopComb.ReducedPower.times_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.times_sub_left

#check TopComb.ReducedPower.times_sub_right
/-- info: 'TopComb.ReducedPower.times_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.times_sub_right

#check TopComb.ReducedPower.mixed_step
/-- info: 'TopComb.ReducedPower.mixed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mixed_step

#check TopComb.ReducedPower.productFamily
/-- info: 'TopComb.ReducedPower.productFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.productFamily

#check TopComb.ReducedPower.isResolving_productFamily
/-- info: 'TopComb.ReducedPower.isResolving_productFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.isResolving_productFamily

#check TopComb.ReducedPower.step_powerFamily_zero
/-- info: 'TopComb.ReducedPower.step_powerFamily_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.step_powerFamily_zero

#check TopComb.ReducedPower.cupPull
/-- info: 'TopComb.ReducedPower.cupPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupPull

#check TopComb.ReducedPower.cupPull_apply
/-- info: 'TopComb.ReducedPower.cupPull_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupPull_apply

#check TopComb.ReducedPower.cupPull_step
/-- info: 'TopComb.ReducedPower.cupPull_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupPull_step

#check TopComb.ReducedPower.pairDiag
/-- info: 'TopComb.ReducedPower.pairDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pairDiag

#check TopComb.ReducedPower.pairDiag_act
/-- info: 'TopComb.ReducedPower.pairDiag_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pairDiag_act

#check TopComb.ReducedPower.pairDiag_step
/-- info: 'TopComb.ReducedPower.pairDiag_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pairDiag_step

#check TopComb.ReducedPower.concentrated_pairOperations
/-- info: 'TopComb.ReducedPower.concentrated_pairOperations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.concentrated_pairOperations

#check TopComb.ReducedPower.d_times_topOperation
/-- info: 'TopComb.ReducedPower.d_times_topOperation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.d_times_topOperation

#check TopComb.ReducedPower.pairDiag_cupPull_top
/-- info: 'TopComb.ReducedPower.pairDiag_cupPull_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pairDiag_cupPull_top

#check TopComb.ReducedPower.pairDiag_times_top
/-- info: 'TopComb.ReducedPower.pairDiag_times_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pairDiag_times_top

#check TopComb.ReducedPower.cupPull_sub_times_mem_cob
/-- info: 'TopComb.ReducedPower.cupPull_sub_times_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupPull_sub_times_mem_cob

#check TopComb.ReducedPower.productFamily_top
/-- info: 'TopComb.ReducedPower.productFamily_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.productFamily_top

#check TopComb.ReducedPower.productFamily_above
/-- info: 'TopComb.ReducedPower.productFamily_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.productFamily_above

#check TopComb.ReducedPower.powerProduct
/-- info: 'TopComb.ReducedPower.powerProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.powerProduct

#check TopComb.ReducedPower.pairDiag_productFamily
/-- info: 'TopComb.ReducedPower.pairDiag_productFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pairDiag_productFamily

#check TopComb.ReducedPower.power_cup_mem_cob
/-- info: 'TopComb.ReducedPower.power_cup_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_cup_mem_cob

#check TopComb.ReducedPower.CyclicAction
/-- info: 'TopComb.ReducedPower.CyclicAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction

#check TopComb.ReducedPower.CyclicAction.norm
/-- info: 'TopComb.ReducedPower.CyclicAction.norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.norm

#check TopComb.ReducedPower.CyclicAction.diff
/-- info: 'TopComb.ReducedPower.CyclicAction.diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.diff

#check TopComb.ReducedPower.CyclicAction.step
/-- info: 'TopComb.ReducedPower.CyclicAction.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.step

#check TopComb.ReducedPower.CyclicAction.norm_apply
/-- info: 'TopComb.ReducedPower.CyclicAction.norm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.norm_apply

#check TopComb.ReducedPower.CyclicAction.diff_apply
/-- info: 'TopComb.ReducedPower.CyclicAction.diff_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.diff_apply

#check TopComb.ReducedPower.CyclicAction.step_of_even
/-- info: 'TopComb.ReducedPower.CyclicAction.step_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.step_of_even

#check TopComb.ReducedPower.CyclicAction.step_of_odd
/-- info: 'TopComb.ReducedPower.CyclicAction.step_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.step_of_odd

#check TopComb.ReducedPower.CyclicAction.step_add_two
/-- info: 'TopComb.ReducedPower.CyclicAction.step_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.step_add_two

#check TopComb.ReducedPower.CyclicAction.act_comm
/-- info: 'TopComb.ReducedPower.CyclicAction.act_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.act_comm

#check TopComb.ReducedPower.CyclicAction.act_norm
/-- info: 'TopComb.ReducedPower.CyclicAction.act_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.act_norm

#check TopComb.ReducedPower.CyclicAction.norm_act
/-- info: 'TopComb.ReducedPower.CyclicAction.norm_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.norm_act

#check TopComb.ReducedPower.CyclicAction.step_step
/-- info: 'TopComb.ReducedPower.CyclicAction.step_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.step_step

#check TopComb.ReducedPower.CyclicAction.norm_norm
/-- info: 'TopComb.ReducedPower.CyclicAction.norm_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.norm_norm

#check TopComb.ReducedPower.CyclicAction.IsResolving
/-- info: 'TopComb.ReducedPower.CyclicAction.IsResolving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.IsResolving

#check TopComb.ReducedPower.CyclicAction.exists_resolving
/-- info: 'TopComb.ReducedPower.CyclicAction.exists_resolving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.exists_resolving

#check TopComb.ReducedPower.CyclicAction.IsResolving.exists_sub_step_mem_cob
/-- info: 'TopComb.ReducedPower.CyclicAction.IsResolving.exists_sub_step_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.IsResolving.exists_sub_step_mem_cob

#check TopComb.ReducedPower.CyclicAction.act_sub_mem_cob
/-- info: 'TopComb.ReducedPower.CyclicAction.act_sub_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.act_sub_mem_cob

#check TopComb.ReducedPower.CyclicAction.IsResolving.norm_mem_cob
/-- info: 'TopComb.ReducedPower.CyclicAction.IsResolving.norm_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.IsResolving.norm_mem_cob

#check TopComb.ReducedPower.CyclicAction.IsResolving.diff_zero
/-- info: 'TopComb.ReducedPower.CyclicAction.IsResolving.diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.IsResolving.diff_zero

#check TopComb.ReducedPower.CyclicAction.twist
/-- info: 'TopComb.ReducedPower.CyclicAction.twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.twist

#check TopComb.ReducedPower.CyclicAction.partialNorm
/-- info: 'TopComb.ReducedPower.CyclicAction.partialNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.partialNorm

#check TopComb.ReducedPower.CyclicAction.partialNorm_apply
/-- info: 'TopComb.ReducedPower.CyclicAction.partialNorm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.partialNorm_apply

#check TopComb.ReducedPower.CyclicAction.diff_partialNorm
/-- info: 'TopComb.ReducedPower.CyclicAction.diff_partialNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.diff_partialNorm

#check TopComb.ReducedPower.CyclicAction.diff_comm
/-- info: 'TopComb.ReducedPower.CyclicAction.diff_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.diff_comm

#check TopComb.ReducedPower.CyclicAction.norm_comm
/-- info: 'TopComb.ReducedPower.CyclicAction.norm_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.norm_comm

#check TopComb.ReducedPower.CyclicAction.norm_twist
/-- info: 'TopComb.ReducedPower.CyclicAction.norm_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.norm_twist

#check TopComb.ReducedPower.CyclicAction.partialPow
/-- info: 'TopComb.ReducedPower.CyclicAction.partialPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.partialPow

#check TopComb.ReducedPower.CyclicAction.partialPow_succ
/-- info: 'TopComb.ReducedPower.CyclicAction.partialPow_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.partialPow_succ

#check TopComb.ReducedPower.CyclicAction.partialPow_zero
/-- info: 'TopComb.ReducedPower.CyclicAction.partialPow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.partialPow_zero

#check TopComb.ReducedPower.CyclicAction.d_partialPow
/-- info: 'TopComb.ReducedPower.CyclicAction.d_partialPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.d_partialPow

#check TopComb.ReducedPower.CyclicAction.norm_partialPow
/-- info: 'TopComb.ReducedPower.CyclicAction.norm_partialPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.norm_partialPow

#check TopComb.ReducedPower.CyclicAction.diff_partialPow
/-- info: 'TopComb.ReducedPower.CyclicAction.diff_partialPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.diff_partialPow

#check TopComb.ReducedPower.CyclicAction.IsResolving.twist
/-- info: 'TopComb.ReducedPower.CyclicAction.IsResolving.twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CyclicAction.IsResolving.twist

#check TopComb.ReducedPower.cycleVertex
/-- info: 'TopComb.ReducedPower.cycleVertex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cycleVertex

#check TopComb.ReducedPower.cycleVertex_zero
/-- info: 'TopComb.ReducedPower.cycleVertex_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cycleVertex_zero

#check TopComb.ReducedPower.cycleVertex_one
/-- info: 'TopComb.ReducedPower.cycleVertex_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cycleVertex_one

#check TopComb.ReducedPower.cycleVertex_odd
/-- info: 'TopComb.ReducedPower.cycleVertex_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cycleVertex_odd

#check TopComb.ReducedPower.cycleVertex_even
/-- info: 'TopComb.ReducedPower.cycleVertex_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cycleVertex_even

#check TopComb.ReducedPower.cycleVertex_add
/-- info: 'TopComb.ReducedPower.cycleVertex_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cycleVertex_add

#check TopComb.ReducedPower.cycleSimplex
/-- info: 'TopComb.ReducedPower.cycleSimplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cycleSimplex

#check TopComb.ReducedPower.sum_alternating_pairs
/-- info: 'TopComb.ReducedPower.sum_alternating_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_alternating_pairs

#check TopComb.ReducedPower.sum_eq_zero_of_update
/-- info: 'TopComb.ReducedPower.sum_eq_zero_of_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_eq_zero_of_update

#check TopComb.ReducedPower.sum_cycle_faces
/-- info: 'TopComb.ReducedPower.sum_cycle_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_cycle_faces

#check TopComb.ReducedPower.InvariantFamily
/-- info: 'TopComb.ReducedPower.InvariantFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.InvariantFamily

#check TopComb.ReducedPower.detect_eq_zero
/-- info: 'TopComb.ReducedPower.detect_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.detect_eq_zero

#check TopComb.ReducedPower.InvariantFamily.prod
/-- info: 'TopComb.ReducedPower.InvariantFamily.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.InvariantFamily.prod

#check TopComb.ReducedPower.carry
/-- info: 'TopComb.ReducedPower.carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.carry

#check TopComb.ReducedPower.carryCochain
/-- info: 'TopComb.ReducedPower.carryCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.carryCochain

#check TopComb.ReducedPower.carry_cocycle
/-- info: 'TopComb.ReducedPower.carry_cocycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.carry_cocycle

#check TopComb.ReducedPower.cochainD_carryCochain
/-- info: 'TopComb.ReducedPower.cochainD_carryCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochainD_carryCochain

#check TopComb.ReducedPower.carryPower
/-- info: 'TopComb.ReducedPower.carryPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.carryPower

#check TopComb.ReducedPower.stay
/-- info: 'TopComb.ReducedPower.stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.stay

#check TopComb.ReducedPower.IsPowerOn
/-- info: 'TopComb.ReducedPower.IsPowerOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.IsPowerOn

#check TopComb.ReducedPower.isPowerOn_carry
/-- info: 'TopComb.ReducedPower.isPowerOn_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.isPowerOn_carry

#check TopComb.ReducedPower.IsPowerOn.cup
/-- info: 'TopComb.ReducedPower.IsPowerOn.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.IsPowerOn.cup

#check TopComb.ReducedPower.IsPowerOn.cupPower
/-- info: 'TopComb.ReducedPower.IsPowerOn.cupPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.IsPowerOn.cupPower

#check TopComb.ReducedPower.isPowerOn_carryPower
/-- info: 'TopComb.ReducedPower.isPowerOn_carryPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.isPowerOn_carryPower

#check TopComb.ReducedPower.sum_isPowerOn
/-- info: 'TopComb.ReducedPower.sum_isPowerOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_isPowerOn

#check TopComb.ReducedPower.diag_topOperation_notMem_cob
/-- info: 'TopComb.ReducedPower.diag_topOperation_notMem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_topOperation_notMem_cob

#check TopComb.ReducedPower.finite_cell
/-- info: 'TopComb.ReducedPower.finite_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.finite_cell

#check TopComb.ReducedPower.norm_eq_zero_of_step
/-- info: 'TopComb.ReducedPower.norm_eq_zero_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.norm_eq_zero_of_step

#check TopComb.ReducedPower.exists_linear_diag
/-- info: 'TopComb.ReducedPower.exists_linear_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_linear_diag

#check TopComb.ReducedPower.linearPower
/-- info: 'TopComb.ReducedPower.linearPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.linearPower

#check TopComb.ReducedPower.act_linearPower
/-- info: 'TopComb.ReducedPower.act_linearPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.act_linearPower

#check TopComb.ReducedPower.step_linearPower
/-- info: 'TopComb.ReducedPower.step_linearPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.step_linearPower

#check TopComb.ReducedPower.diag_linearPower
/-- info: 'TopComb.ReducedPower.diag_linearPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_linearPower

#check TopComb.ReducedPower.toFunctions
/-- info: 'TopComb.ReducedPower.toFunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.toFunctions

#check TopComb.ReducedPower.exists_clear
/-- info: 'TopComb.ReducedPower.exists_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_clear

#check TopComb.ReducedPower.concentrated_linear
/-- info: 'TopComb.ReducedPower.concentrated_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.concentrated_linear

#check TopComb.ReducedPower.exists_lowest
/-- info: 'TopComb.ReducedPower.exists_lowest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_lowest

#check TopComb.ReducedPower.exists_reduced
/-- info: 'TopComb.ReducedPower.exists_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_reduced

#check TopComb.ReducedPower.power_mem_cob_of_lt
/-- info: 'TopComb.ReducedPower.power_mem_cob_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_mem_cob_of_lt

#check TopComb.ReducedPower.tautological
/-- info: 'TopComb.ReducedPower.tautological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.tautological

#check TopComb.ReducedPower.d_tautological
/-- info: 'TopComb.ReducedPower.d_tautological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.d_tautological

#check TopComb.ReducedPower.tautological_notMem_cob
/-- info: 'TopComb.ReducedPower.tautological_notMem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.tautological_notMem_cob

#check TopComb.ReducedPower.exists_power_self
/-- info: 'TopComb.ReducedPower.exists_power_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_power_self

#check TopComb.ReducedPower.multi
/-- info: 'TopComb.ReducedPower.multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.multi

#check TopComb.ReducedPower.multi_map_apply
/-- info: 'TopComb.ReducedPower.multi_map_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.multi_map_apply

#check TopComb.ReducedPower.multi_d_apply
/-- info: 'TopComb.ReducedPower.multi_d_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.multi_d_apply

#check TopComb.ReducedPower.curry
/-- info: 'TopComb.ReducedPower.curry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.curry

#check TopComb.ReducedPower.uncurry
/-- info: 'TopComb.ReducedPower.uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.uncurry

#check TopComb.ReducedPower.ofEmpty
/-- info: 'TopComb.ReducedPower.ofEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.ofEmpty

#check TopComb.ReducedPower.toEmpty
/-- info: 'TopComb.ReducedPower.toEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.toEmpty

#check TopComb.ReducedPower.rename
/-- info: 'TopComb.ReducedPower.rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.rename

#check TopComb.ReducedPower.rename_apply
/-- info: 'TopComb.ReducedPower.rename_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.rename_apply

#check TopComb.ReducedPower.rename_rename_symm
/-- info: 'TopComb.ReducedPower.rename_rename_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.rename_rename_symm

#check TopComb.ReducedPower.exactAt_multi_cochains
/-- info: 'TopComb.ReducedPower.exactAt_multi_cochains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exactAt_multi_cochains

#check TopComb.ReducedPower.concentrated_multi_cocycles_fin
/-- info: 'TopComb.ReducedPower.concentrated_multi_cocycles_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.concentrated_multi_cocycles_fin

#check TopComb.ReducedPower.concentrated_multi_cocycles
/-- info: 'TopComb.ReducedPower.concentrated_multi_cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.concentrated_multi_cocycles

#check TopComb.ReducedPower.functions
/-- info: 'TopComb.ReducedPower.functions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.functions

#check TopComb.ReducedPower.functions_d_apply
/-- info: 'TopComb.ReducedPower.functions_d_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.functions_d_apply

#check TopComb.ReducedPower.SimplicialModule.Hom
/-- info: 'TopComb.ReducedPower.SimplicialModule.Hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.SimplicialModule.Hom

#check TopComb.ReducedPower.SimplicialModule.prod
/-- info: 'TopComb.ReducedPower.SimplicialModule.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.SimplicialModule.prod

#check TopComb.ReducedPower.evaluate
/-- info: 'TopComb.ReducedPower.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.evaluate

#check TopComb.ReducedPower.SimplicialModule.Hom.id
/-- info: 'TopComb.ReducedPower.SimplicialModule.Hom.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.SimplicialModule.Hom.id

#check TopComb.ReducedPower.SimplicialModule.Hom.fst
/-- info: 'TopComb.ReducedPower.SimplicialModule.Hom.fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.SimplicialModule.Hom.fst

#check TopComb.ReducedPower.SimplicialModule.Hom.snd
/-- info: 'TopComb.ReducedPower.SimplicialModule.Hom.snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.SimplicialModule.Hom.snd

#check TopComb.ReducedPower.diag
/-- info: 'TopComb.ReducedPower.diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag

#check TopComb.ReducedPower.diag_apply
/-- info: 'TopComb.ReducedPower.diag_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_apply

#check TopComb.ReducedPower.diag_rename
/-- info: 'TopComb.ReducedPower.diag_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_rename

#check TopComb.ReducedPower.pull
/-- info: 'TopComb.ReducedPower.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pull

#check TopComb.ReducedPower.pullFunctions
/-- info: 'TopComb.ReducedPower.pullFunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.pullFunctions

#check TopComb.ReducedPower.diag_pull
/-- info: 'TopComb.ReducedPower.diag_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_pull

#check TopComb.ReducedPower.sub_mem_cob_of_concentrated
/-- info: 'TopComb.ReducedPower.sub_mem_cob_of_concentrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sub_mem_cob_of_concentrated

#check TopComb.ReducedPower.Operations
/-- info: 'TopComb.ReducedPower.Operations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.Operations

#check TopComb.ReducedPower.Functions
/-- info: 'TopComb.ReducedPower.Functions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.Functions

#check TopComb.ReducedPower.concentrated_operations
/-- info: 'TopComb.ReducedPower.concentrated_operations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.concentrated_operations

#check TopComb.ReducedPower.operationRotation
/-- info: 'TopComb.ReducedPower.operationRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.operationRotation

#check TopComb.ReducedPower.IsPowerFamily
/-- info: 'TopComb.ReducedPower.IsPowerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.IsPowerFamily

#check TopComb.ReducedPower.sub_topOperation_mem_cob
/-- info: 'TopComb.ReducedPower.sub_topOperation_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sub_topOperation_mem_cob

#check TopComb.ReducedPower.exists_isPowerFamily
/-- info: 'TopComb.ReducedPower.exists_isPowerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_isPowerFamily

#check TopComb.ReducedPower.powerFamily
/-- info: 'TopComb.ReducedPower.powerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.powerFamily

#check TopComb.ReducedPower.isPowerFamily
/-- info: 'TopComb.ReducedPower.isPowerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.isPowerFamily

#check TopComb.ReducedPower.powerFamily_of_odd
/-- info: 'TopComb.ReducedPower.powerFamily_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.powerFamily_of_odd

#check TopComb.ReducedPower.power
/-- info: 'TopComb.ReducedPower.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power

#check TopComb.ReducedPower.power_apply
/-- info: 'TopComb.ReducedPower.power_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_apply

#check TopComb.ReducedPower.power_of_odd
/-- info: 'TopComb.ReducedPower.power_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_of_odd

#check TopComb.ReducedPower.d_power
/-- info: 'TopComb.ReducedPower.d_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.d_power

#check TopComb.ReducedPower.power_top
/-- info: 'TopComb.ReducedPower.power_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_top

#check TopComb.ReducedPower.power_above
/-- info: 'TopComb.ReducedPower.power_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_above

#check TopComb.ReducedPower.norm_powerFamily_mem_cob
/-- info: 'TopComb.ReducedPower.norm_powerFamily_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.norm_powerFamily_mem_cob

#check TopComb.ReducedPower.SimplicialModule.Hom.add
/-- info: 'TopComb.ReducedPower.SimplicialModule.Hom.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.SimplicialModule.Hom.add

#check TopComb.ReducedPower.exists_diag_add_eq
/-- info: 'TopComb.ReducedPower.exists_diag_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_diag_add_eq

#check TopComb.ReducedPower.power_add_mem_cob
/-- info: 'TopComb.ReducedPower.power_add_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_add_mem_cob

#check TopComb.ReducedPower.coboundaryHom
/-- info: 'TopComb.ReducedPower.coboundaryHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.coboundaryHom

#check TopComb.ReducedPower.power_coboundary_mem_cob
/-- info: 'TopComb.ReducedPower.power_coboundary_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_coboundary_mem_cob

#check TopComb.ReducedPower.scaleVariables
/-- info: 'TopComb.ReducedPower.scaleVariables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.scaleVariables

#check TopComb.ReducedPower.scaleVariables_act
/-- info: 'TopComb.ReducedPower.scaleVariables_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.scaleVariables_act

#check TopComb.ReducedPower.scaleVariables_step
/-- info: 'TopComb.ReducedPower.scaleVariables_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.scaleVariables_step

#check TopComb.ReducedPower.diag_step_twist
/-- info: 'TopComb.ReducedPower.diag_step_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_step_twist

#check TopComb.ReducedPower.diag_partialPow
/-- info: 'TopComb.ReducedPower.diag_partialPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_partialPow

#check TopComb.ReducedPower.power_sub_smul_mem_cob
/-- info: 'TopComb.ReducedPower.power_sub_smul_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_sub_smul_mem_cob

#check TopComb.ReducedPower.power_mem_cob_of_not_dvd
/-- info: 'TopComb.ReducedPower.power_mem_cob_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.power_mem_cob_of_not_dvd

#check TopComb.ReducedPower.seg
/-- info: 'TopComb.ReducedPower.seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.seg

#check TopComb.ReducedPower.seg_val
/-- info: 'TopComb.ReducedPower.seg_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.seg_val

#check TopComb.ReducedPower.seg_self
/-- info: 'TopComb.ReducedPower.seg_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.seg_self

#check TopComb.ReducedPower.seg_comp_seg
/-- info: 'TopComb.ReducedPower.seg_comp_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.seg_comp_seg

#check TopComb.ReducedPower.face_comp_seg_of_le
/-- info: 'TopComb.ReducedPower.face_comp_seg_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.face_comp_seg_of_le

#check TopComb.ReducedPower.face_comp_seg_of_gt
/-- info: 'TopComb.ReducedPower.face_comp_seg_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.face_comp_seg_of_gt

#check TopComb.ReducedPower.seg_comp_face
/-- info: 'TopComb.ReducedPower.seg_comp_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.seg_comp_face

#check TopComb.ReducedPower.leibniz_sum
/-- info: 'TopComb.ReducedPower.leibniz_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.leibniz_sum

#check TopComb.ReducedPower.cup
/-- info: 'TopComb.ReducedPower.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cup

#check TopComb.ReducedPower.cup_apply
/-- info: 'TopComb.ReducedPower.cup_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cup_apply

#check TopComb.ReducedPower.cup_map
/-- info: 'TopComb.ReducedPower.cup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cup_map

#check TopComb.ReducedPower.cochainD_cup
/-- info: 'TopComb.ReducedPower.cochainD_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochainD_cup

#check TopComb.ReducedPower.cupCocycles
/-- info: 'TopComb.ReducedPower.cupCocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupCocycles

#check TopComb.ReducedPower.cupCocycles_val
/-- info: 'TopComb.ReducedPower.cupCocycles_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupCocycles_val

#check TopComb.ReducedPower.cupCocycles_map
/-- info: 'TopComb.ReducedPower.cupCocycles_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupCocycles_map

#check TopComb.ReducedPower.cupPower
/-- info: 'TopComb.ReducedPower.cupPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupPower

#check TopComb.ReducedPower.cupPower_succ
/-- info: 'TopComb.ReducedPower.cupPower_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupPower_succ

#check TopComb.ReducedPower.cupPower_zero
/-- info: 'TopComb.ReducedPower.cupPower_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cupPower_zero

#check TopComb.ReducedPower.cochainD_cupPower
/-- info: 'TopComb.ReducedPower.cochainD_cupPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochainD_cupPower

#check TopComb.ReducedPower.topOperation
/-- info: 'TopComb.ReducedPower.topOperation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.topOperation

#check TopComb.ReducedPower.prod_zmod
/-- info: 'TopComb.ReducedPower.prod_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.prod_zmod

#check TopComb.ReducedPower.topOperation_apply
/-- info: 'TopComb.ReducedPower.topOperation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.topOperation_apply

#check TopComb.ReducedPower.d_topOperation
/-- info: 'TopComb.ReducedPower.d_topOperation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.d_topOperation

#check TopComb.ReducedPower.cross
/-- info: 'TopComb.ReducedPower.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cross

#check TopComb.ReducedPower.cross_apply
/-- info: 'TopComb.ReducedPower.cross_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cross_apply

#check TopComb.ReducedPower.d_cross
/-- info: 'TopComb.ReducedPower.d_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.d_cross

#check TopComb.ReducedPower.act_eq_self_of_ne_zero
/-- info: 'TopComb.ReducedPower.act_eq_self_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.act_eq_self_of_ne_zero

#check TopComb.ReducedPower.exists_orbit_coordinate
/-- info: 'TopComb.ReducedPower.exists_orbit_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_orbit_coordinate

#check TopComb.ReducedPower.exists_sum_orbits
/-- info: 'TopComb.ReducedPower.exists_sum_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_sum_orbits

#check TopComb.ReducedPower.exists_eq_sum_act
/-- info: 'TopComb.ReducedPower.exists_eq_sum_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_eq_sum_act

#check TopComb.ReducedPower.exists_eq_act_sub
/-- info: 'TopComb.ReducedPower.exists_eq_act_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_eq_act_sub

#check TopComb.ReducedPower.rotation
/-- info: 'TopComb.ReducedPower.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.rotation

#check TopComb.ReducedPower.rotation_apply
/-- info: 'TopComb.ReducedPower.rotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.rotation_apply

#check TopComb.ReducedPower.norm_rotation_apply
/-- info: 'TopComb.ReducedPower.norm_rotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.norm_rotation_apply

#check TopComb.ReducedPower.diag_rotation
/-- info: 'TopComb.ReducedPower.diag_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_rotation

#check TopComb.ReducedPower.diag_step
/-- info: 'TopComb.ReducedPower.diag_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.diag_step

#check TopComb.ReducedPower.exists_sum_eq
/-- info: 'TopComb.ReducedPower.exists_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_sum_eq

#check TopComb.ReducedPower.exists_multilinear_of_basis
/-- info: 'TopComb.ReducedPower.exists_multilinear_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_multilinear_of_basis

#check TopComb.ReducedPower.exists_eq_step
/-- info: 'TopComb.ReducedPower.exists_eq_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_eq_step

#check TopComb.ReducedPower.hom
/-- info: 'TopComb.ReducedPower.hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.hom

#check TopComb.ReducedPower.hom_map_apply
/-- info: 'TopComb.ReducedPower.hom_map_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.hom_map_apply

#check TopComb.ReducedPower.hom_d_apply
/-- info: 'TopComb.ReducedPower.hom_d_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.hom_d_apply

#check TopComb.ReducedPower.cochains
/-- info: 'TopComb.ReducedPower.cochains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochains

#check TopComb.ReducedPower.cochains_map_apply
/-- info: 'TopComb.ReducedPower.cochains_map_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochains_map_apply

#check TopComb.ReducedPower.cochainD
/-- info: 'TopComb.ReducedPower.cochainD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochainD

#check TopComb.ReducedPower.cochainD_apply
/-- info: 'TopComb.ReducedPower.cochainD_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochainD_apply

#check TopComb.ReducedPower.cochainD_map
/-- info: 'TopComb.ReducedPower.cochainD_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochainD_map

#check TopComb.ReducedPower.cochainD_cochainD
/-- info: 'TopComb.ReducedPower.cochainD_cochainD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cochainD_cochainD

#check TopComb.ReducedPower.cocycles
/-- info: 'TopComb.ReducedPower.cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cocycles

#check TopComb.ReducedPower.cocycles_map_val
/-- info: 'TopComb.ReducedPower.cocycles_map_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cocycles_map_val

#check TopComb.ReducedPower.cocycles_sum
/-- info: 'TopComb.ReducedPower.cocycles_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cocycles_sum

#check TopComb.ReducedPower.coboundary
/-- info: 'TopComb.ReducedPower.coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.coboundary

#check TopComb.ReducedPower.coboundary_val
/-- info: 'TopComb.ReducedPower.coboundary_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.coboundary_val

#check TopComb.ReducedPower.coboundary_map
/-- info: 'TopComb.ReducedPower.coboundary_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.coboundary_map

#check TopComb.ReducedPower.cone
/-- info: 'TopComb.ReducedPower.cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cone

#check TopComb.ReducedPower.cone_zero
/-- info: 'TopComb.ReducedPower.cone_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cone_zero

#check TopComb.ReducedPower.cone_succ
/-- info: 'TopComb.ReducedPower.cone_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cone_succ

#check TopComb.ReducedPower.coboundary_surjective
/-- info: 'TopComb.ReducedPower.coboundary_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.coboundary_surjective

#check TopComb.ReducedPower.prism
/-- info: 'TopComb.ReducedPower.prism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.prism

#check TopComb.ReducedPower.cutoff
/-- info: 'TopComb.ReducedPower.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cutoff

#check TopComb.ReducedPower.cutoff_zero
/-- info: 'TopComb.ReducedPower.cutoff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cutoff_zero

#check TopComb.ReducedPower.cutoff_top
/-- info: 'TopComb.ReducedPower.cutoff_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cutoff_top

#check TopComb.ReducedPower.prism_apply
/-- info: 'TopComb.ReducedPower.prism_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.prism_apply

#check TopComb.ReducedPower.map_prism_self
/-- info: 'TopComb.ReducedPower.map_prism_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.map_prism_self

#check TopComb.ReducedPower.map_prism_succ
/-- info: 'TopComb.ReducedPower.map_prism_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.map_prism_succ

#check TopComb.ReducedPower.map_prism_of_lt
/-- info: 'TopComb.ReducedPower.map_prism_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.map_prism_of_lt

#check TopComb.ReducedPower.map_prism_of_gt
/-- info: 'TopComb.ReducedPower.map_prism_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.map_prism_of_gt

#check TopComb.ReducedPower.exactAt_hom_cochains
/-- info: 'TopComb.ReducedPower.exactAt_hom_cochains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exactAt_hom_cochains

#check TopComb.ReducedPower.mem_cob_of_restrict
/-- info: 'TopComb.ReducedPower.mem_cob_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.mem_cob_of_restrict

#check TopComb.ReducedPower.exists_extension
/-- info: 'TopComb.ReducedPower.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exists_extension

#check TopComb.ReducedPower.ExactAt.hom_cocycles_succ
/-- info: 'TopComb.ReducedPower.ExactAt.hom_cocycles_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.ExactAt.hom_cocycles_succ

#check TopComb.ReducedPower.exactAt_hom_cocycles_zero
/-- info: 'TopComb.ReducedPower.exactAt_hom_cocycles_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.exactAt_hom_cocycles_zero

#check TopComb.ReducedPower.Concentrated.hom_cocycles_succ
/-- info: 'TopComb.ReducedPower.Concentrated.hom_cocycles_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.Concentrated.hom_cocycles_succ

#check TopComb.ReducedPower.vertex
/-- info: 'TopComb.ReducedPower.vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.vertex

#check TopComb.ReducedPower.cocycles_zero_const
/-- info: 'TopComb.ReducedPower.cocycles_zero_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cocycles_zero_const

#check TopComb.ReducedPower.constCocycle
/-- info: 'TopComb.ReducedPower.constCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.constCocycle

#check TopComb.ReducedPower.Concentrated.hom_cocycles_zero
/-- info: 'TopComb.ReducedPower.Concentrated.hom_cocycles_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.Concentrated.hom_cocycles_zero

#check TopComb.ReducedPower.concentrated_hom_cocycles
/-- info: 'TopComb.ReducedPower.concentrated_hom_cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.concentrated_hom_cocycles

#check TopComb.ReducedPower.Cell
/-- info: 'TopComb.ReducedPower.Cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.Cell

#check TopComb.ReducedPower.face
/-- info: 'TopComb.ReducedPower.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.face

#check TopComb.ReducedPower.degen
/-- info: 'TopComb.ReducedPower.degen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.degen

#check TopComb.ReducedPower.face_val
/-- info: 'TopComb.ReducedPower.face_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.face_val

#check TopComb.ReducedPower.degen_val
/-- info: 'TopComb.ReducedPower.degen_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.degen_val

#check TopComb.ReducedPower.cell_ext
/-- info: 'TopComb.ReducedPower.cell_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cell_ext

#check TopComb.ReducedPower.cell_comp_val
/-- info: 'TopComb.ReducedPower.cell_comp_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.cell_comp_val

#check TopComb.ReducedPower.face_comp_face
/-- info: 'TopComb.ReducedPower.face_comp_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.face_comp_face

#check TopComb.ReducedPower.degen_comp_face_self
/-- info: 'TopComb.ReducedPower.degen_comp_face_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.degen_comp_face_self

#check TopComb.ReducedPower.degen_comp_face_succ
/-- info: 'TopComb.ReducedPower.degen_comp_face_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.degen_comp_face_succ

#check TopComb.ReducedPower.degen_comp_face_of_lt
/-- info: 'TopComb.ReducedPower.degen_comp_face_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.degen_comp_face_of_lt

#check TopComb.ReducedPower.degen_comp_face_of_gt
/-- info: 'TopComb.ReducedPower.degen_comp_face_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.degen_comp_face_of_gt

#check TopComb.ReducedPower.sum_sum_eq_zero
/-- info: 'TopComb.ReducedPower.sum_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.sum_sum_eq_zero

#check TopComb.ReducedPower.prism_sum
/-- info: 'TopComb.ReducedPower.prism_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.prism_sum

#check TopComb.ReducedPower.CosimplicialModule
/-- info: 'TopComb.ReducedPower.CosimplicialModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule

#check TopComb.ReducedPower.SimplicialModule
/-- info: 'TopComb.ReducedPower.SimplicialModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.SimplicialModule

#check TopComb.ReducedPower.CosimplicialModule.d
/-- info: 'TopComb.ReducedPower.CosimplicialModule.d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.d

#check TopComb.ReducedPower.CosimplicialModule.d_apply
/-- info: 'TopComb.ReducedPower.CosimplicialModule.d_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.d_apply

#check TopComb.ReducedPower.CosimplicialModule.d_d
/-- info: 'TopComb.ReducedPower.CosimplicialModule.d_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.d_d

#check TopComb.ReducedPower.CosimplicialModule.cob
/-- info: 'TopComb.ReducedPower.CosimplicialModule.cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.cob

#check TopComb.ReducedPower.CosimplicialModule.mem_cob_zero
/-- info: 'TopComb.ReducedPower.CosimplicialModule.mem_cob_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.mem_cob_zero

#check TopComb.ReducedPower.CosimplicialModule.mem_cob_succ
/-- info: 'TopComb.ReducedPower.CosimplicialModule.mem_cob_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.mem_cob_succ

#check TopComb.ReducedPower.CosimplicialModule.d_mem_cob
/-- info: 'TopComb.ReducedPower.CosimplicialModule.d_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.d_mem_cob

#check TopComb.ReducedPower.CosimplicialModule.d_eq_zero_of_mem_cob
/-- info: 'TopComb.ReducedPower.CosimplicialModule.d_eq_zero_of_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.d_eq_zero_of_mem_cob

#check TopComb.ReducedPower.CosimplicialModule.ExactAt
/-- info: 'TopComb.ReducedPower.CosimplicialModule.ExactAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.ExactAt

#check TopComb.ReducedPower.CosimplicialModule.Concentrated
/-- info: 'TopComb.ReducedPower.CosimplicialModule.Concentrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.Concentrated

#check TopComb.ReducedPower.CosimplicialModule.Hom
/-- info: 'TopComb.ReducedPower.CosimplicialModule.Hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.Hom

#check TopComb.ReducedPower.CosimplicialModule.Hom.app_d
/-- info: 'TopComb.ReducedPower.CosimplicialModule.Hom.app_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.Hom.app_d

#check TopComb.ReducedPower.CosimplicialModule.Hom.app_mem_cob
/-- info: 'TopComb.ReducedPower.CosimplicialModule.Hom.app_mem_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.Hom.app_mem_cob

#check TopComb.ReducedPower.CosimplicialModule.Hom.comp
/-- info: 'TopComb.ReducedPower.CosimplicialModule.Hom.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.Hom.comp

#check TopComb.ReducedPower.CosimplicialModule.ExactAt.of_iso
/-- info: 'TopComb.ReducedPower.CosimplicialModule.ExactAt.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.ExactAt.of_iso

#check TopComb.ReducedPower.CosimplicialModule.Concentrated.of_iso
/-- info: 'TopComb.ReducedPower.CosimplicialModule.Concentrated.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.Concentrated.of_iso

#check TopComb.ReducedPower.CosimplicialModule.unit
/-- info: 'TopComb.ReducedPower.CosimplicialModule.unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.unit

#check TopComb.ReducedPower.CosimplicialModule.unit_d
/-- info: 'TopComb.ReducedPower.CosimplicialModule.unit_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.unit_d

#check TopComb.ReducedPower.CosimplicialModule.concentrated_unit
/-- info: 'TopComb.ReducedPower.CosimplicialModule.concentrated_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedPower.CosimplicialModule.concentrated_unit

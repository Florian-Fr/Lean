import TopComb.KTheory.Clutching.TwistedPull
import TopComb.KTheory.Clutching.TwistedTrivial

/-! # Axiom audit of the library: clutching data over the sphere bundle of a line bundle

Prints the pullback of clutching data over the sphere bundle `S(V)` of a line bundle along a map
of base spaces and its compatibility with polynomial and tame clutching functions and with the
classes in `K(D(V), S(V))`, and the homotopy to clutching data constant on the fibres for
clutching data with class zero, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/TwistedClutching.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Pullback of injective clutching data along f : Y → X (KTheory/Clutching/TwistedPull.lean).
#check TopComb.KTheory.SMap.pull

-- Pullbacks of tame matrix functions are tame (KTheory/Clutching/TwistedPull.lean).
#check TopComb.KTheory.Proj.MatTame.comp

/--
info: 'TopComb.KTheory.Proj.MatTame.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.MatTame.comp

-- Pullbacks of polynomial matrix functions are polynomial (KTheory/Clutching/TwistedPull.lean).
#check TopComb.KTheory.Proj.MatPoly.comp

/--
info: 'TopComb.KTheory.Proj.MatPoly.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.MatPoly.comp

-- The class of a pulled-back clutching datum is the pulled-back class
-- (KTheory/Clutching/TwistedPull.lean).
#check TopComb.KTheory.SIso.cls_pull

/--
info: 'TopComb.KTheory.SIso.cls_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SIso.cls_pull

-- The same for injective clutching data (KTheory/Clutching/TwistedPull.lean).
#check TopComb.KTheory.SMap.cls_pull

/--
info: 'TopComb.KTheory.SMap.cls_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.cls_pull

-- Clutching data with class zero is stably homotopic to clutching data constant on the fibres
-- (KTheory/Clutching/TwistedTrivial.lean).
#check TopComb.KTheory.SIso.exists_homotopy_const_of_cls_eq_zero

/--
info: 'TopComb.KTheory.SIso.exists_homotopy_const_of_cls_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SIso.exists_homotopy_const_of_cls_eq_zero

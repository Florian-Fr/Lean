module

import TopComb.AdditiveInvariant.Over.CellTypes
import TopComb.AdditiveInvariant.Over.Induction
import TopComb.AdditiveInvariant.Over.Restriction
import TopComb.AdditiveInvariant.Over.TrivialFactor

/-!
# Axiom audit for the groups `U(G; X)`

`AdditiveInvariant/Over/`: additive invariants of finite `G`-complexes over a `G`-space `X`
(T. tom Dieck, *Transformation Groups*, IV (1.15)–(1.24)): the component category by points, the
Euler characteristics `χ(Z(f, α)/Aut(α))`, the group `U(G; X)`, its basis and universality, the
cells by type, `U(G; pt) ≅ U(G)`, induction, restriction and products. Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.fixedSet
/--
info: 'TopComb.fixedSet' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSet

#check @TopComb.OrbitComponent.component
/--
info: 'TopComb.OrbitComponent.component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.component

#check @TopComb.OrbitComponent.stabilizer
/--
info: 'TopComb.OrbitComponent.stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.stabilizer

#check @TopComb.OrbitComponent.nonempty_iso_iff
/--
info: 'TopComb.OrbitComponent.nonempty_iso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.nonempty_iso_iff

#check @TopComb.OrbitComponent.exists_iso_homogeneousMap
/--
info: 'TopComb.OrbitComponent.exists_iso_homogeneousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.exists_iso_homogeneousMap

#check @TopComb.ComponentClass
/--
info: 'TopComb.ComponentClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass

#check @TopComb.ComponentClass.ofPoint
/--
info: 'TopComb.ComponentClass.ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.ofPoint

#check @TopComb.ComponentClass.ofPoint_eq_ofPoint_iff
/--
info: 'TopComb.ComponentClass.ofPoint_eq_ofPoint_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.ofPoint_eq_ofPoint_iff

#check @TopComb.ComponentClass.exists_eq_ofPoint
/--
info: 'TopComb.ComponentClass.exists_eq_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.exists_eq_ofPoint

#check @TopComb.OrbitComponent.fiber
/--
info: 'TopComb.OrbitComponent.fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.fiber

#check @TopComb.FiberOrbit
/--
info: 'TopComb.FiberOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberOrbit

#check @TopComb.FiberOrbit.nonempty_homotopyEquiv
/--
info: 'TopComb.FiberOrbit.nonempty_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberOrbit.nonempty_homotopyEquiv

#check @TopComb.FiberOrbit.eulerChar_isPushout
/--
info: 'TopComb.FiberOrbit.eulerChar_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiberOrbit.eulerChar_isPushout

#check @TopComb.FiniteAdditiveInvariantOver
/--
info: 'TopComb.FiniteAdditiveInvariantOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariantOver

#check @TopComb.FiniteAdditiveInvariantOver.alongProd
/--
info: 'TopComb.FiniteAdditiveInvariantOver.alongProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariantOver.alongProd

#check @TopComb.orbitHom
/--
info: 'TopComb.orbitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitHom

#check @TopComb.exists_orbit_equiv
/--
info: 'TopComb.exists_orbit_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbit_equiv

#check @TopComb.FiniteAdditiveInvariantOver.orbitValue
/--
info: 'TopComb.FiniteAdditiveInvariantOver.orbitValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariantOver.orbitValue

#check @TopComb.FiniteGComplex.pointClass
/--
info: 'TopComb.FiniteGComplex.pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.pointClass

#check @TopComb.FiniteGComplex.cellClass
/--
info: 'TopComb.FiniteGComplex.cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.cellClass

#check @TopComb.FiniteAdditiveInvariantOver.eq_cellSumOver
/--
info: 'TopComb.FiniteAdditiveInvariantOver.eq_cellSumOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariantOver.eq_cellSumOver

#check @TopComb.FiniteCellData
/--
info: 'TopComb.FiniteCellData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteCellData

#check @TopComb.FiniteCellData.toComplex
/--
info: 'TopComb.FiniteCellData.toComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteCellData.toComplex

#check @TopComb.FiniteCellData.apply_toComplex
/--
info: 'TopComb.FiniteCellData.apply_toComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteCellData.apply_toComplex

#check @TopComb.FiniteAdditiveInvariantOver.apply_sum
/--
info: 'TopComb.FiniteAdditiveInvariantOver.apply_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariantOver.apply_sum

#check @TopComb.FiniteAdditiveInvariantOver.apply_neg
/--
info: 'TopComb.FiniteAdditiveInvariantOver.apply_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariantOver.apply_neg

#check @TopComb.fiberEuler
/--
info: 'TopComb.fiberEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberEuler

#check @TopComb.fiberEulerInvariant
/--
info: 'TopComb.fiberEulerInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberEulerInvariant

#check @TopComb.fiberEuler_self
/--
info: 'TopComb.fiberEuler_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberEuler_self

#check @TopComb.UniversalAdditiveGroupOver
/--
info: 'TopComb.UniversalAdditiveGroupOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver

#check @TopComb.UniversalAdditiveGroupOver.eulerHom
/--
info: 'TopComb.UniversalAdditiveGroupOver.eulerHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.eulerHom

#check @TopComb.UniversalAdditiveGroupOver.eulerPi_injective
/--
info: 'TopComb.UniversalAdditiveGroupOver.eulerPi_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.eulerPi_injective

#check @TopComb.UniversalAdditiveGroupOver.of
/--
info: 'TopComb.UniversalAdditiveGroupOver.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.of

#check @TopComb.UniversalAdditiveGroupOver.basis
/--
info: 'TopComb.UniversalAdditiveGroupOver.basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.basis

#check @TopComb.UniversalAdditiveGroupOver.existsUnique_lift
/--
info: 'TopComb.UniversalAdditiveGroupOver.existsUnique_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.existsUnique_lift

#check @TopComb.UniversalAdditiveGroupOver.mk_eq_cellSumOver
/--
info: 'TopComb.UniversalAdditiveGroupOver.mk_eq_cellSumOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.mk_eq_cellSumOver

#check @TopComb.FiniteGComplex.cellEulerOver_eq_eulerChar_sub
/--
info: 'TopComb.FiniteGComplex.cellEulerOver_eq_eulerChar_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.cellEulerOver_eq_eulerChar_sub

#check @TopComb.UniversalAdditiveGroupOver.mk_eq_finsum
/--
info: 'TopComb.UniversalAdditiveGroupOver.mk_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.mk_eq_finsum

#check @TopComb.UniversalAdditiveGroupOver.basis_repr_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.basis_repr_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.basis_repr_mk

#check @TopComb.FiniteAdditiveInvariantOver.apply_prodTrivial
/--
info: 'TopComb.FiniteAdditiveInvariantOver.apply_prodTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariantOver.apply_prodTrivial

#check @TopComb.eulerChar_negComplex
/--
info: 'TopComb.eulerChar_negComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_negComplex

#check @TopComb.UniversalAdditiveGroupOver.map
/--
info: 'TopComb.UniversalAdditiveGroupOver.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.map

#check @TopComb.UniversalAdditiveGroupOver.pointEquiv
/--
info: 'TopComb.UniversalAdditiveGroupOver.pointEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.pointEquiv

#check @TopComb.UniversalAdditiveGroupOver.pointEquiv_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.pointEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.pointEquiv_mk

#check @TopComb.FiniteGComplex.induce
/--
info: 'TopComb.FiniteGComplex.induce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.induce

#check @TopComb.exists_lift_path_normalizer
/--
info: 'TopComb.exists_lift_path_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_path_normalizer

#check @TopComb.ComponentClass.induce_bijective
/--
info: 'TopComb.ComponentClass.induce_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.induce_bijective

#check @TopComb.UniversalAdditiveGroupOver.induce_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.induce_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.induce_mk

#check @TopComb.UniversalAdditiveGroupOver.induce_map
/--
info: 'TopComb.UniversalAdditiveGroupOver.induce_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.induce_map

#check @TopComb.UniversalAdditiveGroupOver.induceEquiv
/--
info: 'TopComb.UniversalAdditiveGroupOver.induceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.induceEquiv

#check @TopComb.UniversalAdditiveGroupOver.induceEquiv_symm_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.induceEquiv_symm_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.induceEquiv_symm_mk

#check @TopComb.FiniteGComplex.res
/--
info: 'TopComb.FiniteGComplex.res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.res

#check @TopComb.UniversalAdditiveGroupOver.restrict
/--
info: 'TopComb.UniversalAdditiveGroupOver.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restrict

#check @TopComb.UniversalAdditiveGroupOver.restrict_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.restrict_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restrict_mk

#check @TopComb.UniversalAdditiveGroupOver.restrict_map
/--
info: 'TopComb.UniversalAdditiveGroupOver.restrict_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.restrict_map

#check @TopComb.FiniteGComplex.extProd
/--
info: 'TopComb.FiniteGComplex.extProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.extProd

#check @TopComb.UniversalAdditiveGroupOver.extMul
/--
info: 'TopComb.UniversalAdditiveGroupOver.extMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.extMul

#check @TopComb.UniversalAdditiveGroupOver.extMul_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.extMul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.extMul_mk

#check @TopComb.UniversalAdditiveGroupOver.diagMul
/--
info: 'TopComb.UniversalAdditiveGroupOver.diagMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.diagMul

#check @TopComb.UniversalAdditiveGroupOver.diagMul_mk
/--
info: 'TopComb.UniversalAdditiveGroupOver.diagMul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.diagMul_mk

#check @TopComb.UniversalAdditiveGroupOver.pointEquiv_diagMul
/--
info: 'TopComb.UniversalAdditiveGroupOver.pointEquiv_diagMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroupOver.pointEquiv_diagMul

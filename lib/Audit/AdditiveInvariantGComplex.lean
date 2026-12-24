module

import TopComb.AdditiveInvariant.GComplex.Cells
import TopComb.AdditiveInvariant.GComplex.Objects
import TopComb.AdditiveInvariant.GComplex.OneCell
import TopComb.AdditiveInvariant.GComplex.Cylinder
import TopComb.AdditiveInvariant.GComplex.Cone
import TopComb.AdditiveInvariant.GComplex.Invariant
import TopComb.AdditiveInvariant.GComplex.OrbitEuler
import TopComb.AdditiveInvariant.GComplex.Free
import TopComb.AdditiveInvariant.GComplex.Mapping
import TopComb.AdditiveInvariant.GComplex.OrbitProduct
import TopComb.AdditiveInvariant.GComplex.ProductComplex
import TopComb.AdditiveInvariant.GComplex.SmashRing

/-! # Axiom audit of the universal additive invariant of finite `G`-complexes

Prints the main definitions and results of `AdditiveInvariant/GComplex/` (additive invariants of
finite `G`-complexes, the group `U(G)`, its basis, and its ring structure for finite groups, after
T. tom Dieck, *Transformation Groups*, Section IV.1) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/AdditiveInvariantGComplex.lean`.
-/

#check @TopComb.RelGCWComplex.cellSum
/--
info: 'TopComb.RelGCWComplex.cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellSum

#check @TopComb.RelGCWComplex.exists_cellsEquiv
/--
info: 'TopComb.RelGCWComplex.exists_cellsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_cellsEquiv

#check @TopComb.RelGCWComplex.IsSubcomplex.of_openCell
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.of_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.of_openCell

#check @TopComb.RelGCWComplex.cellSum_eq_add_quotient
/--
info: 'TopComb.RelGCWComplex.cellSum_eq_add_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellSum_eq_add_quotient

#check @TopComb.FiniteGComplex
/--
info: 'TopComb.FiniteGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex

#check @TopComb.PointedFiniteGComplex
/--
info: 'TopComb.PointedFiniteGComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex

#check @TopComb.FiniteGComplex.sub
/--
info: 'TopComb.FiniteGComplex.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.sub

#check @TopComb.FiniteGComplex.collapse
/--
info: 'TopComb.FiniteGComplex.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.collapse

#check @TopComb.FiniteGComplex.plus
/--
info: 'TopComb.FiniteGComplex.plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.plus

#check @TopComb.FiniteGComplex.cellSum_eq_add_collapse
/--
info: 'TopComb.FiniteGComplex.cellSum_eq_add_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.cellSum_eq_add_collapse

#check @TopComb.PointedFiniteGComplex.forget
/--
info: 'TopComb.PointedFiniteGComplex.forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.forget

#check @TopComb.PointedFiniteGComplex.sub
/--
info: 'TopComb.PointedFiniteGComplex.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.sub

#check @TopComb.PointedFiniteGComplex.quot
/--
info: 'TopComb.PointedFiniteGComplex.quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.quot

#check @TopComb.PointedFiniteGComplex.cellSum_eq_sub_add_quot
/--
info: 'TopComb.PointedFiniteGComplex.cellSum_eq_sub_add_quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.cellSum_eq_sub_add_quot

#check @TopComb.PointedFiniteGComplex.HomotopyEquivalent
/--
info: 'TopComb.PointedFiniteGComplex.HomotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.HomotopyEquivalent

#check @TopComb.PointedFiniteGComplex.homotopyEquivalent_equivalence
/--
info: 'TopComb.PointedFiniteGComplex.homotopyEquivalent_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.homotopyEquivalent_equivalence

#check @TopComb.FiniteGComplex.orbit
/--
info: 'TopComb.FiniteGComplex.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.orbit

#check @TopComb.PointedFiniteGComplex.HasSingleCell
/--
info: 'TopComb.PointedFiniteGComplex.HasSingleCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.HasSingleCell

#check @TopComb.PointedFiniteGComplex.HasSingleCell.homotopyEquivalent
/--
info: 'TopComb.PointedFiniteGComplex.HasSingleCell.homotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.HasSingleCell.homotopyEquivalent

#check @TopComb.PointedFiniteGComplex.hasSingleCell_plus_orbit
/--
info: 'TopComb.PointedFiniteGComplex.hasSingleCell_plus_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.hasSingleCell_plus_orbit

#check @TopComb.FiniteGComplex.cyl
/--
info: 'TopComb.FiniteGComplex.cyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.cyl

#check @TopComb.PointedFiniteGComplex.exists_removeCell
/--
info: 'TopComb.PointedFiniteGComplex.exists_removeCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.exists_removeCell

#check @TopComb.PointedFiniteGComplex.cone
/--
info: 'TopComb.PointedFiniteGComplex.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.cone

#check @TopComb.PointedFiniteGComplex.cone_homotopyEquivalent_point
/--
info: 'TopComb.PointedFiniteGComplex.cone_homotopyEquivalent_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.cone_homotopyEquivalent_point

#check @TopComb.PointedFiniteGComplex.HasSingleCell.exists_cone
/--
info: 'TopComb.PointedFiniteGComplex.HasSingleCell.exists_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.HasSingleCell.exists_cone

#check @TopComb.PointedAdditiveInvariant
/--
info: 'TopComb.PointedAdditiveInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedAdditiveInvariant

#check @TopComb.PointedAdditiveInvariant.eq_cellSum
/--
info: 'TopComb.PointedAdditiveInvariant.eq_cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedAdditiveInvariant.eq_cellSum

#check @TopComb.PointedAdditiveInvariant.ext_orbit
/--
info: 'TopComb.PointedAdditiveInvariant.ext_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedAdditiveInvariant.ext_orbit

#check @TopComb.additivityRelations
/--
info: 'TopComb.additivityRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additivityRelations

#check @TopComb.UniversalAdditiveGroup
/--
info: 'TopComb.UniversalAdditiveGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup

#check @TopComb.UniversalAdditiveGroup.of
/--
info: 'TopComb.UniversalAdditiveGroup.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.of

#check @TopComb.UniversalAdditiveGroup.lift
/--
info: 'TopComb.UniversalAdditiveGroup.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.lift

#check @TopComb.UniversalAdditiveGroup.existsUnique_lift
/--
info: 'TopComb.UniversalAdditiveGroup.existsUnique_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.existsUnique_lift

#check @TopComb.UniversalAdditiveGroup.closure_orbit
/--
info: 'TopComb.UniversalAdditiveGroup.closure_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.closure_orbit

#check @TopComb.ClosedOrbitType
/--
info: 'TopComb.ClosedOrbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedOrbitType

#check @TopComb.FiniteFixedOrbits
/--
info: 'TopComb.FiniteFixedOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteFixedOrbits

#check @TopComb.FiniteFixedOrbits.of_lieGroup
/--
info: 'TopComb.FiniteFixedOrbits.of_lieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteFixedOrbits.of_lieGroup

#check @TopComb.FixedOrbitSpace
/--
info: 'TopComb.FixedOrbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrbitSpace

#check @TopComb.fixedOrbitNumber
/--
info: 'TopComb.fixedOrbitNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitNumber

#check @TopComb.FiniteGComplex.exists_fixedOrbitCW
/--
info: 'TopComb.FiniteGComplex.exists_fixedOrbitCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.exists_fixedOrbitCW

#check @TopComb.FiniteGComplex.finiteCWType_fixedOrbitSpace
/--
info: 'TopComb.FiniteGComplex.finiteCWType_fixedOrbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.finiteCWType_fixedOrbitSpace

#check @TopComb.FiniteGComplex.eulerChar_fixedOrbitSpace
/--
info: 'TopComb.FiniteGComplex.eulerChar_fixedOrbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.eulerChar_fixedOrbitSpace

#check @TopComb.nonempty_fixedOrbitSpace_homotopyEquiv
/--
info: 'TopComb.nonempty_fixedOrbitSpace_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedOrbitSpace_homotopyEquiv

#check @TopComb.orbitEulerInvariant
/--
info: 'TopComb.orbitEulerInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitEulerInvariant

#check @TopComb.orbitEulerHom
/--
info: 'TopComb.orbitEulerHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitEulerHom

#check @TopComb.orbitEulerHom_of
/--
info: 'TopComb.orbitEulerHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitEulerHom_of

#check @TopComb.UniversalAdditiveGroup.linearIndependent_orbitClass
/--
info: 'TopComb.UniversalAdditiveGroup.linearIndependent_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.linearIndependent_orbitClass

#check @TopComb.UniversalAdditiveGroup.span_orbitClass
/--
info: 'TopComb.UniversalAdditiveGroup.span_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.span_orbitClass

#check @TopComb.UniversalAdditiveGroup.basis
/--
info: 'TopComb.UniversalAdditiveGroup.basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.basis

#check @TopComb.UniversalAdditiveGroup.basis_mk
/--
info: 'TopComb.UniversalAdditiveGroup.basis_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.basis_mk

#check @TopComb.UniversalAdditiveGroup.orbitEulerPi_injective
/--
info: 'TopComb.UniversalAdditiveGroup.orbitEulerPi_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.orbitEulerPi_injective

#check @TopComb.FiniteAdditiveInvariant
/--
info: 'TopComb.FiniteAdditiveInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant

#check @TopComb.FiniteAdditiveInvariant.apply_collapse
/--
info: 'TopComb.FiniteAdditiveInvariant.apply_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.apply_collapse

#check @TopComb.FiniteAdditiveInvariant.pointed
/--
info: 'TopComb.FiniteAdditiveInvariant.pointed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.pointed

#check @TopComb.FiniteAdditiveInvariant.eq_cellSum
/--
info: 'TopComb.FiniteAdditiveInvariant.eq_cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.eq_cellSum

#check @TopComb.FiniteAdditiveInvariant.eq_finsum_cellNumber
/--
info: 'TopComb.FiniteAdditiveInvariant.eq_finsum_cellNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.eq_finsum_cellNumber

#check @TopComb.exists_orbitProd
/--
info: 'TopComb.exists_orbitProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbitProd

#check @TopComb.exists_disk_cwComplex
/--
info: 'TopComb.exists_disk_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disk_cwComplex

#check @TopComb.exists_orbitProd_disk
/--
info: 'TopComb.exists_orbitProd_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbitProd_disk

#check @TopComb.exists_orbitProd_sphere
/--
info: 'TopComb.exists_orbitProd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbitProd_sphere

#check @TopComb.FiniteAdditiveInvariant.apply_orbitProd
/--
info: 'TopComb.FiniteAdditiveInvariant.apply_orbitProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.apply_orbitProd

#check @TopComb.FiniteAdditiveInvariant.apply_orbitProd_sphere
/--
info: 'TopComb.FiniteAdditiveInvariant.apply_orbitProd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.apply_orbitProd_sphere

#check @TopComb.FiniteAdditiveInvariant.apply_orbitProd_disk
/--
info: 'TopComb.FiniteAdditiveInvariant.apply_orbitProd_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.apply_orbitProd_disk

#check @TopComb.FiniteAdditiveInvariant.apply_attach
/--
info: 'TopComb.FiniteAdditiveInvariant.apply_attach' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.apply_attach

#check @TopComb.FiniteAdditiveInvariant.apply_attach_eq
/--
info: 'TopComb.FiniteAdditiveInvariant.apply_attach_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteAdditiveInvariant.apply_attach_eq

#check @TopComb.IsCellularAction.prod
/--
info: 'TopComb.IsCellularAction.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.prod

#check @TopComb.invariantCellSum_prod
/--
info: 'TopComb.invariantCellSum_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantCellSum_prod

#check @TopComb.RelGCWComplex.isCellularAction
/--
info: 'TopComb.RelGCWComplex.isCellularAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isCellularAction

#check @TopComb.IsCellularAction.mark_cellSum
/--
info: 'TopComb.IsCellularAction.mark_cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.mark_cellSum

#check @TopComb.FiniteGComplex.prod
/--
info: 'TopComb.FiniteGComplex.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.prod

#check @TopComb.FiniteGComplex.isSubcomplex_setProd
/--
info: 'TopComb.FiniteGComplex.isSubcomplex_setProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.isSubcomplex_setProd

#check @TopComb.FiniteGComplex.cellSum_prod
/--
info: 'TopComb.FiniteGComplex.cellSum_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.cellSum_prod

#check @TopComb.FiniteGComplex.eulerChar_fixed
/--
info: 'TopComb.FiniteGComplex.eulerChar_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.eulerChar_fixed

#check @TopComb.PointedAdditiveInvariant.unpointed
/--
info: 'TopComb.PointedAdditiveInvariant.unpointed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedAdditiveInvariant.unpointed

#check @TopComb.UniversalAdditiveGroup.burnsideEquiv
/--
info: 'TopComb.UniversalAdditiveGroup.burnsideEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.burnsideEquiv

#check @TopComb.UniversalAdditiveGroup.burnsideEquiv_of
/--
info: 'TopComb.UniversalAdditiveGroup.burnsideEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.burnsideEquiv_of

#check @TopComb.PointedFiniteGComplex.smash
/--
info: 'TopComb.PointedFiniteGComplex.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.smash

#check @TopComb.PointedFiniteGComplex.cellSum_smash
/--
info: 'TopComb.PointedFiniteGComplex.cellSum_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.cellSum_smash

#check @TopComb.UniversalAdditiveGroup.instCommRing
/--
info: 'TopComb.UniversalAdditiveGroup.instCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.instCommRing

#check @TopComb.UniversalAdditiveGroup.of_mul_of
/--
info: 'TopComb.UniversalAdditiveGroup.of_mul_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.of_mul_of

#check @TopComb.UniversalAdditiveGroup.one_eq
/--
info: 'TopComb.UniversalAdditiveGroup.one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.one_eq

#check @TopComb.UniversalAdditiveGroup.eq_mul
/--
info: 'TopComb.UniversalAdditiveGroup.eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.eq_mul

#check @TopComb.UniversalAdditiveGroup.burnsideRingEquiv
/--
info: 'TopComb.UniversalAdditiveGroup.burnsideRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.burnsideRingEquiv

#check @TopComb.UniversalAdditiveGroup.orbitEulerHom_bot_sq
/--
info: 'TopComb.UniversalAdditiveGroup.orbitEulerHom_bot_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.orbitEulerHom_bot_sq

#check @TopComb.UniversalAdditiveGroup.mark_burnsideEquiv_of
/--
info: 'TopComb.UniversalAdditiveGroup.mark_burnsideEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalAdditiveGroup.mark_burnsideEquiv_of

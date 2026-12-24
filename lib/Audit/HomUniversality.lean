module

import TopComb.EquivariantComparison.FreeWhitehead
import TopComb.GCW.SimplicialAction
import TopComb.Hom.Forest
import TopComb.Hom.Universal
import TopComb.Nerve.ComparableSets

/-!
# Axiom audit for the universality of Hom complexes and for trees and forests

`Nerve/ComparableSets.lean`: the complex of sets with a common comparable element.
`GCW/SimplicialAction.lean`, `EquivariantComparison/FreeWhitehead.lean`: `G`-CW structures on
realizations and the equivariant Whitehead theorem for free actions. `Hom/Universal.lean`:
universality of `Hom(K₂, G)`. `Hom/Forest.lean`: Hom complexes of trees and forests.
-/

#check TopComb.Nerve.orderComplex_le_comparableComplex
/--
info: 'TopComb.Nerve.orderComplex_le_comparableComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplex_le_comparableComplex

#check TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_inclusion
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_inclusion

#check TopComb.Nerve.hasComparableApex_face
/--
info: 'TopComb.Nerve.hasComparableApex_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.hasComparableApex_face

#check TopComb.support_smul_realization
/--
info: 'TopComb.support_smul_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_smul_realization

#check TopComb.isFreeAction_realization_iff
/--
info: 'TopComb.isFreeAction_realization_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeAction_realization_iff

#check TopComb.isCellularAction_realization
/--
info: 'TopComb.isCellularAction_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCellularAction_realization

#check TopComb.nonempty_gCWComplex_realization
/--
info: 'TopComb.nonempty_gCWComplex_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_gCWComplex_realization

#check TopComb.nonempty_gCWComplex_realization_of_free
/--
info: 'TopComb.nonempty_gCWComplex_realization_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_gCWComplex_realization_of_free

#check TopComb.isEmpty_fixedPoints_of_isFreeAction
/--
info: 'TopComb.isEmpty_fixedPoints_of_isFreeAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_fixedPoints_of_isFreeAction

#check TopComb.RelGCWComplex.exists_equivariantHomotopyEquiv_of_free
/--
info: 'TopComb.RelGCWComplex.exists_equivariantHomotopyEquiv_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariantHomotopyEquiv_of_free

#check TopComb.involutionGraph
/--
info: 'TopComb.involutionGraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionGraph

#check TopComb.relNeighborhoodPre_involutionGraph
/--
info: 'TopComb.relNeighborhoodPre_involutionGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relNeighborhoodPre_involutionGraph

#check TopComb.chainToBip
/--
info: 'TopComb.chainToBip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainToBip

#check TopComb.chainToBip_faceOrderHom
/--
info: 'TopComb.chainToBip_faceOrderHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainToBip_faceOrderHom

#check TopComb.exists_homotopyEquiv_chainToBip
/--
info: 'TopComb.exists_homotopyEquiv_chainToBip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_chainToBip

#check TopComb.HomComplex.HomInvCells.nonempty_gCWComplex
/--
info: 'TopComb.HomComplex.HomInvCells.nonempty_gCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.nonempty_gCWComplex

#check TopComb.HomComplex.HomInvCells.homInvEquiv
/--
info: 'TopComb.HomComplex.HomInvCells.homInvEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInvCells.homInvEquiv

#check TopComb.exists_equivariantHomotopyEquiv_homInv_edge
/--
info: 'TopComb.exists_equivariantHomotopyEquiv_homInv_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopyEquiv_homInv_edge

#check TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_of_foldRetraction
/--
info: 'TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_of_foldRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_of_foldRetraction

#check TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_incl
/--
info: 'TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_incl

#check TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_relIso
/--
info: 'TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_relIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_relIso

#check TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_of_isTree
/--
info: 'TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_of_isTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.exists_homotopyEquiv_comap_of_isTree

#check TopComb.HomComplex.HomSp.componentHomeomorph
/--
info: 'TopComb.HomComplex.HomSp.componentHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.componentHomeomorph

#check TopComb.HomComplex.HomSp.contractibleSpace_of_forall_not
/--
info: 'TopComb.HomComplex.HomSp.contractibleSpace_of_forall_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.contractibleSpace_of_forall_not

#check TopComb.HomComplex.HomSp.nonempty_homeomorph_sphere
/--
info: 'TopComb.HomComplex.HomSp.nonempty_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.nonempty_homeomorph_sphere

#check TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_sphere_of_isTree
/--
info: 'TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_sphere_of_isTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_sphere_of_isTree

#check TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_of_isAcyclic
/--
info: 'TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_of_isAcyclic

module

import TopComb.GroupTheory.FreeAbelianDeficiency
import TopComb.Simplicial.EdgePathPresentation
import TopComb.LinAlg.IntegerLattice

/-! # Axiom audit of the library: presentations of free abelian groups and of edge-path groups

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Presentations.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:2109.11952: the case `ℤⁿ` of Epstein's inequality (§3 there),
cocycles and path systems for edge-path groups, the presentation of an edge-path group by the
edges outside a spanning tree (Lemmas 2.2, 2.5 and 3.3 there), and sublattices of `ℤⁿ` and their
real spans (Lemmas 3.15 and 3.16 there). -/

#check TopComb.choose_two_add_card_le_card_add

/--
info: 'TopComb.choose_two_add_card_le_card_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.choose_two_add_card_le_card_add

#check TopComb.commRelsEquiv

/--
info: 'TopComb.commRelsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commRelsEquiv

#check TopComb.deficiency_multiplicative_fin_int

/--
info: 'TopComb.deficiency_multiplicative_fin_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deficiency_multiplicative_fin_int

#check TopComb.le_card

/--
info: 'TopComb.le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_card

#check TopComb.exists_presLin

/--
info: 'TopComb.exists_presLin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_presLin

#check TopComb.IsEdgeCocycle.edgePathGroupHom_mk

/--
info: 'TopComb.IsEdgeCocycle.edgePathGroupHom_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEdgeCocycle.edgePathGroupHom_mk

#check TopComb.EdgePathSystem.mem_of_forall_elem_mem

/--
info: 'TopComb.EdgePathSystem.mem_of_forall_elem_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdgePathSystem.mem_of_forall_elem_mem

#check TopComb.edgePresentationEquiv

/--
info: 'TopComb.edgePresentationEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgePresentationEquiv

#check TopComb.finrank_span_int_eq

/--
info: 'TopComb.finrank_span_int_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_span_int_eq

#check TopComb.exists_proj_ker_eq

/--
info: 'TopComb.exists_proj_ker_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_proj_ker_eq

module

import TopComb.CohenMacaulay.Main

/-!
# Axiom audit: Cohen–Macaulay complexes and posets

The statements of the results on Cohen–Macaulay complexes, posets, geometric lattices and matroids,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.isAcyclicBelow_iff
/--
info: 'TopComb.isAcyclicBelow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_iff

#check TopComb.isAcyclicBelow_map_iff
/--
info: 'TopComb.isAcyclicBelow_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_map_iff

#check TopComb.exists_contraction
/--
info: 'TopComb.exists_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contraction

#check TopComb.IsAcyclicBelow.ringHom
/--
info: 'TopComb.IsAcyclicBelow.ringHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.ringHom

#check TopComb.isAcyclicBelow_two_iff
/--
info: 'TopComb.isAcyclicBelow_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_two_iff

#check TopComb.isAcyclicBelow_of_isConnBelow
/--
info: 'TopComb.isAcyclicBelow_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_of_isConnBelow

#check TopComb.IsHomotopyCohenMacaulay.isCohenMacaulay
/--
info: 'TopComb.IsHomotopyCohenMacaulay.isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyCohenMacaulay.isCohenMacaulay

#check TopComb.IsCohenMacaulay.ringHom
/--
info: 'TopComb.IsCohenMacaulay.ringHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.ringHom

#check TopComb.IsCohenMacaulay.link
/--
info: 'TopComb.IsCohenMacaulay.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.link

#check TopComb.IsHomotopyCohenMacaulay.link
/--
info: 'TopComb.IsHomotopyCohenMacaulay.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyCohenMacaulay.link

#check TopComb.isCohenMacaulay_iff_link_singleton
/--
info: 'TopComb.isCohenMacaulay_iff_link_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_iff_link_singleton

#check TopComb.isCohenMacaulay_map_iff
/--
info: 'TopComb.isCohenMacaulay_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_map_iff

#check TopComb.isHomotopyCohenMacaulay_map_iff
/--
info: 'TopComb.isHomotopyCohenMacaulay_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_map_iff

#check TopComb.IsCohenMacaulay.skeleton
/--
info: 'TopComb.IsCohenMacaulay.skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.skeleton

#check TopComb.IsHomotopyCohenMacaulay.skeleton
/--
info: 'TopComb.IsHomotopyCohenMacaulay.skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyCohenMacaulay.skeleton

#check TopComb.isCohenMacaulay_iff_of_isPure
/--
info: 'TopComb.isCohenMacaulay_iff_of_isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_iff_of_isPure

#check TopComb.isHomotopyCohenMacaulay_iff_of_isPure
/--
info: 'TopComb.isHomotopyCohenMacaulay_iff_of_isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_iff_of_isPure

#check TopComb.IsCohenMacaulay.isPure
/--
info: 'TopComb.IsCohenMacaulay.isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.isPure

#check TopComb.IsCohenMacaulay.exists_isPure
/--
info: 'TopComb.IsCohenMacaulay.exists_isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.exists_isPure

#check TopComb.IsCohenMacaulay.facet_reachable
/--
info: 'TopComb.IsCohenMacaulay.facet_reachable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.facet_reachable

#check TopComb.isHomotopyCohenMacaulay_of_isShellable
/--
info: 'TopComb.isHomotopyCohenMacaulay_of_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_of_isShellable

#check TopComb.isCohenMacaulay_of_isShellable
/--
info: 'TopComb.isCohenMacaulay_of_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_of_isShellable

#check TopComb.isHomotopyCohenMacaulay_simplex
/--
info: 'TopComb.isHomotopyCohenMacaulay_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_simplex

#check TopComb.isHomotopyCohenMacaulay_simplexBoundary
/--
info: 'TopComb.isHomotopyCohenMacaulay_simplexBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_simplexBoundary

#check TopComb.isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold
/--
info: 'TopComb.isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold

#check TopComb.isCohenMacaulay_iff_of_isCombinatorialManifold
/--
info: 'TopComb.isCohenMacaulay_iff_of_isCombinatorialManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_iff_of_isCombinatorialManifold

#check TopComb.isHomotopyCohenMacaulay_of_isCombinatorialSphere
/--
info: 'TopComb.isHomotopyCohenMacaulay_of_isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_of_isCombinatorialSphere

#check TopComb.isHomotopyCohenMacaulay_of_isCombinatorialBall
/--
info: 'TopComb.isHomotopyCohenMacaulay_of_isCombinatorialBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_of_isCombinatorialBall

#check TopComb.IsAcyclicBelow.join
/--
info: 'TopComb.IsAcyclicBelow.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.join

#check TopComb.IsCohenMacaulay.join
/--
info: 'TopComb.IsCohenMacaulay.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.join

#check TopComb.IsHomotopyCohenMacaulay.join
/--
info: 'TopComb.IsHomotopyCohenMacaulay.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyCohenMacaulay.join

#check TopComb.IsAcyclicBelow.deletion
/--
info: 'TopComb.IsAcyclicBelow.deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.deletion

#check TopComb.isConnBelow_poly_deletion_set
/--
info: 'TopComb.isConnBelow_poly_deletion_set' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_deletion_set

#check TopComb.IsCohenMacaulay.deletion
/--
info: 'TopComb.IsCohenMacaulay.deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.deletion

#check TopComb.IsHomotopyCohenMacaulay.deletion
/--
info: 'TopComb.IsHomotopyCohenMacaulay.deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyCohenMacaulay.deletion

#check TopComb.IsCohenMacaulay.colorSelection
/--
info: 'TopComb.IsCohenMacaulay.colorSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.colorSelection

#check TopComb.IsHomotopyCohenMacaulay.colorSelection
/--
info: 'TopComb.IsHomotopyCohenMacaulay.colorSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyCohenMacaulay.colorSelection

#check TopComb.isCohenMacaulay_orderComplex_of_intervals
/--
info: 'TopComb.isCohenMacaulay_orderComplex_of_intervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_of_intervals

#check TopComb.isHomotopyCohenMacaulay_orderComplex_of_intervals
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_of_intervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_of_intervals

#check TopComb.isCohenMacaulay_orderComplex_iff
/--
info: 'TopComb.isCohenMacaulay_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_iff

#check TopComb.isHomotopyCohenMacaulay_orderComplex_iff
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_iff

#check TopComb.isCohenMacaulay_orderComplex_Ioo
/--
info: 'TopComb.isCohenMacaulay_orderComplex_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_Ioo

#check TopComb.isCohenMacaulay_orderComplex_of_strictMono
/--
info: 'TopComb.isCohenMacaulay_orderComplex_of_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_of_strictMono

#check TopComb.isCohenMacaulay_orderComplex_rankSelection
/--
info: 'TopComb.isCohenMacaulay_orderComplex_rankSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_rankSelection

#check TopComb.isHomotopyCohenMacaulay_orderComplex_rankSelection
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_rankSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_rankSelection

#check TopComb.isCohenMacaulay_orderComplex_sumLex
/--
info: 'TopComb.isCohenMacaulay_orderComplex_sumLex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_sumLex

#check TopComb.isHomotopyCohenMacaulay_orderComplex_sumLex
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_sumLex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_sumLex

#check TopComb.isCohenMacaulay_orderComplex_withBot
/--
info: 'TopComb.isCohenMacaulay_orderComplex_withBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_withBot

#check TopComb.isCohenMacaulay_orderComplex_withTop
/--
info: 'TopComb.isCohenMacaulay_orderComplex_withTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_withTop

#check TopComb.isELLabeling_prodLabel
/--
info: 'TopComb.isELLabeling_prodLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isELLabeling_prodLabel

#check TopComb.isNonpureShellable_orderComplex_prod
/--
info: 'TopComb.isNonpureShellable_orderComplex_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_prod

#check TopComb.isHomotopyCohenMacaulay_orderComplex_prod
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_prod

#check TopComb.isShellable_orderComplex_geometricLattice
/--
info: 'TopComb.isShellable_orderComplex_geometricLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_orderComplex_geometricLattice

#check TopComb.isHomotopyCohenMacaulay_orderComplex_geometricLattice
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_geometricLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_geometricLattice

#check TopComb.isCohenMacaulay_orderComplex_geometricLattice
/--
info: 'TopComb.isCohenMacaulay_orderComplex_geometricLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_orderComplex_geometricLattice

#check TopComb.isShellable_orderComplex_submodule
/--
info: 'TopComb.isShellable_orderComplex_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_orderComplex_submodule

#check TopComb.isHomotopyCohenMacaulay_orderComplex_submodule
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_submodule

#check TopComb.isUpperModularLattice_setoid
/--
info: 'TopComb.isUpperModularLattice_setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUpperModularLattice_setoid

#check TopComb.height_setoid
/--
info: 'TopComb.height_setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_setoid

#check TopComb.isShellable_orderComplex_properPartition
/--
info: 'TopComb.isShellable_orderComplex_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_orderComplex_properPartition

#check TopComb.isHomotopyCohenMacaulay_orderComplex_properPartition
/--
info: 'TopComb.isHomotopyCohenMacaulay_orderComplex_properPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_orderComplex_properPartition

#check TopComb.finrank_redHom_of_isAcyclicBelow
/--
info: 'TopComb.finrank_redHom_of_isAcyclicBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_redHom_of_isAcyclicBelow

#check TopComb.IsCohenMacaulay.finrank_redHom
/--
info: 'TopComb.IsCohenMacaulay.finrank_redHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.finrank_redHom

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isShellable
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isShellable

#check TopComb.finrank_reducedSingularHomology_of_isShellable
/--
info: 'TopComb.finrank_reducedSingularHomology_of_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_reducedSingularHomology_of_isShellable

#check TopComb.isHomotopyCohenMacaulay_matroidComplex
/--
info: 'TopComb.isHomotopyCohenMacaulay_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_matroidComplex

#check TopComb.isCohenMacaulay_matroidComplex
/--
info: 'TopComb.isCohenMacaulay_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_matroidComplex

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_matroidComplex
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_matroidComplex

#check TopComb.finrank_reducedSingularHomology_matroidComplex
/--
info: 'TopComb.finrank_reducedSingularHomology_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_reducedSingularHomology_matroidComplex

#check TopComb.finrank_redHom_matroidComplex
/--
info: 'TopComb.finrank_redHom_matroidComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_redHom_matroidComplex

#check TopComb.matroidSphereNumber_of_eRank_eq_zero
/--
info: 'TopComb.matroidSphereNumber_of_eRank_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidSphereNumber_of_eRank_eq_zero

#check TopComb.matroidSphereNumber_of_isColoop
/--
info: 'TopComb.matroidSphereNumber_of_isColoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidSphereNumber_of_isColoop

#check TopComb.matroidSphereNumber_eq_delete_add_contract
/--
info: 'TopComb.matroidSphereNumber_eq_delete_add_contract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidSphereNumber_eq_delete_add_contract

#check TopComb.matroidSphereNumber_pos_iff
/--
info: 'TopComb.matroidSphereNumber_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidSphereNumber_pos_iff

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_fano
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_fano' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_fano

#check TopComb.isHomotopyCohenMacaulay_rankSelection_geometricLattice
/--
info: 'TopComb.isHomotopyCohenMacaulay_rankSelection_geometricLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_rankSelection_geometricLattice

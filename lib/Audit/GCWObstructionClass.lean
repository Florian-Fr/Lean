module

import TopComb.GCW.RelSubcomplex
import TopComb.GCW.FreeExtension
import TopComb.GCW.ObstructionDifference

/-! # Axiom audit of relative complexes, free extension and the obstruction class

Prints the main results of `GCW/RelSubcomplex.lean`, `GCW/FreeExtension.lean` and
`GCW/ObstructionDifference.lean` (relative `G`-complexes of a subcomplex, extension over free cells,
difference cochains and the obstruction class after T. tom Dieck, *Transformation Groups*, II.3)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/GCWObstructionClass.lean`.
-/

-- Attaching the cells outside a subcomplex.
#check @TopComb.GCellAttachment.relUnion

/--
info: 'TopComb.GCellAttachment.relUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.relUnion

-- The relative complex (C, E) of a subcomplex (tom Dieck, p. 99).
#check @TopComb.RelGCWComplex.IsSubcomplex.rel

/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.rel

-- A cellular action relative to an invariant subcomplex (tom Dieck II(1.15)).
#check @TopComb.IsCellularAction.toRelGCWComplex

/--
info: 'TopComb.IsCellularAction.toRelGCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.toRelGCWComplex

-- Extension over free cells to the m-skeleton into a space with π_k = 0 for k < m.
#check @TopComb.RelGCWComplex.exists_extend_skeletonLT_of_free

/--
info: 'TopComb.RelGCWComplex.exists_extend_skeletonLT_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_skeletonLT_of_free

-- Extension over a free complex of dimension at most m.
#check @TopComb.RelGCWComplex.exists_extend_of_free

/--
info: 'TopComb.RelGCWComplex.exists_extend_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_of_free

-- The coboundary formula c(g₀) − c(g₁) = δ d(g₀, g₁) (tom Dieck II(3.13), (3.14)).
#check @TopComb.RelGCWComplex.obstructionCochain_sub_eq

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_sub_eq

-- Homotopic maps have the same obstruction cochain.
#check @TopComb.RelGCWComplex.obstructionCochain_eq_of_homotopic

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_eq_of_homotopic

-- The class vanishes if the restriction to the (n − 1)-skeleton extends.
#check @TopComb.RelGCWComplex.obstructionCochain_isCoboundary_of_extends

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_isCoboundary_of_extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_isCoboundary_of_extends

-- G-maps agreeing on the base are G-homotopic on the (n − 1)-skeleton.
#check @TopComb.RelGCWComplex.exists_gHomotopy_skeletonLT_of_free

/--
info: 'TopComb.RelGCWComplex.exists_gHomotopy_skeletonLT_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_gHomotopy_skeletonLT_of_free

-- Equivariant homotopy extension from the (n − 1)-skeleton to the n-skeleton.
#check @TopComb.RelGCWComplex.exists_homotopy_extension_skeletonLT

/--
info: 'TopComb.RelGCWComplex.exists_homotopy_extension_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_extension_skeletonLT

-- The obstruction class does not depend on the map on the n-skeleton.
#check @TopComb.RelGCWComplex.obstructionCochain_sub_isCoboundary_of_free

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_sub_isCoboundary_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_sub_isCoboundary_of_free

-- Equivariant homotopy extension from the base.
#check @TopComb.RelGCWComplex.exists_eq_on_base_of_gHomotopy

/--
info: 'TopComb.RelGCWComplex.exists_eq_on_base_of_gHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_eq_on_base_of_gHomotopy

-- A nonzero obstruction class excludes an extension.
#check @TopComb.RelGCWComplex.not_exists_extend_of_not_isCoboundary

/--
info: 'TopComb.RelGCWComplex.not_exists_extend_of_not_isCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.not_exists_extend_of_not_isCoboundary

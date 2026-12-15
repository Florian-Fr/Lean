import TopComb.Combinatorics.Chessboard.SigmaBridge
import TopComb.Combinatorics.RankSelected

/-!
# Axiom audit for multiple chessboard shellability

The declarations below give the facet models, ordered exchange criteria, and shellability
theorems used in Theorems 3.1 and 3.2 of arXiv:1702.05466, and the shellability of the
rank-selected subset lattices (`TopComb/Combinatorics/RankSelected.lean`).
-/

#check TopComb.isShellable_of_ordered_facets
#check TopComb.isShellable_of_keyed_facets
#check TopComb.isShellable_of_subtype_image
#check TopComb.isShellable_multiChessCx_of_legalPre
#check TopComb.Chessboard.IsLegal.exists_placement
#check TopComb.Chessboard.isPure_legalPre
#check TopComb.Chessboard.Placement.shellingKey_injective
#check TopComb.Chessboard.exists_earlier_move
#check TopComb.Chessboard.isShellable_legalPre
#check TopComb.isShellable_multiChessCx

/--
info: 'TopComb.isShellable_of_ordered_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_of_ordered_facets

/--
info: 'TopComb.isShellable_of_keyed_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_of_keyed_facets

/--
info: 'TopComb.isShellable_of_subtype_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_of_subtype_image

/--
info: 'TopComb.isShellable_multiChessCx_of_legalPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_multiChessCx_of_legalPre

/--
info: 'TopComb.Chessboard.IsLegal.exists_placement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.IsLegal.exists_placement

/--
info: 'TopComb.Chessboard.isPure_legalPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.isPure_legalPre

/--
info: 'TopComb.Chessboard.Placement.shellingKey_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.Placement.shellingKey_injective

/--
info: 'TopComb.Chessboard.exists_earlier_move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.exists_earlier_move

/--
info: 'TopComb.Chessboard.isShellable_legalPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.isShellable_legalPre

/--
info: 'TopComb.isShellable_multiChessCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_multiChessCx

#check TopComb.isShellable_of_equiv_image

/--
info: 'TopComb.isShellable_of_equiv_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_of_equiv_image

#check TopComb.Chessboard.mem_symmetricPre_iff_exists_placement

/--
info: 'TopComb.Chessboard.mem_symmetricPre_iff_exists_placement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.mem_symmetricPre_iff_exists_placement

#check TopComb.Chessboard.SymmetricPlacement.vertices_transfer_inter

/--
info: 'TopComb.Chessboard.SymmetricPlacement.vertices_transfer_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.SymmetricPlacement.vertices_transfer_inter

#check TopComb.Chessboard.SymmetricPlacement.symmetricShellingKey_injective

/--
info: 'TopComb.Chessboard.SymmetricPlacement.symmetricShellingKey_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.SymmetricPlacement.symmetricShellingKey_injective

#check TopComb.Chessboard.symmetric_shelling_exchange

/--
info: 'TopComb.Chessboard.symmetric_shelling_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.symmetric_shelling_exchange

#check TopComb.Chessboard.isShellable_symmetricPre

/--
info: 'TopComb.Chessboard.isShellable_symmetricPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.isShellable_symmetricPre

#check TopComb.isShellable_symmetricMultiChessCx

/--
info: 'TopComb.isShellable_symmetricMultiChessCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_symmetricMultiChessCx

#check TopComb.Chessboard.mem_sigmaCx_iff_image_mem_symmetricPre

/--
info: 'TopComb.Chessboard.mem_sigmaCx_iff_image_mem_symmetricPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.mem_sigmaCx_iff_image_mem_symmetricPre

#check TopComb.isShellable_sigmaCx

/--
info: 'TopComb.isShellable_sigmaCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_sigmaCx

-- Rank-selected subset lattices are shellable (Combinatorics/RankSelected.lean).
#check TopComb.RankSelected.isShellable

/-- info: 'TopComb.RankSelected.isShellable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankSelected.isShellable

-- Their order complexes are (b - a - 1)-connected (Combinatorics/RankSelected.lean).
#check TopComb.RankSelected.connGE_layer

/-- info: 'TopComb.RankSelected.connGE_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankSelected.connGE_layer

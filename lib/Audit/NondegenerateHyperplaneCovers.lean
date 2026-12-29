import TopComb.Combinatorics.EdgeSlicing

/-! # Axiom audit of the library: nondegenerate hyperplane covers of the cube

Source: L. Sauermann, Z. Xu, *Nondegenerate hyperplane covers of the hypercube*, arXiv:2507.00773.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/NondegenerateHyperplaneCovers.lean`. The file imports only the modules of the results it
checks, not the root `TopComb`. -/

-- Theorem 2.1 for polynomials over a domain and arbitrary finite grids.
#check TopComb.sum_card_sub_one_le_totalDegree

/-- info: 'TopComb.sum_card_sub_one_le_totalDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_card_sub_one_le_totalDegree

-- Theorem 2.1 for grids over a field: the theorem of Alon and Füredi.
#check TopComb.alon_furedi_grid

/-- info: 'TopComb.alon_furedi_grid' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alon_furedi_grid

-- Theorem 2.1: the theorem of Alon and Füredi for the vertices of the cube.
#check TopComb.alon_furedi_cube

/-- info: 'TopComb.alon_furedi_cube' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.alon_furedi_cube

-- Hyperplanes as affine subspaces of codimension one.
#check TopComb.isHyperplane_iff_affineSubspace

/-- info: 'TopComb.isHyperplane_iff_affineSubspace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHyperplane_iff_affineSubspace

-- The support of a normal vector is determined by the hyperplane.
#check TopComb.HasNormal.apply_ne_zero_iff

/-- info: 'TopComb.HasNormal.apply_ne_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNormal.apply_ne_zero_iff

-- The condition of Theorem 1.1 in terms of the edges of the cube.
#check TopComb.isNondegenerateCover_iff_edges

/-- info: 'TopComb.isNondegenerateCover_iff_edges' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNondegenerateCover_iff_edges

-- Theorem 1.1: nondegenerate covers have at least `n / 2` hyperplanes.
#check TopComb.IsNondegenerateCover.half_le_card

/-- info: 'TopComb.IsNondegenerateCover.half_le_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNondegenerateCover.half_le_card

-- Remark after the proof of Theorem 1.1: the bound `n / 2 + 1`.
#check TopComb.IsNondegenerateCover.half_add_one_le_card

/-- info: 'TopComb.IsNondegenerateCover.half_add_one_le_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNondegenerateCover.half_add_one_le_card

-- Introduction: the bound for skew covers.
#check TopComb.IsSkewCover.half_le_card

/-- info: 'TopComb.IsSkewCover.half_le_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSkewCover.half_le_card

-- Introduction: the `n` hyperplanes that show that the bound is tight up to a constant factor.
#check TopComb.isSkewCover_layerCover

/-- info: 'TopComb.isSkewCover_layerCover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSkewCover_layerCover

-- Introduction: the number of these hyperplanes.
#check TopComb.card_layerCover

/-- info: 'TopComb.card_layerCover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_layerCover

-- Introduction: a nondegenerate cover with `n` hyperplanes.
#check TopComb.exists_isNondegenerateCover_card_eq

/-- info: 'TopComb.exists_isNondegenerateCover_card_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isNondegenerateCover_card_eq

-- Introduction: slicing in terms of the signs at the endpoints.
#check TopComb.slices_iff

/-- info: 'TopComb.slices_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.slices_iff

-- Corollary 1.2: slicing all edges with bounded integer coefficients.
#check TopComb.card_div_le_card_of_slices

/-- info: 'TopComb.card_div_le_card_of_slices' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_div_le_card_of_slices

-- Abstract: `n` hyperplanes with coefficients in `{0, 1}` that slice all edges.
#check TopComb.exists_slices_card_eq

/-- info: 'TopComb.exists_slices_card_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_slices_card_eq

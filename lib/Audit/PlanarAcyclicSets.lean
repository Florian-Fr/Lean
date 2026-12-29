import TopComb.Planar.AcyclicSets

/-! # Axiom audit of the library: planar digraphs without large acyclic sets

Source: K. Knauer, P. Valicov, P. S. Wenger, *Planar digraphs without large acyclic sets*,
arXiv:1504.06726. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/PlanarAcyclicSets.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1: oriented planar graphs with `n` vertices and digirth `g`.
#check TopComb.exists_isOrientedPlanar_digirth_acyclicSet

/-- info: 'TopComb.exists_isOrientedPlanar_digirth_acyclicSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrientedPlanar_digirth_acyclicSet

-- Theorem 1, the two forms of the number of vertices.
#check TopComb.sub_div_eq_ceil

/-- info: 'TopComb.sub_div_eq_ceil' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sub_div_eq_ceil

-- Theorem 1 for `g = 3`.
#check TopComb.exists_isOrientedPlanar_digirth_three_acyclicSet

/-- info: 'TopComb.exists_isOrientedPlanar_digirth_three_acyclicSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrientedPlanar_digirth_three_acyclicSet

-- Section 2: an oriented planar graph with seven vertices.
#check TopComb.exists_isOrientedPlanar_card_acyclicSet_le_four

/-- info: 'TopComb.exists_isOrientedPlanar_card_acyclicSet_le_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrientedPlanar_card_acyclicSet_le_four

-- Conjecture 1 (Harutyunyan) does not hold.
#check TopComb.not_forall_three_mul_div_five_le_card_acyclicSet

/-- info: 'TopComb.not_forall_three_mul_div_five_le_card_acyclicSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_forall_three_mul_div_five_le_card_acyclicSet

-- Abstract: the constant `1 / 2` is best possible.
#check TopComb.not_forall_mul_le_card_acyclicSet

/-- info: 'TopComb.not_forall_mul_le_card_acyclicSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_forall_mul_le_card_acyclicSet

-- Drawings of double fans.
#check TopComb.exists_isBasedDrawing_of_height

/-- info: 'TopComb.exists_isBasedDrawing_of_height' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isBasedDrawing_of_height

-- Iterated double fans are planar.
#check TopComb.isPlanarGraph_induce_iteratedFan

/-- info: 'TopComb.isPlanarGraph_induce_iteratedFan' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPlanarGraph_induce_iteratedFan

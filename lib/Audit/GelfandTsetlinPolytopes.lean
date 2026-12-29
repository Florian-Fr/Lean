import TopComb.GelfandTsetlin.NonintegralVertices

/-! # Axiom audit of the library: vertices of Gelfand–Tsetlin polytopes

Source: J. A. De Loera, T. B. McAllister, *Vertices of Gelfand-Tsetlin polytopes*,
arXiv:math/0309329. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/GelfandTsetlinPolytopes.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

open TopComb

-- The directions of the minimal face of a point of a polytope.
#check mem_vectorSpan_minimalFace_iff

/-- info:
  'TopComb.mem_vectorSpan_minimalFace_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_vectorSpan_minimalFace_iff

-- Gelfand–Tsetlin polytopes are polytopes.
#check GelfandTsetlin.isPolytope_gtPolytope

/-- info:
  'TopComb.GelfandTsetlin.isPolytope_gtPolytope'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.isPolytope_gtPolytope

-- Theorem 1.5.
#check GelfandTsetlin.finrank_ker_tilingMatrix

/-- info:
  'TopComb.GelfandTsetlin.finrank_ker_tilingMatrix'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.finrank_ker_tilingMatrix

-- Corollary 1.6, the kernel.
#check GelfandTsetlin.mem_extremePoints_iff_ker_eq_bot

/-- info:
  'TopComb.GelfandTsetlin.mem_extremePoints_iff_ker_eq_bot'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.mem_extremePoints_iff_ker_eq_bot

-- Corollary 1.6, the determinants.
#check GelfandTsetlin.mem_extremePoints_iff_exists_det_ne_zero

/-- info:
  'TopComb.GelfandTsetlin.mem_extremePoints_iff_exists_det_ne_zero'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.mem_extremePoints_iff_exists_det_ne_zero

-- A criterion for vertices.
#check GelfandTsetlin.mem_extremePoints_iff_forall

/-- info:
  'TopComb.GelfandTsetlin.mem_extremePoints_iff_forall'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.mem_extremePoints_iff_forall

-- Theorem 1.7.
#check GelfandTsetlin.forall_vertices_integral_iff

/-- info:
  'TopComb.GelfandTsetlin.forall_vertices_integral_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.forall_vertices_integral_iff

-- Proposition 2.3.
#check GelfandTsetlin.exists_intCast_eq_of_le_four

/-- info:
  'TopComb.GelfandTsetlin.exists_intCast_eq_of_le_four'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.exists_intCast_eq_of_le_four

-- Proposition 2.4.
#check GelfandTsetlin.exists_mem_extremePoints_den_eq

/-- info:
  'TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq

-- Proposition 2.4 for larger arrays.
#check GelfandTsetlin.exists_mem_extremePoints_den_eq_of_le

/-- info:
  'TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq_of_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.exists_mem_extremePoints_den_eq_of_le

-- Nonintegral vertices.
#check GelfandTsetlin.exists_nonintegral_vertex

/-- info:
  'TopComb.GelfandTsetlin.exists_nonintegral_vertex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.exists_nonintegral_vertex

-- Common denominators.
#check GelfandTsetlin.exists_det_mul_eq_intCast

/-- info:
  'TopComb.GelfandTsetlin.exists_det_mul_eq_intCast'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.exists_det_mul_eq_intCast

-- Common denominators at most `(n - 1)!`.
#check GelfandTsetlin.exists_le_factorial_mul_eq_intCast

/-- info:
  'TopComb.GelfandTsetlin.exists_le_factorial_mul_eq_intCast'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.exists_le_factorial_mul_eq_intCast

-- Proposition 2.5.
#check GelfandTsetlin.exists_rat_den_lt

/-- info:
  'TopComb.GelfandTsetlin.exists_rat_den_lt'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GelfandTsetlin.exists_rat_den_lt

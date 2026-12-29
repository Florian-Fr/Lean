module

public import TopComb.Polytopes.PolyhedronDiameter

/-!
# The theorem of Kalai and Kleitman on the diameter of graphs of polyhedra

Let `P` be a polyhedron of dimension `d` with `n` facets, bounded or not. Any two vertices of `P`
are joined by an edge path of length at most `n ^ (log₂ d + 1)`. So the diameter of the graph of `P`
is at most `n ^ (log₂ d + 2)`, which is the bound of Kalai and Kleitman.

* `TopComb.Polytopes.exists_walk_length_le_rpow_logb_add_one`: the edge paths.
* `TopComb.Polytopes.diam_graph_le_rpow_logb_add_two`: **the theorem of Kalai and Kleitman**.
* `TopComb.Polytopes.maxDiamPolyhedron_le_rpow_logb_add_two`: the same bound for the largest
  diameter `Δ(d, n)` of the graph of a polyhedron of dimension `d` with at most `n` facets.

The facets are the faces of dimension `d - 1`, and a polyhedron is the set of the solutions of
finitely many linear inequalities. The estimate for the length of the paths comes from the recursion
for increasing paths in `TopComb.Polytopes.KalaiKleitman`.

## References

* G. Kalai, D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of polyhedra*,
  Bull. Amer. Math. Soc. 26 (1992), 315–316, arXiv:math/9204233.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Short edge paths**: any two vertices of a polyhedron of dimension `d` with `n` facets are
joined by an edge path of length at most `n ^ (log₂ d + 1)`. In dimension `0` there is only one
vertex. -/
theorem exists_walk_length_le_rpow_logb_add_one (hP : TauCeti.IsConvexPolyhedron P) {d n : ℕ}
    (hd : affineDim P = d) (hn : {H | IsFacet P H}.ncard = n) (u v : P.extremePoints ℝ) :
    ∃ p : (graph P).Walk u v, (p.length : ℝ) ≤ (n : ℝ) ^ (Real.logb 2 d + 1) := by
  obtain ⟨p, hp⟩ := exists_walk_length_le_stepBound hP u v hn.le
  refine ⟨p, (Nat.cast_le.2 hp).trans ?_⟩
  rw [hd]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [stepBound_zero_left, Nat.cast_zero]
    positivity
  have hn0 : 1 ≤ n := by
    refine (Nat.succ_le_of_lt (hd0.trans_eq hd.symm)).trans
      ((affineDim_le_ncard_facets_of_mem_extremePoints hP v.2).trans (le_trans ?_ hn.le))
    exact ncard_le_ncard (fun _ h => h.1) (finite_facets_of_isConvexPolyhedron hP)
  refine (stepBound_le_rpow hd0 hn0).trans_eq ?_
  exact two_mul_rpow_logb (by exact_mod_cast hd0) (by exact_mod_cast hn0)

/-- For natural numbers `d` and `n` the bound `n ^ (log₂ d + 1)` is at most `n ^ (log₂ d + 2)`. -/
theorem rpow_logb_add_one_le (d n : ℕ) :
    (n : ℝ) ^ (Real.logb 2 d + 1) ≤ (n : ℝ) ^ (Real.logb 2 d + 2) := by
  have hlog : 0 ≤ Real.logb 2 d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
    positivity
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by linarith)

/-- **The quasi-polynomial bound of Kalai and Kleitman** (Theorem 1 of G. Kalai and D. J. Kleitman,
*A quasi-polynomial bound for the diameter of graphs of polyhedra*, arXiv:math/9204233): the graph
of a polyhedron of dimension `d` with `n` facets has a diameter of at most `n ^ (log₂ d + 2)`. The
polyhedron can be unbounded. If it has a vertex, its graph is connected; if it has none, the graph
is empty and the diameter is `0`. -/
theorem diam_graph_le_rpow_logb_add_two (hP : TauCeti.IsConvexPolyhedron P) {d n : ℕ}
    (hd : affineDim P = d) (hn : {H | IsFacet P H}.ncard = n) :
    (graph P).Preconnected ∧ ((graph P).diam : ℝ) ≤ (n : ℝ) ^ (Real.logb 2 d + 2) := by
  refine ⟨fun u v => (exists_walk_length_le_rpow_logb_add_one hP hd hn u v).nonempty, ?_⟩
  rcases isEmpty_or_nonempty (P.extremePoints ℝ) with h | h
  · rw [SimpleGraph.diam_eq_zero.2 (.inr inferInstance), Nat.cast_zero]
    positivity
  have := (finite_extremePoints_of_isConvexPolyhedron hP).to_subtype
  obtain ⟨u, v, huv⟩ := (graph P).exists_dist_eq_diam
  obtain ⟨p, hp⟩ := exists_walk_length_le_rpow_logb_add_one hP hd hn u v
  rw [← huv]
  exact ((Nat.cast_le.2 (SimpleGraph.dist_le p)).trans hp).trans (rpow_logb_add_one_le d n)

/-- **The bound for `Δ(d, n)`** (Theorem 1 of arXiv:math/9204233): the largest diameter of the graph
of a polyhedron of dimension `d` with at most `n` facets, among those with a vertex, is at most
`n ^ (log₂ d + 2)`. -/
theorem maxDiamPolyhedron_le_rpow_logb_add_two (d n : ℕ) :
    (maxDiamPolyhedron d n : ℝ) ≤ (n : ℝ) ^ (Real.logb 2 d + 2) := by
  have hlog : 0 ≤ Real.logb 2 d + 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp
    · linarith [Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ d by exact_mod_cast h)]
  rw [← Nat.le_floor_iff (by positivity), maxDiamPolyhedron_le_iff]
  intro P hP hd hn
  rw [Nat.le_floor_iff (by positivity)]
  exact (diam_graph_le_rpow_logb_add_two hP.1 hd rfl).2.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hn) hlog)

end TopComb.Polytopes

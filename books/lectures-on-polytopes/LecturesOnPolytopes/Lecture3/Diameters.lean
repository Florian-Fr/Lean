module

public import TopComb.Polytopes.AffineCubes
public import TopComb.Polytopes.PolygonDiameters

/-!
# Lecture 3: diameters of the graphs of polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 3.3, pp. 83–84.

The number `Δ(d, n)` is `maxDiam d n`: the largest diameter of the graph of a polytope of dimension
`d` with at most `n` facets. The bound `Δ(d, n) ≤ n - d` (Conjecture 3.8) does not hold in general:
F. Santos, *A counterexample to the Hirsch conjecture*, Ann. of Math. 176 (2012), 383–412. The
strict monotone form (Conjecture 3.9) implies it, so it does not hold in general either. The
theorems of this file are independent of these conjectures.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **The diameter** (p. 83): the diameter of the graph of a polytope is the smallest number `k`
such that any two vertices are joined by a walk with at most `k` edges. -/
theorem page_83_diameter (hP : IsPolytope P) :
    IsLeast {k | ∀ u v : P.extremePoints ℝ, ∃ p : (graph P).Walk u v, p.length ≤ k}
      (graph P).diam := by
  constructor
  · intro u v
    obtain ⟨p, hp⟩ := (preconnected_graph hP u v).exists_walk_length_eq_dist
    exact ⟨p, hp.trans_le (dist_graph_le_diam hP u v)⟩
  · intro k hk
    refine (diam_graph_le_iff hP).2 fun u v => ?_
    obtain ⟨p, hp⟩ := hk u v
    exact (SimpleGraph.dist_le p).trans hp

/-- **The number `Δ(d, n)`** (p. 83), for `n > d ≥ 1`: it is the largest diameter of the graph of a
polytope of dimension `d` in `ℝ^d` with at most `n` facets. -/
theorem page_83_max_diameter {d n : ℕ} (hd : 1 ≤ d) (hn : d < n) :
    IsGreatest {k | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ affineDim P = d ∧
      {H | IsFacet P H}.ncard ≤ n ∧ (graph P).diam = k} (maxDiam d n) :=
  isGreatest_maxDiam hd hn

/-- The number `Δ(d, n)` bounds the diameters of the polytopes of dimension `d` with at most `n`
facets in every space (p. 83). -/
theorem page_83_diameter_le (hP : IsPolytope P) {n : ℕ} (hn : {H | IsFacet P H}.ncard ≤ n) :
    (graph P).diam ≤ maxDiam (affineDim P) n :=
  diam_graph_le_maxDiam hP hn

/-- **Polygons** (p. 83): `Δ(2, n) = ⌊n / 2⌋` for `n ≥ 3`. -/
theorem page_83_dimension_two {n : ℕ} (hn : 3 ≤ n) : maxDiam 2 n = n / 2 :=
  maxDiam_two hn

/-- The diameter of the graph of every polygon with `n` edges is `⌊n / 2⌋` (p. 83). -/
theorem page_83_polygon (hP : IsPolytope P) (hd : affineDim P = 2) :
    (graph P).diam = {H | IsFacet P H}.ncard / 2 :=
  diam_graph_of_affineDim_eq_two hP hd

/-- **Common facets** (p. 84): if a polytope of dimension `d` has fewer than `2 d` facets, then any
two vertices lie on a common facet. -/
theorem page_84_common_facet (hP : IsPolytope P) (hn : {H | IsFacet P H}.ncard < 2 * affineDim P)
    (u v : P.extremePoints ℝ) : ∃ H, IsFacet P H ∧ (u : E) ∈ H ∧ (v : E) ∈ H :=
  exists_isFacet_mem_mem hP hn u.2 v.2

/-- Every vertex of a polytope of dimension `d` lies on at least `d` facets (p. 84). -/
theorem page_84_facets_at_vertex (hP : IsPolytope P) (v : P.extremePoints ℝ) :
    affineDim P ≤ {H | IsFacet P H ∧ (v : E) ∈ H}.ncard :=
  affineDim_le_ncard_facets_vertex hP v.2

/-- **Reduction to a facet** (p. 84): `Δ(d, n) ≤ Δ(d - 1, n - 1)` for `n < 2 d`. -/
theorem page_84_reduction {d n : ℕ} (hn : n < 2 * d) : maxDiam d n ≤ maxDiam (d - 1) (n - 1) :=
  maxDiam_le_maxDiam_sub_one hn

/-- **Reduction to twice as many facets as the dimension** (p. 84): `Δ(d, n) ≤ Δ(n - d, 2 (n - d))`
for `d < n < 2 d`. -/
theorem page_84_reduction_two_mul {d n : ℕ} (hdn : d < n) (hn : n < 2 * d) :
    maxDiam d n ≤ maxDiam (n - d) (2 * (n - d)) :=
  maxDiam_le_maxDiam_two_mul hdn.le hn

/-- **The cube** (p. 84): it has dimension `d`, it has `2 d` facets, and the diameter of its graph
is at least `d`. -/
theorem page_84_cube (d : ℕ) : affineDim (Icc (0 : Fin d → ℝ) 1) = d ∧
    {H | IsFacet (Icc (0 : Fin d → ℝ) 1) H}.ncard = 2 * d ∧
      d ≤ (graph (Icc (0 : Fin d → ℝ) 1)).diam :=
  ⟨affineDim_unitCube d, ncard_facets_unitCube d,
    (affineDim_unitCube d).ge.trans (isAffineCube_unitCube d).affineDim_le_diam⟩

/-- **The lower bound from the cube** (p. 84): `Δ(d, 2 d) ≥ d`. -/
theorem page_84_lower_bound (d : ℕ) : d ≤ maxDiam d (2 * d) := le_maxDiam_two_mul d

end LecturesOnPolytopes

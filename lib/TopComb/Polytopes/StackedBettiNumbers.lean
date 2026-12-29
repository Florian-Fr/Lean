module

public import TopComb.Graph.ConnectedSumsTrees
public import TopComb.MonomialIdeals.SpecialBettiNumbers
public import TopComb.Polytopes.PolygonTypes
public import TopComb.Polytopes.StackedPolytopes

/-!
# The Betti numbers `β_{k-1,k}` of stacked polytopes

Let `P` be a stacked polytope of dimension `d` with `n` vertices, `Δ(P)` its boundary complex, and
`b_k(Δ(P))` the sum of `cc(Δ(P)[W]) - 1` over the sets `W` of `k` vertices, where `cc` counts
connected components. For `d ≥ 3` the graph of `Δ(P)` is a `d`-connected sum of `n - d` complete
graphs with `d + 1` vertices, and for `d = 2` it is a cycle.

* `TopComb.Polytopes.IsStackedPolytope.specialBetti_eq`: **`b_k(Δ(P)) = (k - 1) C(n - d, k)` for
  `d ≥ 3`.**
* `TopComb.Polytopes.specialBetti_of_affineDim_eq_two`,
  `TopComb.Polytopes.IsStackedPolytope.specialBetti_eq_of_two`: **the numbers for `d = 2`**.
* `TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq`,
  `TopComb.Polytopes.IsStackedPolytope.gradedBettiNumber_eq_of_two`: **the graded Betti numbers
  `β_{k-1,k}` of the face ring of `Δ(P)` over every field**, for `k ≥ 1`.

## References

* N. Terai, T. Hibi, *Computation of Betti numbers of monomial ideals associated with stacked
  polytopes*, Manuscripta Math. 92 (1997), 447–453.
* S. Choi, J. S. Kim, *A combinatorial proof of a formula for Betti numbers of a stacked polytope*,
  arXiv:0902.2444.
-/

@[expose] public section

noncomputable section

open Set Convex MvPolynomial TopComb.Polytope TopComb.MonomialIdeals

universe u

namespace TopComb.Polytopes

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d n : ℕ}

/-- The graph of the boundary of a simplex of dimension at least two is complete. -/
theorem IsSimplexBoundary.oneSkeleton_eq_top {V : Type*} {K : AbstractSimplicialComplex V}
    (h : IsSimplexBoundary d K) (hd : 2 ≤ d) : ComplexSums.oneSkeleton K = ⊤ := by
  classical
  ext v w
  rw [ComplexSums.oneSkeleton_adj, SimpleGraph.top_adj, h.2]
  refine and_iff_left ⟨Finset.insert_nonempty _ _, fun hu => ?_⟩
  have h1 := Finset.card_le_two (a := v) (b := w)
  rw [← Set.ncard_coe_finset, hu, Set.ncard_univ, h.1] at h1
  omega

/-- **The graph of the boundary complex of a stacked polytope**: for `d ≥ 3` and a stacked polytope
of dimension `d` with `n` vertices it is a `d`-connected sum of `n - d` complete graphs with `d + 1`
vertices (Section 3 of arXiv:0902.2444). -/
theorem IsStackedPolytope.exists_isIteratedConnectedSum_graph (h : IsStackedPolytope d P)
    (hd : 3 ≤ d) : ∃ (V₁ : Type u) (G₁ : SimpleGraph V₁) (l : List (Σ W : Type u, SimpleGraph W)),
      GraphSums.IsIteratedConnectedSum d G₁ l (ComplexSums.oneSkeleton (vertexComplex P)) ∧
        (G₁ = ⊤ ∧ Nat.card V₁ = d + 1) ∧ (∀ H ∈ l, H.2 = ⊤ ∧ Nat.card H.1 = d + 1) ∧
          (P.extremePoints ℝ).ncard = d + (l.length + 1) := by
  obtain ⟨V₁, K₁, l, h1, h2, h3, h4⟩ := h.exists_isIteratedConnectedSum (by omega)
  refine ⟨V₁, _, _, h1.oneSkeleton hd, ⟨h2.oneSkeleton_eq_top (by omega), h2.1⟩, ?_, by
    rw [List.length_map, h4]⟩
  intro H hH
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hH
  exact ⟨(h3 L hL).oneSkeleton_eq_top (by omega), (h3 L hL).1⟩

/-- **The special graded Betti numbers of a stacked polytope**: Theorem 3.9 of arXiv:0902.2444, the
case `d ≥ 3`. For a stacked polytope `P` of dimension `d ≥ 3` with `n` vertices and all `k`
`b_k(Δ(P)) = (k - 1) C(n - d, k)`. For `k = 0` both sides are `-1`. In the definition of stacked
polytopes the vertices of a polytope remain vertices when a simplex is attached; there this
condition is not mentioned. -/
theorem IsStackedPolytope.specialBetti_eq [Fintype (BoundaryVertex P)] (h : IsStackedPolytope d P)
    (hd : 3 ≤ d) (hn : (P.extremePoints ℝ).ncard = n) (k : ℕ) :
    ComplexSums.specialBetti (vertexComplex P) k = ((k : ℤ) - 1) * (n - d).choose k := by
  obtain ⟨V₁, G₁, l, h1, h2, h3, h4⟩ := h.exists_isIteratedConnectedSum_graph hd
  rw [ComplexSums.specialBetti_eq_oneSkeleton]
  exact GraphSums.specialBetti_of_complete h1 h2 h3 (by omega) k

/-- The graph of the boundary complex of a simplicial polytope of dimension at least two is the
graph of the polytope. -/
theorem nonempty_graph_iso_oneSkeleton (hP : IsPolytope P) (hs : IsSimplicial P)
    (hd : 2 ≤ affineDim P) :
    Nonempty (graph P ≃g ComplexSums.oneSkeleton (vertexComplex P)) := by
  classical
  refine ⟨⟨Equiv.subtypeEquivRight fun a =>
    (singleton_mem_boundaryComplex_iff hP (by omega)).symm, fun {v w} => ?_⟩⟩
  rw [ComplexSums.oneSkeleton_adj, graph_adj, PreCx.mem_toCx, Finset.map_insert,
    Finset.map_singleton]
  refine and_congr ?_ ?_
  · exact (Equiv.injective _).ne_iff
  · constructor
    · intro h1
      have h2 := (isFace_convexHull hP hs h1).1
      rwa [Finset.coe_pair, convexHull_pair] at h2
    · intro h1
      refine ⟨Finset.insert_nonempty _ _, ?_, _, h1, fun h2 => ?_, ?_⟩
      · rw [Finset.coe_pair]
        exact insert_subset v.2 (singleton_subset_iff.2 w.2)
      · rw [← h2] at hd
        by_cases h3 : (v : E) = w
        · rw [h3, segment_same, affineDim_singleton] at hd
          omega
        · rw [affineDim_segment h3] at hd
          omega
      · rw [Finset.coe_pair]
        exact insert_subset (left_mem_segment ℝ _ _) (singleton_subset_iff.2
          (right_mem_segment ℝ _ _))

/-- **The special graded Betti numbers of a polygon**: for every polytope `P` of dimension two with
`n` vertices `b_n(Δ(P)) = 0`, and `b_k(Δ(P)) = n (k - 1) / (n - k) · C(n - 2, k)` for `k ≠ n`. -/
theorem specialBetti_of_affineDim_eq_two [Fintype (BoundaryVertex P)] (hP : IsPolytope P)
    (hd : affineDim P = 2) (hn : (P.extremePoints ℝ).ncard = n) (k : ℕ) :
    (ComplexSums.specialBetti (vertexComplex P) k : ℚ) =
      if k = n then 0 else n * ((k : ℚ) - 1) / (n - k) * (n - 2).choose k := by
  obtain ⟨h3, ⟨e⟩⟩ := nonempty_graph_iso_cycleGraph hP hd
  obtain ⟨e'⟩ := nonempty_graph_iso_oneSkeleton hP (isSimplicial_of_affineDim_le_two hP hd.le) hd.ge
  rw [ComplexSums.specialBetti_eq_oneSkeleton]
  subst hn
  exact GraphSums.specialBetti_of_iso_cycleGraph h3 (e.trans e') k

/-- **The special graded Betti numbers of a stacked polytope of dimension two**: Theorem 3.9 of
arXiv:0902.2444, the case `d = 2`. For a stacked polytope `P` of dimension two with `n` vertices
`b_n(Δ(P)) = 0`, and `b_k(Δ(P)) = n (k - 1) / (n - k) · C(n - 2, k)` for `k ≠ n`. -/
theorem IsStackedPolytope.specialBetti_eq_of_two [Fintype (BoundaryVertex P)]
    (h : IsStackedPolytope 2 P) (hn : (P.extremePoints ℝ).ncard = n) (k : ℕ) :
    (ComplexSums.specialBetti (vertexComplex P) k : ℚ) =
      if k = n then 0 else n * ((k : ℚ) - 1) / (n - k) * (n - 2).choose k :=
  specialBetti_of_affineDim_eq_two h.isPolytope h.affineDim_eq hn k

/-- **The Betti numbers `β_{k-1,k}` of a stacked polytope** (N. Terai, T. Hibi, 1997; Theorem 3.9
and formula (3) of arXiv:0902.2444). Let `P` be a stacked polytope of dimension `d ≥ 3` with `n`
vertices. For every field `F` and every `k ≥ 1` the graded Betti number `β_{k-1,k}` of the face ring
`F[Δ(P)]` is `(k - 1) C(n - d, k)`. The Betti number is the dimension of the part of degree `k` of
`Tor_{k-1}(F[Δ(P)], F)`, computed by the Koszul complex, that is, the number of the generators of
degree `k` in step `k - 1` of a minimal free resolution. -/
theorem IsStackedPolytope.gradedBettiNumber_eq [Fintype (BoundaryVertex P)]
    [LinearOrder (BoundaryVertex P)] (F : Type*) [Field F] (h : IsStackedPolytope d P) (hd : 3 ≤ d)
    (hn : (P.extremePoints ℝ).ncard = n) {k : ℕ} (hk : 1 ≤ k) :
    gradedBettiNumber (ringQuotPiece (stanleyReisnerIdeal F
      (vertexComplex P).toPreAbstractSimplicialComplex.faceIdeal)) (k - 1) k =
        (k - 1) * (n - d).choose k := by
  have h1 := gradedBettiNumber_eq_specialBetti F (vertexComplex P) hk
  rw [h.specialBetti_eq hd hn] at h1
  zify [hk]
  exact h1

/-- **The Betti numbers `β_{k-1,k}` of a stacked polytope of dimension two** (Theorem 3.9 of
arXiv:0902.2444). Let `P` be a stacked polytope of dimension two with `n` vertices. For every field
`F` and every `k ≥ 1` the graded Betti number `β_{k-1,k}` of the face ring `F[Δ(P)]` is
`n (k - 1) / (n - k) · C(n - 2, k)` for `k ≠ n`, and it is `0` for `k = n`. -/
theorem IsStackedPolytope.gradedBettiNumber_eq_of_two [Fintype (BoundaryVertex P)]
    [LinearOrder (BoundaryVertex P)] (F : Type*) [Field F] (h : IsStackedPolytope 2 P)
    (hn : (P.extremePoints ℝ).ncard = n) {k : ℕ} (hk : 1 ≤ k) :
    (gradedBettiNumber (ringQuotPiece (stanleyReisnerIdeal F
      (vertexComplex P).toPreAbstractSimplicialComplex.faceIdeal)) (k - 1) k : ℚ) =
        if k = n then 0 else n * ((k : ℚ) - 1) / (n - k) * (n - 2).choose k := by
  rw [← h.specialBetti_eq_of_two hn, ← gradedBettiNumber_eq_specialBetti F (vertexComplex P) hk,
    Int.cast_natCast]

end TopComb.Polytopes

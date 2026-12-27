module

public import TopComb.Polytopes.FacetCycles
public import TopComb.Polytopes.SteinitzTheorem

/-!
# The graph of a polytope of dimension three determines its combinatorial type

* `TopComb.Polytopes.exists_sum_facets_eq`: a set of edges of a polytope of dimension three that
  contains an even number of edges at every vertex is a sum of boundaries of facets modulo two.
* `TopComb.Polytopes.mem_facetVertexSets_iff_isNonseparatingInducedCycle`: **the vertex sets of the
  facets of a polytope of dimension three are the chordless cycles that do not separate the graph**.
* `TopComb.Polytopes.nonempty_orderIso_iff_nonempty_graph_iso`: **two polytopes of dimension three
  are combinatorially equivalent if and only if their graphs are isomorphic**. Every isomorphism of
  the graphs extends to the face lattices
  (`TopComb.Polytopes.exists_orderIso_of_affineDim_eq_three`).
* `TopComb.Polytopes.exists_integral_of_affineDim_eq_three`: **every polytope of dimension three is
  combinatorially equivalent to a polytope in `ℝ^3` whose vertices have integral coordinates**.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932), 150–168.
* G. M. Ziegler, *Lectures on Polytopes*, Sections 4.1 and 4.4.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {P F K : Set E} {Q : Set E'}

private theorem sum_eq_zero_of_ncard_eq_two {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    (h : {i | p i}.ncard = 2) : ∑ i, (if p i then (1 : ZMod 2) else 0) = 0 := by
  rw [Finset.sum_boole, ← ncard_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  rw [h]
  rfl

/-- **Cycles are sums of boundaries.** Let `x` be a function on the edges of a polytope of dimension
three with values in the field with two elements, such that the sum of the values at the edges with
a common vertex is zero. Then there is a function `y` on the facets such that the value of `x` at
an edge is the sum of the values of `y` at the two facets that contain the edge. -/
theorem exists_sum_facets_eq (hP : IsPolytope P) (hd : affineDim P = 3) (x : Set E → ZMod 2)
    [Fintype (P.extremePoints ℝ)]
    (hx : ∀ v : P.extremePoints ℝ,
      ∑ w, (open Classical in if (graph P).Adj v w then x (segment ℝ (v : E) w) else 0) = 0) :
    ∃ y : Set E → ZMod 2, ∀ K F G, IsEdge P K → IsFacet P F → IsFacet P G → F ≠ G → K ⊆ F →
      K ⊆ G → y F + y G = x K := by
  classical
  have hrank {K : Set E} (hK : IsEdge P K) : faceRank K + 2 = faceRank P := by
    rw [faceRank_of_nonempty hK.2.1, faceRank_of_nonempty (hK.2.1.mono hK.1.subset), hK.2.2, hd]
  have : Finite {e : Set E // IsEdge P e} :=
    (hP.finite_faces.subset (t := {e | IsEdge P e}) fun _ h => h.1).to_subtype
  have : Finite {F : Set E // IsFacet P F} := (finite_facets hP).to_subtype
  have := Fintype.ofFinite {e : Set E // IsEdge P e}
  have := Fintype.ofFinite {F : Set E // IsFacet P F}
  let M : Matrix (P.extremePoints ℝ) {e : Set E // IsEdge P e} (ZMod 2) :=
    fun v e => if (v : E) ∈ e.1 then 1 else 0
  let N : Matrix {e : Set E // IsEdge P e} {F : Set E // IsFacet P F} (ZMod 2) :=
    fun e F => if e.1 ⊆ F.1 then 1 else 0
  have hN {f : {F : Set E // IsFacet P F} → ZMod 2} {K F G} (hK : IsEdge P K) (hF : IsFacet P F)
      (hG : IsFacet P G) (hFG : F ≠ G) (hKF : K ⊆ F) (hKG : K ⊆ G) :
      N.mulVec f ⟨K, hK⟩ = f ⟨F, hF⟩ + f ⟨G, hG⟩ := by
    change ∑ H : {F : Set E // IsFacet P F}, (if K ⊆ H.1 then 1 else 0) * f H = _
    rw [Finset.sum_eq_add ⟨F, hF⟩ ⟨G, hG⟩ (fun h => hFG (congrArg Subtype.val h))]
    · rw [ite_eq_left hKF, ite_eq_left hKG, one_mul, one_mul]
    · rintro ⟨H, hH⟩ - ⟨h1, h2⟩
      rw [ite_eq_right, zero_mul]
      intro hKH
      rcases facet_eq_or_eq_of_ridge hP hK.1 (hrank hK) hF hG hH hFG hKF hKG hKH with h | h
      · exact h1 (Subtype.ext h)
      · exact h2 (Subtype.ext h)
    · exact fun h => (h (Finset.mem_univ _)).elim
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hMx : M.mulVec (fun e => x e.1) = 0 := by
    ext v
    rw [Pi.zero_apply, ← hx v, ← sum_edges_eq_sum_neighbors hP v x]
    exact Finset.sum_congr rfl fun e _ => by simp [M]
  have hMN : M * N = 0 := by
    ext v F
    rw [Matrix.zero_apply, Matrix.mul_apply]
    have h1 : ∑ e, M v e * N e F = ∑ e : {e : Set E // IsEdge P e},
        if (v : E) ∈ e.1 then (if e.1 ⊆ F.1 then (1 : ZMod 2) else 0) else 0 :=
      Finset.sum_congr rfl fun e _ => by simp only [M, N, ite_mul, one_mul, zero_mul]
    rw [h1, sum_edges_eq_sum_neighbors hP v fun e => if e ⊆ F.1 then (1 : ZMod 2) else 0]
    by_cases hv : (v : E) ∈ F.1
    · have h2 := (ncard_neighborSet_inter_of_isFace hP F.2.1 hv).trans
        (ncard_neighbors_of_affineDim_eq_two (hP.of_isFace F.2.1) (by have := F.2.2.2.2; omega)
          ((mem_extremePoints_face F.2.1).2 ⟨v.2, hv⟩))
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (sum_eq_zero_of_ncard_eq_two h2)
      by_cases hw : (graph P).Adj v w
      · rw [ite_eq_left hw]
        refine if_congr ⟨fun h => ⟨hw, h (right_mem_segment ℝ _ _)⟩, fun h => ?_⟩ rfl rfl
        exact (F.2.1.convex hP.convex).segment_subset hv h.2
      · rw [ite_eq_right hw, ite_eq_right fun h => hw h.1]
    · refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with h2 h3
      · exact (hv (h3 (left_mem_segment ℝ _ _))).elim
      · rfl
      · rfl
  have hM : ∀ f, M.transpose.mulVec f = 0 → ∀ v w, f v = f w := by
    intro f hf
    have hadj (v w : P.extremePoints ℝ) (h : (graph P).Adj v w) : f v = f w := by
      have h1 := congrFun hf ⟨segment ℝ (v : E) w, isEdge_segment (graph_adj_iff_mem_neighbors.1 h)⟩
      change ∑ u : P.extremePoints ℝ,
        (if (u : E) ∈ segment ℝ (v : E) w then 1 else 0) * f u = 0 at h1
      rw [Finset.sum_eq_add v w h.1 (fun u _ hu => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left (left_mem_segment ℝ _ _),
        ite_eq_left (right_mem_segment ℝ _ _), one_mul, one_mul] at h1
      · exact CharTwo.add_eq_zero.1 h1
      · rw [ite_eq_right, zero_mul]
        intro h2
        have h3 := (mem_extremePoints_face h.2).2 ⟨u.2, h2⟩
        rw [extremePoints_segment_eq] at h3
        exact h3.elim (fun h => hu.1 (Subtype.ext h)) fun h => hu.2 (Subtype.ext h)
    intro v w
    obtain ⟨p⟩ := preconnected_graph hP v w
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  have hN' : ∀ f, N.mulVec f = 0 → ∀ F G, f F = f G := by
    intro f hf F G
    obtain ⟨p⟩ := ((isVertexConnected_facetGraph hP hd).connected (by decide)).preconnected F G
    induction p with
    | nil => rfl
    | @cons F H G h _ ih =>
      refine Eq.trans ?_ ih
      have h1 := (facetGraph_adj_iff_affineDim_eq_one hd).1 h
      have hK : IsEdge P (F.1 ∩ H.1) := by
        refine ⟨F.2.1.inter H.2.1, ?_, h1.2⟩
        rw [nonempty_iff_ne_empty]
        intro h2
        rw [h2, affineDim_empty] at h1
        exact absurd h1.2 (by decide)
      have h2 := hN (f := f) hK F.2 H.2 (fun h => h1.1 (Subtype.ext h)) inter_subset_left
        inter_subset_right
      rw [hf] at h2
      exact CharTwo.add_eq_zero.1 h2.symm
  have hc : Fintype.card {e : Set E // IsEdge P e} + 2 ≤
      Fintype.card (P.extremePoints ℝ) + Fintype.card {F : Set E // IsFacet P F} := by
    have h := ncard_facets_add_ncard_extremePoints hP hd
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card {e | IsEdge P e} + 2 ≤ _ + Nat.card {F | IsFacet P F}
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    omega
  obtain ⟨y, hy⟩ := exists_mulVec_eq_of_card M N hMN hM hN' hc hMx
  refine ⟨fun F => if h : IsFacet P F then y ⟨F, h⟩ else 0, fun K F G hK hF hG hFG hKF hKG => ?_⟩
  simp only [hF, hG, dite_true]
  rw [← hN hK hF hG hFG hKF hKG, hy]

/-- **Whitney's theorem for polytopes of dimension three** (H. Whitney, 1932; G. M. Ziegler,
*Lectures on Polytopes*, Section 4.1): the vertex sets of the facets are the chordless cycles that
do not separate the graph. -/
theorem mem_facetVertexSets_iff_isNonseparatingInducedCycle (hP : IsPolytope P)
    (hd : affineDim P = 3) {S : Set (P.extremePoints ℝ)} :
    S ∈ facetVertexSets P ↔ IsNonseparatingInducedCycle (graph P) S := by
  classical
  refine ⟨?_, fun hS => ?_⟩
  · rintro ⟨F, hF, rfl⟩
    exact isNonseparatingInducedCycle_of_isFacet hP hd hF
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have := Fintype.ofFinite (P.extremePoints ℝ)
  obtain ⟨h1, h2, h3⟩ := isNonseparatingInducedCycle_iff.1 hS
  -- it is enough to find a facet with all vertices in `S`
  by_cases hF : ∃ F, IsFacet P F ∧ (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) ⊆ S
  · obtain ⟨F, hF, hFS⟩ := hF
    obtain ⟨v, hv, hvF⟩ := exists_extremePoint_mem hP hF.1 hF.2.1
    exact ⟨F, hF, (hS.eq_of_subset hFS ⟨⟨v, hv⟩, hvF⟩ fun w hw =>
      ((isNonseparatingInducedCycle_iff.1 (isNonseparatingInducedCycle_of_isFacet hP hd hF)).2.1
        w hw).ge).symm⟩
  push Not at hF
  exfalso
  -- the cycle as a sum of boundaries of facets modulo two
  let x : Set E → ZMod 2 := fun K => if ∀ v : P.extremePoints ℝ, (v : E) ∈ K → v ∈ S then 1 else 0
  have hxseg {v w : P.extremePoints ℝ} (h : (graph P).Adj v w) :
      x (segment ℝ (v : E) w) = if v ∈ S ∧ w ∈ S then 1 else 0 := by
    refine if_congr ⟨fun h' => ⟨h' v (left_mem_segment ℝ _ _), h' w (right_mem_segment ℝ _ _)⟩,
      fun h' u hu => ?_⟩ rfl rfl
    have h3 := (mem_extremePoints_face h.2).2 ⟨u.2, hu⟩
    rw [extremePoints_segment_eq] at h3
    rcases h3 with h3 | h3
    · exact Subtype.ext h3 ▸ h'.1
    · exact Subtype.ext h3 ▸ h'.2
  obtain ⟨y, hy⟩ := exists_sum_facets_eq hP hd x fun v => by
    by_cases hv : v ∈ S
    · refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (sum_eq_zero_of_ncard_eq_two (h2 v hv))
      by_cases hw : (graph P).Adj v w
      · rw [ite_eq_left hw, hxseg hw]
        exact if_congr ⟨fun h => ⟨hw, h.2⟩, fun h => ⟨hv, h.2⟩⟩ rfl rfl
      · rw [ite_eq_right hw, ite_eq_right fun h => hw h.1]
    · refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with h
      · rw [hxseg h, ite_eq_right fun h => hv h.1]
      · rfl
  -- the values at the facets with a common vertex outside of `S` are equal
  have hvertex {v : P.extremePoints ℝ} (hv : v ∉ S) {F G : Set E} (hF : IsFacet P F)
      (hG : IsFacet P G) (hvF : (v : E) ∈ F) (hvG : (v : E) ∈ G) : y F = y G := by
    obtain ⟨p⟩ := reachable_facets hP (by omega) (isFace_vertex hP v) (F := ⟨F, hF⟩)
      (G := ⟨G, hG⟩) (singleton_subset_iff.2 hvF) (singleton_subset_iff.2 hvG)
    have key {F G : {H : {F : Set E // IsFacet P F} | {(v : E)} ⊆ H.1}}
        (p : ((facetGraph P).induce _).Walk F G) : y F.1.1 = y G.1.1 := by
      induction p with
      | nil => rfl
      | @cons F H G h _ ih =>
        refine Eq.trans ?_ ih
        have h1 := (facetGraph_adj_iff_affineDim_eq_one hd).1 h
        have hvK : (v : E) ∈ F.1.1 ∩ H.1.1 := ⟨F.2 rfl, H.2 rfl⟩
        have h2 := hy _ _ _ ⟨F.1.2.1.inter H.1.2.1, ⟨v, hvK⟩, h1.2⟩ F.1.2 H.1.2
          (fun h => h1.1 (Subtype.ext h)) inter_subset_left inter_subset_right
        rw [show x (F.1.1 ∩ H.1.1) = 0 from ite_eq_right fun h => hv (h v hvK)] at h2
        exact CharTwo.add_eq_zero.1 h2
    exact key p
  have hedge {v w : P.extremePoints ℝ} (h : (graph P).Adj v w) := exists_two_facets hP h.2 (by
    rw [faceRank_of_nonempty ⟨_, left_mem_segment ℝ _ _⟩, faceRank_of_nonempty ⟨_, v.2.1⟩, hd,
      affineDim_segment fun h' => h.1 (Subtype.ext h')])
  -- hence the values at all facets are equal
  have hall {F G : Set E} (hF' : IsFacet P F) (hG' : IsFacet P G) : y F = y G := by
    obtain ⟨u, huF, hu⟩ := not_subset.1 (hF F hF')
    obtain ⟨v, hvG, hv⟩ := not_subset.1 (hF G hG')
    obtain ⟨p⟩ := h3 ⟨u, hu⟩ ⟨v, hv⟩
    have key {u v : (Sᶜ : Set (P.extremePoints ℝ))} (p : ((graph P).induce Sᶜ).Walk u v) :
        ∀ F G, IsFacet P F → IsFacet P G → (u.1 : E) ∈ F → (v.1 : E) ∈ G → y F = y G := by
      induction p with
      | @nil u => exact fun F G hF hG huF huG => hvertex u.2 hF hG huF huG
      | @cons u w v h _ ih =>
        intro F G hF hG huF hvG
        obtain ⟨H, -, hH, -, -, hKH, -, -⟩ := hedge h
        exact (hvertex u.2 hF hH huF (hKH (left_mem_segment ℝ _ _))).trans
          (ih H G hH hG (hKH (right_mem_segment ℝ _ _)) hvG)
    exact key p F G hF' hG' huF hvG
  -- a contradiction at an edge of the cycle
  obtain ⟨s, hs⟩ := h1.nonempty
  obtain ⟨t, ht⟩ : ((graph P).neighborSet s ∩ S).Nonempty := by
    refine nonempty_of_ncard_ne_zero ?_
    rw [h2 s hs]
    decide
  obtain ⟨F, G, hF', hG', hFG, hKF, hKG, -⟩ := hedge ht.1
  have h4 := hy _ F G (isEdge_segment (graph_adj_iff_mem_neighbors.1 ht.1)) hF' hG' hFG hKF hKG
  rw [hxseg ht.1, ite_eq_left ⟨hs, ht.2⟩, hall hF' hG', CharTwo.add_self_eq_zero] at h4
  exact zero_ne_one h4

/-- **An isomorphism of the graphs of two polytopes of dimension three extends to an isomorphism of
the face lattices** (G. M. Ziegler, *Lectures on Polytopes*, Section 4.1). -/
theorem exists_orderIso_of_affineDim_eq_three (hP : IsPolytope P) (hd : affineDim P = 3)
    (hQ : IsPolytope Q) (hd' : affineDim Q = 3) (σ : graph P ≃g graph Q) :
    ∃ e : FaceLattice P ≃o FaceLattice Q, ∀ (F : FaceLattice P) (v : P.extremePoints ℝ),
      ((σ v : E') ∈ (e F).1 ↔ (v : E) ∈ F.1) := by
  refine exists_orderIso_of_vertexEquiv hP hQ σ.toEquiv
    (faceVertexSets_iff_of_facetVertexSets hP hQ σ.toEquiv fun S => ?_)
  rw [mem_facetVertexSets_iff_isNonseparatingInducedCycle hP hd,
    mem_facetVertexSets_iff_isNonseparatingInducedCycle hQ hd']
  exact (isNonseparatingInducedCycle_image_iff σ).symm

/-- **The graph determines the combinatorial type**: two polytopes of dimension three are
combinatorially equivalent if and only if their graphs are isomorphic. -/
theorem nonempty_orderIso_iff_nonempty_graph_iso (hP : IsPolytope P) (hd : affineDim P = 3)
    (hQ : IsPolytope Q) (hd' : affineDim Q = 3) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔ Nonempty (graph P ≃g graph Q) :=
  ⟨fun ⟨e⟩ => ⟨(exists_graphIso hP hQ e).choose⟩,
    fun ⟨σ⟩ => ⟨(exists_orderIso_of_affineDim_eq_three hP hd hQ hd' σ).choose⟩⟩

/-- **Rational polytopes of dimension three** (G. M. Ziegler, *Lectures on Polytopes*, Corollary
4.8): every polytope of dimension three is combinatorially equivalent to a polytope in `ℝ^3` whose
vertices have integral coordinates. -/
theorem exists_integral_of_affineDim_eq_three (hP : IsPolytope P) (hd : affineDim P = 3) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  obtain ⟨_, h1, h2⟩ := isPlanarGraph_of_graph_iso hP hd SimpleGraph.Iso.refl
  obtain ⟨R, hR, hRd, hr, ⟨σ⟩⟩ := exists_graph_iso_of_isPlanarGraph h1 h2
  obtain ⟨e, -⟩ := exists_orderIso_of_affineDim_eq_three hP hd hR hRd σ
  obtain ⟨Q, hQ, hQi, ⟨e'⟩⟩ := exists_integral_of_rational hR hr
  exact ⟨Q, hQ, hQi, ⟨e.trans e'⟩⟩

end TopComb.Polytopes

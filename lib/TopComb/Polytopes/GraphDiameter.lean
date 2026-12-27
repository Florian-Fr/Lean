module

public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.SimpleVertices
public import TopComb.Polytopes.VertexFacetIncidence
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Diameters of the graphs of polytopes

The diameter of the graph of a polytope, its largest value `maxDiam d n` for polytopes of dimension
`d` with at most `n` facets, and the bounds that come from common facets of two vertices.

* `TopComb.Polytopes.dist_graph_le_of_isFace`: distances in the graph of a face are at least as
  large as in the graph of the polytope.
* `TopComb.Polytopes.exists_graphIso`: an isomorphism of face lattices induces an isomorphism of the
  graphs; `TopComb.Polytopes.diam_graph_eq_of_orderIso`.
* `TopComb.Polytopes.exists_isFacet_mem_mem`: **two vertices of a polytope of dimension `d` with
  fewer than `2 d` facets have a common facet**.
* `TopComb.Polytopes.exists_eq_inter_of_isFacet_face`,
  `TopComb.Polytopes.ncard_facets_lt_of_isFacet`: the
  facets of a facet are intersections with other facets, and a facet has fewer facets than the
  polytope.
* `TopComb.Polytopes.maxDiam`: the largest diameter; `TopComb.Polytopes.diam_graph_le_maxDiam`: it
  is a bound for all polytopes in all spaces.
* `TopComb.Polytopes.maxDiam_le_maxDiam_sub_one`, `TopComb.Polytopes.maxDiam_le_maxDiam_two_mul`:
  for `n < 2 d` one has `maxDiam d n ≤ maxDiam (d - 1) (n - 1)`, and hence
  `maxDiam d n ≤ maxDiam (n - d) (2 (n - d))`.

## References

* V. Klee, D. W. Walkup, *The d-step conjecture for polyhedra of dimension d < 6*, Acta Math. 117
  (1967), 53–78.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.3.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P F H : Set E} {Q : Set E'}

/-! ### Distances and faces -/

/-- The graph of a polytope is preconnected; the empty polytope is included. -/
theorem preconnected_graph (hP : IsPolytope P) : (graph P).Preconnected := fun u v =>
  (connected_graph hP ⟨u, u.2.1⟩).preconnected u v

/-- The diameter of the graph is a bound for all distances. -/
theorem dist_graph_le_diam (hP : IsPolytope P) (u v : P.extremePoints ℝ) :
    (graph P).dist u v ≤ (graph P).diam := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have : Nonempty (P.extremePoints ℝ) := ⟨u⟩
  exact SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.1 (connected_graph hP ⟨u, u.2.1⟩))

/-- The diameter of the graph is the smallest bound for all distances. -/
theorem diam_graph_le_iff (hP : IsPolytope P) {k : ℕ} :
    (graph P).diam ≤ k ↔ ∀ u v, (graph P).dist u v ≤ k := by
  refine ⟨fun h u v => (dist_graph_le_diam hP u v).trans h, fun h => ?_⟩
  cases isEmpty_or_nonempty (P.extremePoints ℝ) with
  | inl h' =>
    rw [SimpleGraph.diam_eq_zero.2 (Or.inr inferInstance)]
    exact Nat.zero_le k
  | inr h' =>
    obtain ⟨u, v, huv⟩ := (graph P).exists_dist_eq_diam
    exact huv ▸ h u v

/-- The inclusion of a face as a homomorphism of graphs. -/
def graphFaceHom (hP : IsPolytope P) (hF : IsFace P F) : graph F →g graph P where
  toFun v := ⟨v, ((mem_extremePoints_face hF).1 v.2).1⟩
  map_rel' {u v} h := ⟨fun huv => h.1 <| Subtype.ext <| by
    simpa using congrArg Subtype.val huv, hF.trans hP h.2⟩

/-- **Distances in a face**: the distance of two vertices of a face in the graph of the polytope is
at most their distance in the graph of the face. -/
theorem dist_graph_le_of_isFace (hP : IsPolytope P) (hF : IsFace P F) {u v : P.extremePoints ℝ}
    (hu : (u : E) ∈ F) (hv : (v : E) ∈ F) :
    (graph P).dist u v ≤ (graph F).dist ⟨u, (mem_extremePoints_face hF).2 ⟨u.2, hu⟩⟩
      ⟨v, (mem_extremePoints_face hF).2 ⟨v.2, hv⟩⟩ := by
  obtain ⟨p, hp⟩ := (preconnected_graph (hP.of_isFace hF)
    ⟨u, (mem_extremePoints_face hF).2 ⟨u.2, hu⟩⟩
    ⟨v, (mem_extremePoints_face hF).2 ⟨v.2, hv⟩⟩).exists_walk_length_eq_dist
  have h : (graph P).dist u v ≤ (p.map (graphFaceHom hP hF)).length :=
    SimpleGraph.dist_le (p.map (graphFaceHom hP hF))
  rwa [SimpleGraph.Walk.length_map, hp] at h

omit [FiniteDimensional ℝ E] in
/-- Two vertices are adjacent if and only if they are different and they are the vertices of a
face. -/
theorem graph_adj_iff_exists_face (hP : IsPolytope P) {u v : P.extremePoints ℝ} :
    (graph P).Adj u v ↔ u ≠ v ∧ ∃ F : FaceLattice P, ∀ w : P.extremePoints ℝ,
      (w : E) ∈ F.1 ↔ w = u ∨ w = v := by
  rw [graph_adj]
  refine and_congr_right fun _ => ⟨fun h => ⟨⟨_, h⟩, fun w => ⟨fun hw => ?_, ?_⟩⟩, ?_⟩
  · have hw' : (w : E) ∈ (segment ℝ (u : E) v).extremePoints ℝ :=
      h.extremePoints_eq ▸ ⟨w.2, hw⟩
    rw [← convexHull_pair] at hw'
    exact (extremePoints_convexHull_subset hw').imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  · rintro ⟨F, hF⟩
    have h : F.1 = segment ℝ (u : E) v := by
      rw [F.2.eq_convexHull_extremePoints hP, ← convexHull_pair]
      congr 1
      ext w
      constructor
      · rintro ⟨hw, hwF⟩
        exact ((hF ⟨w, hw⟩).1 hwF).imp (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl | rfl)
        · exact ⟨u.2, (hF u).2 (Or.inl rfl)⟩
        · exact ⟨v.2, (hF v).2 (Or.inr rfl)⟩
    exact h ▸ F.2

/-- **The face lattice determines the graph**: an isomorphism of face lattices induces an
isomorphism of the graphs. -/
theorem exists_graphIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) :
    ∃ σ : graph P ≃g graph Q, ∀ (F : FaceLattice P) (v : P.extremePoints ℝ),
      ((σ v : E') ∈ (e F).1 ↔ (v : E) ∈ F.1) := by
  obtain ⟨σ, hσ⟩ := exists_vertexEquiv hP hQ e
  refine ⟨⟨σ, fun {u v} => ?_⟩, hσ⟩
  rw [graph_adj_iff_exists_face hP, graph_adj_iff_exists_face hQ, σ.injective.ne_iff]
  refine and_congr_right fun _ => ⟨fun ⟨G, hG⟩ => ⟨e.symm G, fun w => ?_⟩, fun ⟨F, hF⟩ =>
    ⟨e F, fun w => ?_⟩⟩
  · rw [← hσ, e.apply_symm_apply, hG, σ.apply_eq_iff_eq, σ.apply_eq_iff_eq]
  · obtain ⟨w, rfl⟩ := σ.surjective w
    rw [hσ, hF, σ.apply_eq_iff_eq, σ.apply_eq_iff_eq]

/-- Isomorphic graphs of polytopes have the same diameter. -/
theorem diam_graph_eq_of_iso (hP : IsPolytope P) (hQ : IsPolytope Q) (σ : graph P ≃g graph Q) :
    (graph P).diam = (graph Q).diam := by
  refine le_antisymm ((diam_graph_le_iff hP).2 fun u v => ?_)
    ((diam_graph_le_iff hQ).2 fun u v => ?_)
  · rw [← SimpleGraph.Iso.dist_eq σ]
    exact dist_graph_le_diam hQ _ _
  · rw [← SimpleGraph.Iso.dist_eq σ.symm]
    exact dist_graph_le_diam hP _ _

/-- Combinatorially equivalent polytopes have graphs of the same diameter. -/
theorem diam_graph_eq_of_orderIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) : (graph P).diam = (graph Q).diam :=
  let ⟨σ, _⟩ := exists_graphIso hP hQ e
  diam_graph_eq_of_iso hP hQ σ

/-- Combinatorially equivalent polytopes have the same number of facets. -/
theorem ncard_facets_eq_of_orderIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) :
    {H | IsFacet P H}.ncard = {H | IsFacet Q H}.ncard := by
  refine ncard_congr (fun H hH => (e ⟨H, hH.1⟩).1)
    (fun H hH => (isFacet_orderIso_iff hP hQ e ⟨H, hH.1⟩).2 hH) (fun H H' hH hH' h => ?_)
    fun K hK => ?_
  · exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · refine ⟨(e.symm ⟨K, hK.1⟩).1, ?_, ?_⟩
    · refine (isFacet_orderIso_iff hP hQ e _).1 ?_
      rw [e.apply_symm_apply]
      exact hK
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨K, hK.1⟩)

/-! ### Facets at a vertex -/

/-- **Two vertices with a common facet**: if a polytope of dimension `d` has fewer than `2 d`
facets, then any two vertices lie on a common facet. -/
theorem exists_isFacet_mem_mem (hP : IsPolytope P)
    (hn : {H | IsFacet P H}.ncard < 2 * affineDim P) {u v : E} (hu : u ∈ P.extremePoints ℝ)
    (hv : v ∈ P.extremePoints ℝ) : ∃ H, IsFacet P H ∧ u ∈ H ∧ v ∈ H := by
  by_contra! hcon
  have hfin := finite_facets hP
  have h1 : Disjoint {H | IsFacet P H ∧ u ∈ H} {H | IsFacet P H ∧ v ∈ H} :=
    disjoint_left.2 fun H hH hH' => hcon H hH.1 hH.2 hH'.2
  have h2 := ncard_union_eq h1 (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1)
  have h3 : ({H | IsFacet P H ∧ u ∈ H} ∪ {H | IsFacet P H ∧ v ∈ H}).ncard ≤
      {H | IsFacet P H}.ncard := ncard_le_ncard (by rintro H (h | h) <;> exact h.1) hfin
  have h4 := affineDim_le_ncard_facets_vertex hP hu
  have h5 := affineDim_le_ncard_facets_vertex hP hv
  omega

/-! ### Facets of a facet -/

/-- **The facets of a face** `F` are intersections of `F` with facets that do not contain `F`. -/
theorem exists_eq_inter_of_isFacet_face (hP : IsPolytope P) (hF : IsFace P F) {K : Set E}
    (hK : IsFacet F K) : ∃ H, IsFacet P H ∧ ¬F ⊆ H ∧ K = F ∩ H := by
  obtain ⟨x, hxF, hxK⟩ : ∃ x ∈ F, x ∉ K := by
    by_contra! h
    exact hK.2.2.1 (Subset.antisymm hK.1.subset h)
  obtain ⟨H, hH, hKH, hxH⟩ :=
    exists_isFacet_notMem hP (hF.trans hP hK.1) hK.2.1 (hF.subset hxF) hxK
  have hFH : IsFace F (F ∩ H) := isFace_of_subset (hF.inter hH.1) hF inter_subset_left
  refine ⟨H, hH, fun h => hxH (h hxF), ?_⟩
  exact hK.eq_of_subset (hP.of_isFace hF) hFH
    (fun h => hxH (h.ge hxF).2) (subset_inter hK.1.subset hKH)

/-- **A facet has fewer facets than the polytope.** -/
theorem ncard_facets_lt_of_isFacet (hP : IsPolytope P) (hF : IsFacet P F) :
    {K | IsFacet F K}.ncard < {H | IsFacet P H}.ncard := by
  have hfin := finite_facets hP
  choose! f hf hfF hfeq using fun K (hK : IsFacet F K) =>
    exists_eq_inter_of_isFacet_face hP hF.1 hK
  have hinj : InjOn f {K | IsFacet F K} := fun K hK K' hK' h => by
    rw [hfeq K hK, hfeq K' hK', h]
  rw [← hinj.ncard_image]
  refine ncard_lt_ncard ⟨?_, fun h => ?_⟩ hfin
  · rintro _ ⟨K, hK, rfl⟩
    exact hf K hK
  · obtain ⟨K, hK, hKF⟩ := h hF
    exact hfF K hK hKF.ge

/-! ### The largest diameter -/

/-- A polytope with `n` facets has at most `2 ^ n` vertices. -/
theorem ncard_extremePoints_le_two_pow (hP : IsPolytope P) :
    (P.extremePoints ℝ).ncard ≤ 2 ^ {H | IsFacet P H}.ncard := by
  have hfin := finite_facets hP
  rw [← ncard_powerset _ hfin]
  refine ncard_le_ncard_of_injOn (fun v => {H | IsFacet P H ∧ v ∈ H}) (fun v _ => fun H hH => hH.1)
    (fun v hv w hw h => ?_) hfin.finite_subsets
  have h' : {H | IsFacet P H ∧ v ∈ H} = {H | IsFacet P H ∧ w ∈ H} := h
  have := singleton_eq_inter_facets hP hv
  rw [h', ← singleton_eq_inter_facets hP hw] at this
  exact singleton_injective this

/-- A bound for the diameter in terms of the number of facets. -/
theorem diam_graph_le_two_pow (hP : IsPolytope P) :
    (graph P).diam ≤ 2 ^ {H | IsFacet P H}.ncard := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  refine (diam_graph_le_iff hP).2 fun u v => ?_
  obtain ⟨p, hp, hpl⟩ := (preconnected_graph hP u v).exists_path_of_dist
  have h := hp.length_lt_natCard
  rw [Nat.card_coe_set_eq] at h
  exact hpl ▸ (h.le.trans (ncard_extremePoints_le_two_pow hP))

/-- The diameters of the graphs of the polytopes of dimension `d` in `ℝ^d` with at most `n`
facets. -/
def polytopeDiameters (d n : ℕ) : Set ℕ :=
  {k | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ affineDim P = d ∧
    {H | IsFacet P H}.ncard ≤ n ∧ (graph P).diam = k}

/-- **The largest diameter** `Δ(d, n)` of the graph of a polytope of dimension `d` with at most `n`
facets. The value is `0` if there is no such polytope. -/
noncomputable def maxDiam (d n : ℕ) : ℕ := sSup (polytopeDiameters d n)

theorem bddAbove_polytopeDiameters (d n : ℕ) : BddAbove (polytopeDiameters d n) := by
  refine ⟨2 ^ n, ?_⟩
  rintro _ ⟨P, hP, -, hn, rfl⟩
  exact (diam_graph_le_two_pow hP).trans (Nat.pow_le_pow_right two_pos hn)

/-- **`maxDiam d n` is a bound for all polytopes** of dimension `d` with at most `n` facets, in
every space. -/
theorem diam_graph_le_maxDiam (hP : IsPolytope P) {n : ℕ} (hn : {H | IsFacet P H}.ncard ≤ n) :
    (graph P).diam ≤ maxDiam (affineDim P) n := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ((diam_graph_le_iff hP (k := 0)).2 fun u => absurd u.2.1 (notMem_empty _)).trans
      (Nat.zero_le _)
  · obtain ⟨Q, hQ, -, -, ⟨e⟩⟩ := exists_centered hP hne
    refine le_csSup (bddAbove_polytopeDiameters _ n) ⟨Q, hQ, ?_, ?_, ?_⟩
    · exact (affineDim_eq_of_orderIso hP hQ e).symm
    · rwa [← ncard_facets_eq_of_orderIso hP hQ e]
    · exact (diam_graph_eq_of_orderIso hP hQ e).symm

/-- `maxDiam d n` is the smallest bound for the diameters. -/
theorem maxDiam_le_iff {d n k : ℕ} :
    maxDiam d n ≤ k ↔ ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P → affineDim P = d →
      {H | IsFacet P H}.ncard ≤ n → (graph P).diam ≤ k := by
  constructor
  · intro h P hP hd hn
    have h1 := diam_graph_le_maxDiam hP hn
    rw [hd] at h1
    exact h1.trans h
  · intro h
    refine csSup_le' ?_
    rintro _ ⟨P, hP, hd, hn, rfl⟩
    exact h P hP hd hn

/-- The number `maxDiam d n` is the diameter of the graph of a polytope if there is a polytope of
dimension `d` with at most `n` facets. -/
theorem maxDiam_mem {d n : ℕ} (h : (polytopeDiameters d n).Nonempty) :
    maxDiam d n ∈ polytopeDiameters d n :=
  Nat.sSup_mem h (bddAbove_polytopeDiameters d n)

/-- There is a polytope of dimension `d ≥ 1` with at most `n` facets for every `n > d`, for example
a simplex. -/
theorem polytopeDiameters_nonempty {d n : ℕ} (hd : 1 ≤ d) (hn : d < n) :
    (polytopeDiameters d n).Nonempty := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (ι := Fin (d + 1))
    (P := EuclideanSpace ℝ (Fin d)) (by simp)
  let P := convexHull ℝ (range b)
  have hP : IsSimplex P := isSimplex_iff_exists.2 ⟨(finite_range b).toFinset,
    b.ind.range.mono (t := range b) (s := ((finite_range b).toFinset : Set _)) (by simp),
    by rw [Finite.coe_toFinset]⟩
  have hdim : affineDim P = d := by
    have h := (affineSpan_eq_top_iff (convexHull_nonempty_iff.2 (range_nonempty b))).1
      ((affineSpan_convexHull _).trans b.tot)
    rw [h, finrank_euclideanSpace_fin]
  refine ⟨_, P, hP.isPolytope, hdim, ?_, rfl⟩
  rw [(isSimplex_iff_ncard_facets hP.isPolytope (hdim.symm ▸ hd)).1 hP, hdim]
  exact hn

/-- **`maxDiam d n` is the largest diameter**, for `1 ≤ d < n`. -/
theorem isGreatest_maxDiam {d n : ℕ} (hd : 1 ≤ d) (hn : d < n) :
    IsGreatest (polytopeDiameters d n) (maxDiam d n) :=
  ⟨maxDiam_mem (polytopeDiameters_nonempty hd hn),
    fun _ hk => le_csSup (bddAbove_polytopeDiameters d n) hk⟩

/-- The function `maxDiam d` is monotone in the number of facets. -/
theorem maxDiam_mono (d : ℕ) : Monotone (maxDiam d) := fun _ _ hmn =>
  maxDiam_le_iff.2 fun _ hP hd hm =>
    (diam_graph_le_maxDiam hP (hm.trans hmn)).trans_eq (by rw [hd])

/-- **Reduction to a common facet** (V. Klee, D. W. Walkup): for `n < 2 d` the diameter of a
polytope of dimension `d` with at most `n` facets is at most the largest diameter in dimension
`d - 1` with at most `n - 1` facets. -/
theorem maxDiam_le_maxDiam_sub_one {d n : ℕ} (hn : n < 2 * d) :
    maxDiam d n ≤ maxDiam (d - 1) (n - 1) := by
  refine maxDiam_le_iff.2 fun P hP hd hPn => (diam_graph_le_iff hP).2 fun u v => ?_
  obtain ⟨H, hH, hu, hv⟩ := exists_isFacet_mem_mem hP (by omega) u.2 v.2
  have hHP := hP.of_isFace hH.1
  have hdim : affineDim H = d - 1 := by
    have := hH.2.2.2
    omega
  have hlt := ncard_facets_lt_of_isFacet hP hH
  have h := diam_graph_le_maxDiam hHP (n := n - 1) (by omega)
  rw [hdim] at h
  exact ((dist_graph_le_of_isFace hP hH.1 hu hv).trans (dist_graph_le_diam hHP _ _)).trans h

/-- **Reduction to `n = 2 d`** (V. Klee, D. W. Walkup): for `d ≤ n < 2 d` the largest diameter in
dimension `d` with at most `n` facets is at most the one in dimension `n - d` with at most
`2 (n - d)` facets. -/
theorem maxDiam_le_maxDiam_two_mul {d n : ℕ} (hdn : d ≤ n) (hn : n < 2 * d) :
    maxDiam d n ≤ maxDiam (n - d) (2 * (n - d)) := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    refine (maxDiam_le_maxDiam_sub_one hn).trans ?_
    rw [Nat.add_sub_cancel]
    rcases lt_or_ge (n - 1) (2 * d) with h | h
    · refine (ih (by omega) h).trans_eq ?_
      congr 1 <;> omega
    · exact le_of_eq (by congr 1 <;> omega)

end TopComb.Polytopes

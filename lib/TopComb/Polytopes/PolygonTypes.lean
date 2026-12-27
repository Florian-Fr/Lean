module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.Bipyramids
public import TopComb.Polytopes.PolygonDiameters

/-!
# The combinatorial types of polygons

* `TopComb.Polytopes.nonempty_iso_cycleGraph`: a finite connected graph in which all vertices have
  two neighbors is a cycle graph.
* `TopComb.Polytopes.nonempty_graph_iso_cycleGraph`: **the graph of a polytope of dimension two is a
  cycle**; `exists_cyclic_labelling`: the vertices can be labelled by `0, …, n - 1` in such a way
  that the edges join the vertices with consecutive labels modulo `n`.
* `TopComb.Polytopes.nonempty_orderIso_iff_of_affineDim_eq_two`: **two polytopes of dimension two
  are combinatorially equivalent if and only if they have the same number of vertices**.
* `TopComb.Polytopes.regularPolygon n`: the regular polygon with the vertices
  `(cos (2 π k / n), sin (2 π k / n))`; for `3 ≤ n` it has dimension two and `n` vertices.
* `TopComb.Polytopes.nonempty_orderIso_regularPolygon`: **every polytope of dimension two is
  combinatorially equivalent to a regular polygon**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.2.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

/-! ### Cycle graphs -/

section Graphs

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- **A finite connected graph in which every vertex has two neighbors is a cycle graph.** -/
theorem nonempty_iso_cycleGraph (hc : G.Connected) (h : ∀ v, (G.neighborSet v).ncard = 2) :
    3 ≤ Nat.card V ∧ Nonempty (SimpleGraph.cycleGraph (Nat.card V) ≃g G) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v⟩ := hc.nonempty
  have hv : (G.neighborSet v).Nonempty := nonempty_of_ncard_ne_zero (by rw [h v]; norm_num)
  obtain ⟨p, hp, hpv⟩ :=
    SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (G := G) (c := G.connectedComponentMk v) (fun w _ => h w) rfl hv
  have hmem : ∀ w, w ∈ p.support := fun w => by
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hpv, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact hc.preconnected w v
  have hlen : p.length = Nat.card V := by
    have h1 : p.support.tail.toFinset = Finset.univ := by
      ext w
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      rcases p.mem_support_iff.1 (hmem w) with rfl | hw
      · exact p.end_mem_tail_support hp.not_nil
      · exact hw
    have h2 := List.toFinset_card_of_nodup hp.support_nodup
    rw [h1, Finset.card_univ, List.length_tail, SimpleGraph.Walk.length_support,
      Nat.add_sub_cancel] at h2
    rw [← h2, Nat.card_eq_fintype_card]
  have h3 : 3 ≤ Nat.card V := hlen ▸ hp.three_le_length
  refine ⟨h3, ?_⟩
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (G := G) h3).2 ⟨v, p, hp, hlen⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, ?_⟩
    rw [Fintype.card_fin, Nat.card_eq_fintype_card]
  have hdeg : ∀ i, ((SimpleGraph.cycleGraph (Nat.card V)).neighborSet i).ncard = 2 := by
    obtain ⟨m, hm⟩ : ∃ m, Nat.card V = m + 3 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
    rw [hm]
    intro i
    rw [← SimpleGraph.cycleGraph_degree_three_le (v := i), ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  refine ⟨⟨Equiv.ofBijective f hf, fun {i j} => ⟨fun hij => ?_, fun hij => f.toHom.map_adj hij⟩⟩⟩
  have h4 : f '' (SimpleGraph.cycleGraph (Nat.card V)).neighborSet i = G.neighborSet (f i) := by
    refine eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)
    · rintro _ ⟨k, hk, rfl⟩
      exact f.toHom.map_adj hk
    · rw [ncard_image_of_injective _ hf.1, h, hdeg]
  have h5 : f j ∈ G.neighborSet (f i) := hij
  rw [← h4] at h5
  obtain ⟨k, hk, hkj⟩ := h5
  exact f.injective hkj ▸ hk

end Graphs

/-! ### Polygons -/

section Polygons

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P : Set E} {Q : Set E'}

/-- **The graph of a polytope of dimension two is a cycle.** -/
theorem nonempty_graph_iso_cycleGraph (hP : IsPolytope P) (hd : affineDim P = 2) :
    3 ≤ (P.extremePoints ℝ).ncard ∧
      Nonempty (SimpleGraph.cycleGraph (P.extremePoints ℝ).ncard ≃g graph P) := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [affineDim_empty] at hd
    omega
  have h := (isSimple_iff_ncard_neighborSet (P := P)).1 (isSimple_of_affineDim_le_two hP hd.le)
  rw [hd] at h
  rw [← Nat.card_coe_set_eq]
  exact nonempty_iso_cycleGraph (connected_graph hP hne) h

/-- **A cyclic order of the vertices of a polygon**: the vertices have labels `0, …, n - 1` such
that two vertices span an edge if and only if their labels are consecutive modulo `n`. -/
theorem exists_cyclic_labelling (hP : IsPolytope P) (hd : affineDim P = 2) :
    ∃ (m : ℕ) (v : Fin (m + 3) → E), Function.Injective v ∧ range v = P.extremePoints ℝ ∧
      ∀ i j, i ≠ j → (IsFace P (segment ℝ (v i) (v j)) ↔ j = i + 1 ∨ i = j + 1) := by
  obtain ⟨h3, ⟨e⟩⟩ := nonempty_graph_iso_cycleGraph hP hd
  obtain ⟨m, hm⟩ : ∃ m, (P.extremePoints ℝ).ncard = m + 3 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
  rw [hm] at e
  refine ⟨m, fun i => (e i : E), Subtype.val_injective.comp e.injective, ?_, fun i j hij => ?_⟩
  · change range (Subtype.val ∘ e) = _
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  · have h1 : IsFace P (segment ℝ (e i : E) (e j)) ↔ (graph P).Adj (e i) (e j) :=
      ⟨fun h => ⟨fun h' => hij (e.injective h'), h⟩, fun h => h.2⟩
    rw [h1, e.map_adj_iff, SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
      add_comm 1, add_comm 1, or_comm]

/-- The facets of a polygon are its edges. -/
theorem isFacet_iff_exists_adj (hP : IsPolytope P) (hd : affineDim P = 2) {H : Set E} :
    IsFacet P H ↔ ∃ u v : P.extremePoints ℝ, (graph P).Adj u v ∧ H = segment ℝ (u : E) v := by
  constructor
  · intro hH
    have h1 : affineDim H = 1 := by
      have := hH.2.2.2
      omega
    obtain ⟨x, y, hxy, rfl⟩ := exists_eq_segment_of_affineDim_eq_one (hP.of_isFace hH.1) h1
    have h2 : ({x, y} : Set E) ⊆ P.extremePoints ℝ := by
      rw [← extremePoints_segment_eq x y]
      intro w hw
      exact ((mem_extremePoints_face hH.1).1 hw).1
    exact ⟨⟨x, h2 (Or.inl rfl)⟩, ⟨y, h2 (Or.inr rfl)⟩,
      ⟨fun h => hxy (congrArg Subtype.val h), hH.1⟩, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact isFacet_iff_affineDim_add_one.2 ⟨⟨huv.2, ⟨u, left_mem_segment ℝ _ _⟩⟩, by
      rw [affineDim_segment fun h => huv.1 (Subtype.ext h), hd]⟩

/-- The vertex sets of the facets of a polygon are the pairs of adjacent vertices. -/
theorem mem_facetVertexSets_iff_of_affineDim_eq_two (hP : IsPolytope P) (hd : affineDim P = 2)
    {S : Set (P.extremePoints ℝ)} :
    S ∈ facetVertexSets P ↔ ∃ u v, (graph P).Adj u v ∧ S = {u, v} := by
  have key : ∀ u v : P.extremePoints ℝ, IsFace P (segment ℝ (u : E) v) →
      (Subtype.val ⁻¹' segment ℝ (u : E) v : Set (P.extremePoints ℝ)) = {u, v} := by
    intro u v h
    ext w
    have h1 : (w : E) ∈ segment ℝ (u : E) v ↔ (w : E) ∈ (segment ℝ (u : E) v).extremePoints ℝ :=
      ⟨fun h2 => (mem_extremePoints_face h).2 ⟨w.2, h2⟩, fun h2 => h2.1⟩
    rw [mem_preimage, h1, extremePoints_segment_eq]
    simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff]
  constructor
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨u, v, huv, rfl⟩ := (isFacet_iff_exists_adj hP hd).1 hH
    exact ⟨u, v, huv, key u v huv.2⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨_, (isFacet_iff_exists_adj hP hd).2 ⟨u, v, huv, rfl⟩, (key u v huv.2).symm⟩

/-- **Polygons with the same number of vertices are combinatorially equivalent**, and conversely
(G. M. Ziegler, *Lectures on Polytopes*, Example 0.2). -/
theorem nonempty_orderIso_iff_of_affineDim_eq_two (hP : IsPolytope P) (hd : affineDim P = 2)
    (hQ : IsPolytope Q) (hd' : affineDim Q = 2) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔
      (P.extremePoints ℝ).ncard = (Q.extremePoints ℝ).ncard := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨σ, -⟩ := exists_vertexEquiv hP hQ e
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr σ
  · intro h
    obtain ⟨-, ⟨e⟩⟩ := nonempty_graph_iso_cycleGraph hP hd
    obtain ⟨-, ⟨e'⟩⟩ := nonempty_graph_iso_cycleGraph hQ hd'
    rw [h] at e
    let σ : graph P ≃g graph Q := e.symm.trans e'
    refine (nonempty_orderIso_iff_facetVertexSets hP hQ).2 ⟨σ.toEquiv, fun S => ?_⟩
    rw [mem_facetVertexSets_iff_of_affineDim_eq_two hP hd,
      mem_facetVertexSets_iff_of_affineDim_eq_two hQ hd']
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨σ u, σ v, σ.map_adj_iff.2 huv, image_pair _ _ _⟩
    · rintro ⟨u, v, huv, h1⟩
      refine ⟨σ.symm u, σ.symm v, σ.symm.map_adj_iff.2 huv, ?_⟩
      refine σ.injective.image_injective (h1.trans ?_)
      rw [image_pair]
      simp

end Polygons

/-! ### Regular polygons -/

section Regular

/-- The `k`-th vertex of the regular polygon with `n` vertices on the unit circle. -/
noncomputable def regularPolygonVertex (n : ℕ) (k : Fin n) : Fin 2 → ℝ :=
  ![Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]

/-- The **regular polygon** with `n` vertices on the unit circle. -/
noncomputable def regularPolygon (n : ℕ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (range (regularPolygonVertex n))

variable {n : ℕ}

theorem isPolytope_regularPolygon (n : ℕ) : IsPolytope (regularPolygon n) := by
  classical
  exact ⟨Finset.univ.image (regularPolygonVertex n), by
    rw [Finset.coe_image, Finset.coe_univ, image_univ, regularPolygon]⟩

/-- The linear functional that is largest at a given vertex. -/
noncomputable def regularPolygonFunctional (n : ℕ) (k : Fin n) : StrongDual ℝ (Fin 2 → ℝ) :=
  Real.cos (2 * Real.pi * k / n) • ContinuousLinearMap.proj 0 +
    Real.sin (2 * Real.pi * k / n) • ContinuousLinearMap.proj 1

theorem regularPolygonFunctional_vertex (k j : Fin n) :
    regularPolygonFunctional n k (regularPolygonVertex n j) =
      Real.cos (2 * Real.pi * k / n - 2 * Real.pi * j / n) := by
  rw [Real.cos_sub]
  simp [regularPolygonFunctional, regularPolygonVertex]

theorem regularPolygonFunctional_eq_one_iff {k j : Fin n} :
    regularPolygonFunctional n k (regularPolygonVertex n j) = 1 ↔ j = k := by
  rw [regularPolygonFunctional_vertex, Real.cos_eq_one_iff]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (m : ℝ) * n = k - j := by
      have h2 : (m : ℝ) * n * (2 * Real.pi) = (k - j) * (2 * Real.pi) := by
        calc (m : ℝ) * n * (2 * Real.pi) = m * (2 * Real.pi) * n := by ring
          _ = (k - j) * (2 * Real.pi) := by rw [hm]; field_simp
      exact mul_right_cancel₀ (by positivity) h2
    have h2 : m * (n : ℤ) = k - j := by exact_mod_cast h1
    have h3 := k.2
    have h4 := j.2
    have h5 : m = 0 := by
      have h6 : |m * (n : ℤ)| < n := by
        rw [h2, abs_lt]
        constructor <;> omega
      rw [abs_mul, Nat.abs_cast] at h6
      exact Int.abs_lt_one_iff.1 (lt_of_mul_lt_mul_right (by simpa using h6) (Int.natCast_nonneg n))
    rw [h5, zero_mul] at h2
    exact Fin.ext (by omega)
  · rintro rfl
    exact ⟨0, by simp⟩

theorem injective_regularPolygonVertex (n : ℕ) : Function.Injective (regularPolygonVertex n) := by
  intro j k h
  rw [← regularPolygonFunctional_eq_one_iff, h, regularPolygonFunctional_eq_one_iff]

/-- The vertices of the regular polygon. -/
theorem extremePoints_regularPolygon (n : ℕ) :
    (regularPolygon n).extremePoints ℝ = range (regularPolygonVertex n) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨k, rfl⟩
  have hle : ∀ x ∈ range (regularPolygonVertex n), regularPolygonFunctional n k x ≤ 1 := by
    rintro _ ⟨j, rfl⟩
    rw [regularPolygonFunctional_vertex]
    exact Real.cos_le_one _
  have h1 : {x ∈ regularPolygon n | regularPolygonFunctional n k x = 1} =
      {regularPolygonVertex n k} := by
    rw [regularPolygon, sep_convexHull_eq hle]
    have h2 : {x ∈ range (regularPolygonVertex n) | regularPolygonFunctional n k x = 1} =
        {regularPolygonVertex n k} := by
      ext x
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        rw [regularPolygonFunctional_eq_one_iff.1 hj]
        rfl
      · rintro rfl
        exact ⟨mem_range_self k, regularPolygonFunctional_eq_one_iff.2 rfl⟩
    rw [h2, convexHull_singleton]
  have h3 : IsFace (regularPolygon n) {regularPolygonVertex n k} :=
    isFace_iff_exists_functional.2 ⟨_, 1, convexHull_le_of_forall_le hle, h1.symm⟩
  obtain ⟨w, hw, hwv⟩ := exists_extremePoint_mem (isPolytope_regularPolygon n) h3
    (singleton_nonempty _)
  rwa [mem_singleton_iff.1 hwv] at hw

/-- The regular polygon has `n` vertices. -/
theorem ncard_extremePoints_regularPolygon (n : ℕ) :
    ((regularPolygon n).extremePoints ℝ).ncard = n := by
  rw [extremePoints_regularPolygon, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (injective_regularPolygonVertex n), Nat.card_fin]

/-- The regular polygon with at least three vertices has dimension two. -/
theorem affineDim_regularPolygon (hn : 3 ≤ n) : affineDim (regularPolygon n) = 2 := by
  have h1 : affineDim (regularPolygon n) ≤ 2 := by
    rw [affineDim]
    exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le
  by_contra h2
  have h3 := isSimplex_of_affineDim_le_one (isPolytope_regularPolygon n) (by omega)
  rw [isSimplex_iff_ncard_extremePoints (isPolytope_regularPolygon n),
    ncard_extremePoints_regularPolygon] at h3
  have h4 : faceRank (regularPolygon n) ≤ affineDim (regularPolygon n) + 1 := by
    rcases (regularPolygon n).eq_empty_or_nonempty with h | h
    · rw [h, faceRank_empty]
      exact Nat.zero_le _
    · exact (faceRank_of_nonempty h).le
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Every polytope of dimension two is combinatorially equivalent to a regular polygon** (G. M.
Ziegler, *Lectures on Polytopes*, Example 0.2). -/
theorem nonempty_orderIso_regularPolygon (hP : IsPolytope P) (hd : affineDim P = 2) :
    Nonempty (FaceLattice P ≃o FaceLattice (regularPolygon (P.extremePoints ℝ).ncard)) :=
  (nonempty_orderIso_iff_of_affineDim_eq_two hP hd (isPolytope_regularPolygon _)
    (affineDim_regularPolygon (nonempty_graph_iso_cycleGraph hP hd).1)).2
      (ncard_extremePoints_regularPolygon _).symm

end Regular

end TopComb.Polytopes

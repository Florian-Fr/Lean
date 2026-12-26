module

public import TopComb.LengthSpaceLimits.GraphLimits
import Mathlib.Data.Fin.Tuple.Sort
import TopComb.MetricConvergence.Convergence
import TopComb.MetricConvergence.GromovHausdorffDistance

/-!
# Limits of metric graphs with a bounded number of vertices

A Gromov–Hausdorff limit of finite connected metric graphs with at most `N` vertices is a connected
metric graph with at most `N` vertices. It can have infinitely many edges, but only finitely many of
them are longer than a given number `δ > 0`. An example is a bouquet of circles whose lengths tend
to zero.

For the proof, choose for each pair of neighbouring vertices a shortest edge between them; these are
at most `N²` edges, and they determine the distances of the vertices. The other edges are arranged
in the order of decreasing lengths. Since the limit is compact, the number of edges longer than `δ`
is bounded, so the lengths tend to zero uniformly in the sequence of graphs. The limits of the ends
and lengths define the limit graph.

## Main results

* `isometry_map_of_vertexEDist_le`, `correspondenceEGHDist_subgraph_le`: subgraphs with the same
  distances of the vertices that contain all edges longer than `δ`.
* `compactSpace_graphSpace`: metric graphs with finitely many vertices whose lengths tend to zero.
* `exists_isometryEquiv_graphSpace_of_vertices`,
  `exists_isometryEquiv_graphSpace_of_tendsto_of_vertices`: limits of graphs with at most `N`
  vertices.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 7.5.7 (2).
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence TopComb.MetricGraphs
open scoped ENNReal NNReal

universe u

namespace TopComb.LengthSpaceLimits

/-! ### Vertices and points of edges in the metric space of a graph -/

namespace GraphSpace

variable {V E : Type*} {Γ : Multigraph V E} (ℓ : E → ℝ≥0) (h : MetricGraphs.IsConnected Γ)

/-- The point of the space that belongs to a vertex. -/
noncomputable def vertex (v : V) : GraphSpace Γ ℓ h := MetricGraph.vertex Γ ℓ v

/-- The point of the edge `e` with the parameter `t ∈ [0, ℓ e]`. -/
noncomputable def point (e : E) (t : ℝ) : GraphSpace Γ ℓ h := MetricGraph.point Γ ℓ e t

variable {ℓ h}

@[elab_as_elim]
theorem ind {P : GraphSpace Γ ℓ h → Prop} (hV : ∀ v, P (vertex ℓ h v))
    (hE : ∀ e, ∀ t ∈ Icc 0 (ℓ e : ℝ), P (point ℓ h e t)) (x : GraphSpace Γ ℓ h) : P x :=
  MetricGraph.ind (Γ := Γ) (ℓ := ℓ) hV hE x

theorem continuous_point (e : E) : Continuous (point ℓ h e) :=
  MetricGraph.continuous_point (Γ := Γ) (ℓ := ℓ) e

theorem dist_vertex_point_le (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
    dist (vertex ℓ h (Γ.ends e false)) (point ℓ h e t) ≤ t := by
  have h1 := MetricGraph.lipschitzWith_point (Γ := Γ) (ℓ := ℓ) e 0 t
  rw [MetricGraph.point_zero, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, zero_sub,
    abs_neg, abs_of_nonneg ht.1] at h1
  have h2 : edist (vertex ℓ h (Γ.ends e false)) (point ℓ h e t) ≤ ENNReal.ofReal t := h1
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff ht.1] at h2

/-- The midpoints of two different edges of length at least `δ` have distance at least `δ`. -/
theorem le_dist_midpoint {δ : ℝ≥0} {e f : E} (hef : e ≠ f) (he : δ ≤ ℓ e) (hf : δ ≤ ℓ f) :
    (δ : ℝ) ≤ dist (point ℓ h e (ℓ e / 2)) (point ℓ h f (ℓ f / 2)) := by
  have hmem (e : E) : (ℓ e / 2 : ℝ) ∈ Icc 0 (ℓ e : ℝ) := ⟨by positivity, half_le_self (ℓ e).2⟩
  have hhalf {e : E} (he : δ ≤ ℓ e) : ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal (ℓ e / 2) :=
    ENNReal.ofReal_le_ofReal (by have : (δ : ℝ) ≤ ℓ e := he; linarith)
  have hsub (e : E) : (ℓ e - ℓ e / 2 : ℝ) = ℓ e / 2 := by ring
  have hv (w : V) : ENNReal.ofReal (δ / 2) ≤
      edist (MetricGraph.vertex Γ ℓ w) (MetricGraph.point Γ ℓ f (ℓ f / 2)) := by
    rw [edist_comm, MetricGraph.edist_point_vertex f (hmem f), hsub]
    exact le_min ((hhalf hf).trans le_self_add) ((hhalf hf).trans le_self_add)
  have key : ENNReal.ofReal δ ≤ edist (point ℓ h e (ℓ e / 2)) (point ℓ h f (ℓ f / 2)) := by
    change _ ≤ edist (MetricGraph.point Γ ℓ e (ℓ e / 2)) (MetricGraph.point Γ ℓ f (ℓ f / 2))
    rw [MetricGraph.edist_point_point_of_ne hef (hmem e), hsub, ← add_halves (δ : ℝ),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_min (add_le_add (hhalf he) (hv _)) (add_le_add (hhalf he) (hv _))
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at key

end GraphSpace

/-! ### Subgraphs that determine the distances of the vertices -/

section Subgraphs

variable {V V' E E' : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0} {Γ' : Multigraph V' E'}
  {ℓ' : E' → ℝ≥0} {φ : V' ≃ V} {j : E' → E}

theorem ends_xor_false (h : ∀ e b, Γ.ends (j e) b = φ (Γ'.ends e b)) (e : E') (b : Bool) :
    Γ.ends (j e) (b ^^ (fun _ ↦ false) e) = φ (Γ'.ends e b) := by simpa using h e b

/-- **Subgraphs.** Let `Γ'` be a subgraph of `Γ` with all vertices, such that the distances of the
vertices are the same in both graphs. Then the metric graph of `Γ'` is a subspace of the metric
graph of `Γ`. -/
theorem isometry_map_of_vertexEDist_le (hj : Function.Injective j) (hℓ : ∀ e, ℓ (j e) = ℓ' e)
    (h : ∀ e b, Γ.ends (j e) b = φ (Γ'.ends e b))
    (hd : ∀ u v, vertexEDist Γ' ℓ' u v ≤ vertexEDist Γ ℓ (φ u) (φ v)) :
    Isometry (MetricGraph.map φ j (fun _ ↦ false) hℓ (ends_xor_false h)) := by
  set F := MetricGraph.map φ j (fun _ ↦ false) hℓ (ends_xor_false h)
  have hF : LipschitzWith 1 F := MetricGraph.lipschitzWith_map
  have hv (v : V') : F (MetricGraph.vertex Γ' ℓ' v) = MetricGraph.vertex Γ ℓ (φ v) := rfl
  have hp (e : E') {t : ℝ} (ht : t ∈ Icc 0 (ℓ' e : ℝ)) :
      F (MetricGraph.point Γ' ℓ' e t) = MetricGraph.point Γ ℓ (j e) t :=
    MetricGraph.map_point e ht
  have hd' (u v : V') : vertexEDist Γ ℓ (φ u) (φ v) = vertexEDist Γ' ℓ' u v := by
    refine le_antisymm ?_ (hd u v)
    have := hF (MetricGraph.vertex Γ' ℓ' u) (MetricGraph.vertex Γ' ℓ' v)
    simpa [hv] using this
  have hmem {e : E'} {t : ℝ} (ht : t ∈ Icc 0 (ℓ' e : ℝ)) : t ∈ Icc 0 (ℓ (j e) : ℝ) := by
    rwa [hℓ]
  have hpv (e : E') {t : ℝ} (ht : t ∈ Icc 0 (ℓ' e : ℝ)) (v : V') :
      edist (MetricGraph.point Γ ℓ (j e) t) (MetricGraph.vertex Γ ℓ (φ v)) =
        edist (MetricGraph.point Γ' ℓ' e t) (MetricGraph.vertex Γ' ℓ' v) := by
    rw [MetricGraph.edist_point_vertex _ (hmem ht), MetricGraph.edist_point_vertex _ ht, h, h, hd',
      hd', hℓ]
  have hvp (e : E') {t : ℝ} (ht : t ∈ Icc 0 (ℓ' e : ℝ)) (v : V') :
      edist (MetricGraph.vertex Γ ℓ (φ v)) (MetricGraph.point Γ ℓ (j e) t) =
        edist (MetricGraph.vertex Γ' ℓ' v) (MetricGraph.point Γ' ℓ' e t) := by
    rw [edist_comm, hpv e ht, edist_comm]
  intro x y
  induction x using MetricGraph.ind with
  | hV v =>
    induction y using MetricGraph.ind with
    | hV w => simp [hv, hd']
    | hE f t ht => rw [hv, hp f ht, hvp f ht]
  | hE e s hs =>
    induction y using MetricGraph.ind with
    | hV w => rw [hv, hp e hs, hpv e hs]
    | hE f t ht =>
      rw [hp e hs, hp f ht]
      by_cases hef : e = f
      · subst hef
        rw [MetricGraph.edist_point_point _ (hmem hs) (hmem ht), MetricGraph.edist_point_point _ hs
          ht, h, h, hvp e ht, hvp e ht, hℓ]
      · rw [MetricGraph.edist_point_point_of_ne (hj.ne hef) (hmem hs),
          MetricGraph.edist_point_point_of_ne hef hs, h, h, hvp f ht, hvp f ht, hℓ]

/-- If a subgraph with all vertices has the same distances of the vertices and contains all edges
longer than `δ`, then its Gromov–Hausdorff distance from the graph is at most `3 δ / 2`. -/
theorem correspondenceEGHDist_subgraph_le {hΓ : MetricGraphs.IsConnected Γ}
    {hΓ' : MetricGraphs.IsConnected Γ'} (hj : Function.Injective j) (hℓ : ∀ e, ℓ (j e) = ℓ' e)
    (h : ∀ e b, Γ.ends (j e) b = φ (Γ'.ends e b))
    (hd : ∀ u v, vertexEDist Γ' ℓ' u v ≤ vertexEDist Γ ℓ (φ u) (φ v)) {δ : ℝ≥0}
    (hδ : ∀ e, e ∉ range j → ℓ e ≤ δ) :
    correspondenceEGHDist (GraphSpace Γ' ℓ' hΓ') (GraphSpace Γ ℓ hΓ) ≤
      ENNReal.ofReal (3 / 2 * δ) := by
  let F : GraphSpace Γ' ℓ' hΓ' → GraphSpace Γ ℓ hΓ :=
    MetricGraph.map φ j (fun _ ↦ false) hℓ (ends_xor_false h)
  have hF : Isometry F := isometry_map_of_vertexEDist_le hj hℓ h hd
  have hv (v : V) : F (GraphSpace.vertex ℓ' hΓ' (φ.symm v)) = GraphSpace.vertex ℓ hΓ v :=
    congrArg (GraphSpace.vertex ℓ hΓ) (φ.apply_symm_apply v)
  have key : IsApproxIsometry (δ : ℝ) F := by
    refine ⟨fun x y ↦ by simp [hF.dist_eq], fun y ↦ ?_⟩
    induction y using GraphSpace.ind with
    | hV v => exact ⟨GraphSpace.vertex ℓ' hΓ' (φ.symm v), by rw [hv, dist_self]; exact δ.2⟩
    | hE e t ht =>
      by_cases he : e ∈ range j
      · obtain ⟨e, rfl⟩ := he
        have ht' : t ∈ Icc 0 (ℓ' e : ℝ) := by rwa [← hℓ]
        refine ⟨GraphSpace.point ℓ' hΓ' e t, ?_⟩
        rw [show F (GraphSpace.point ℓ' hΓ' e t) = GraphSpace.point ℓ hΓ (j e) t from
          MetricGraph.map_point e ht', dist_self]
        exact δ.2
      · refine ⟨GraphSpace.vertex ℓ' hΓ' (φ.symm (Γ.ends e false)), ?_⟩
        rw [hv]
        exact (GraphSpace.dist_vertex_point_le e ht).trans (ht.2.trans (by exact_mod_cast hδ e he))
  exact key.correspondenceEGHDist_le

variable (Γ j) in
/-- The subgraph with all vertices and the edges `j e`. -/
def edgeSubgraph : Multigraph V E' := ⟨fun e ↦ Γ.ends (j e)⟩

/-- The distances of the vertices in a graph are the same as in a subgraph if the ends of each edge
have a distance in the subgraph that is not larger than the length of the edge. -/
theorem vertexEDist_edgeSubgraph_le (h : ∀ e, vertexEDist (edgeSubgraph Γ j) (ℓ ∘ j)
    (Γ.ends e false) (Γ.ends e true) ≤ ℓ e) (u v : V) :
    vertexEDist (edgeSubgraph Γ j) (ℓ ∘ j) u v ≤ vertexEDist Γ ℓ u v := by
  have := edist_le_vertexEDist (Γ := Γ) (ℓ := ℓ)
    (f := MetricGraph.vertex (edgeSubgraph Γ j) (ℓ ∘ j)) (fun e ↦ by simpa using h e) u v
  simpa using this

theorem vertexEDist_le_vertexEDist_edgeSubgraph (u v : V) :
    vertexEDist Γ ℓ u v ≤ vertexEDist (edgeSubgraph Γ j) (ℓ ∘ j) u v := by
  have := edist_le_vertexEDist (Γ := edgeSubgraph Γ j) (ℓ := ℓ ∘ j)
    (f := MetricGraph.vertex Γ ℓ) (fun e ↦ by
      rw [MetricGraph.edist_vertex_vertex]
      exact vertexEDist_ends_le (Γ := Γ) (ℓ := ℓ) (j e) false) u v
  simpa using this

theorem isConnected_of_vertexEDist_ne_top [Nonempty V] (h : ∀ u v, vertexEDist Γ ℓ u v ≠ ∞) :
    MetricGraphs.IsConnected Γ :=
  ⟨inferInstance, fun u v ↦ vertexEDist_ne_top_iff.1 (h u v)⟩

end Subgraphs

/-! ### Compact graphs with infinitely many edges -/

section Compact

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0} {hΓ : MetricGraphs.IsConnected Γ}

/-- **Compact graphs with infinitely many edges**: if a connected metric graph has finitely many
vertices, and if for each `δ > 0` only finitely many edges are longer than `δ`, then it is
compact. -/
theorem compactSpace_graphSpace [Finite V] (h : ∀ δ : ℝ≥0, 0 < δ → {e | δ ≤ ℓ e}.Finite) :
    CompactSpace (GraphSpace Γ ℓ hΓ) := by
  have hedge (e : E) : IsCompact (GraphSpace.point ℓ hΓ e '' Icc 0 (ℓ e)) :=
    isCompact_Icc.image (GraphSpace.continuous_point e)
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒲 _ ↦ ?_⟩
  by_cases hW : ∃ e, ∀ᶠ x in 𝒲, x ∈ GraphSpace.point ℓ hΓ e '' Icc 0 (ℓ e)
  · obtain ⟨e, he⟩ := hW
    obtain ⟨x, -, hx⟩ := (hedge e).ultrafilter_le_nhds 𝒲 (le_principal_iff.2 he)
    exact ⟨x, mem_univ x, hx⟩
  -- Otherwise almost all points are close to a vertex.
  have hball (n : ℕ) : ∃ v, ∀ᶠ x in 𝒲, dist x (GraphSpace.vertex ℓ hΓ v) ≤ 1 / ((n : ℝ) + 1) := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    have h1 : ∀ᶠ x in 𝒲, ∀ e ∈ {e | 1 / ((n : ℝ≥0) + 1) ≤ ℓ e},
        x ∉ GraphSpace.point ℓ hΓ e '' Icc 0 (ℓ e) :=
      (eventually_all_finite (h _ (by positivity))).2 fun e _ ↦
        Ultrafilter.eventually_not.2 fun he ↦ hW ⟨e, he⟩
    filter_upwards [h1] with x hx
    induction x using GraphSpace.ind with
    | hV v => exact ⟨v, by rw [dist_self]; positivity⟩
    | hE e t ht =>
      have he : ℓ e < 1 / ((n : ℝ≥0) + 1) := not_le.1 fun he ↦ hx e he ⟨t, ht, rfl⟩
      refine ⟨Γ.ends e false, ?_⟩
      rw [dist_comm]
      exact (GraphSpace.dist_vertex_point_le e ht).trans (ht.2.trans (by exact_mod_cast he.le))
  choose v hv using hball
  obtain ⟨w, hw⟩ := Finite.exists_infinite_fiber v
  refine ⟨GraphSpace.vertex ℓ hΓ w, mem_univ _, ?_⟩
  have hw' := infinite_coe_iff.1 hw
  refine (nhds_basis_closedBall.ge_iff).2 fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, hn'⟩ := hw'.exists_gt n₀
  filter_upwards [hv n] with x hx
  rw [show v n = w from hn] at hx
  refine hx.trans (le_trans ?_ hn₀.le)
  gcongr

end Compact

/-! ### Graphs with sorted edges -/

section Sorted

/-- The elements of a finite type can be numbered in the order of decreasing lengths. -/
theorem exists_injective_antitone_extend {F : Type*} [Finite F] (ℓ : F → ℝ≥0) :
    ∃ r : F → ℕ, Function.Injective r ∧ Antitone (Function.extend r ℓ 0) := by
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  let σ := Tuple.sort (OrderDual.toDual ∘ ℓ ∘ e.symm)
  have hσ := Tuple.monotone_sort (OrderDual.toDual ∘ ℓ ∘ e.symm)
  let r (x : F) : ℕ := (σ.symm (e x)).val
  have hr : Function.Injective r := fun x y h ↦ e.injective (σ.symm.injective (Fin.ext h))
  refine ⟨r, hr, fun k k' hk ↦ ?_⟩
  by_cases hk' : ∃ x, r x = k'
  · obtain ⟨x', rfl⟩ := hk'
    have hlt : k < q := hk.trans_lt (σ.symm (e x')).2
    have hx : r (e.symm (σ ⟨k, hlt⟩)) = k := by simp [r]
    have h1 := hσ (a := ⟨k, hlt⟩) (b := σ.symm (e x')) hk
    have h2 : Function.extend r ℓ 0 k = ℓ (e.symm (σ ⟨k, hlt⟩)) :=
      (congrArg _ hx.symm).trans (hr.extend_apply _ _ _)
    rw [hr.extend_apply, h2]
    simpa [σ] using h1
  · rw [Function.extend_apply' _ _ _ hk']
    exact zero_le

variable {m M : ℕ}

/-- The edges of the graph `Γ` with the edges `Fin M ⊕ ℕ` are sorted: the first `M` edges determine
the distances of the vertices, and the other edges have decreasing lengths. -/
structure IsSorted (Γ : Multigraph (Fin m) (Fin M ⊕ ℕ)) (ℓ : Fin M ⊕ ℕ → ℝ≥0) : Prop where
  antitone : Antitone fun k ↦ ℓ (.inr k)
  vertexEDist_le : ∀ e, vertexEDist (edgeSubgraph Γ Sum.inl) (ℓ ∘ Sum.inl) (Γ.ends e false)
    (Γ.ends e true) ≤ ℓ e

/-- **Standard form of a finite metric graph with at most `N` vertices.** Its vertices are
`0, …, m - 1`, where `m ≤ N`, and its edges are sorted; the graph has been completed by loops of
length zero. -/
theorem FiniteMetricGraph.exists_isSorted (G : FiniteMetricGraph.{u}) {N : ℕ}
    (hN : Nat.card G.V ≤ N) {B : ℝ≥0} (hB : ∀ e, G.length e ≤ B) :
    ∃ (m : Fin (N + 1)) (p : Multigraph (Fin m) (Fin (N * N) ⊕ ℕ) × (Fin (N * N) ⊕ ℕ → ℝ≥0))
      (hΓ : MetricGraphs.IsConnected p.1), (∀ e, p.2 e ≤ B) ∧ IsSorted p.1 p.2 ∧
        correspondenceEGHDist G.Space (GraphSpace p.1 p.2 hΓ) = 0 := by
  classical
  -- Shortest edges between neighbouring vertices.
  let R (p : G.V × G.V) (q : G.E × Bool) : Prop :=
    G.graph.ends q.1 q.2 = p.1 ∧ G.graph.ends q.1 (!q.2) = p.2
  have hT (p : {p // ∃ q, R p q}) :
      ∃ q, R p q ∧ ∀ q', R p q' → G.length q.1 ≤ G.length q'.1 :=
    exists_min_image {q | R p q} (fun q ↦ G.length q.1) (toFinite _) p.2
  choose T hT hTmin using hT
  let S : Set G.E := range fun p ↦ (T p).1
  have hS : Nat.card S ≤ N * N := by
    refine (Nat.card_le_card_of_surjective (rangeFactorization fun p ↦ (T p).1)
      rangeFactorization_surjective).trans ((Nat.card_le_card_of_injective _
        Subtype.val_injective).trans ?_)
    rw [Nat.card_prod]
    exact Nat.mul_le_mul hN hN
  -- The numbers of the edges.
  let ι (x : S) : Fin (N * N) := Fin.castLE hS (Finite.equivFin S x)
  have hι : Function.Injective ι := (Fin.castLE_injective hS).comp (Finite.equivFin S).injective
  obtain ⟨r, hr, hrℓ⟩ := exists_injective_antitone_extend fun e : {e // e ∉ S} ↦ G.length e.1
  let j (e : G.E) : Fin (N * N) ⊕ ℕ :=
    if h : e ∈ S then .inl (ι ⟨e, h⟩) else .inr (r ⟨e, h⟩)
  have hj1 {e : G.E} (h : e ∈ S) : j e = .inl (ι ⟨e, h⟩) := dite_eq_left h
  have hj2 {e : G.E} (h : e ∉ S) : j e = .inr (r ⟨e, h⟩) := dite_eq_right h
  have hj : Function.Injective j := by
    intro e e' h
    by_cases he : e ∈ S <;> by_cases he' : e' ∈ S
    · rw [hj1 he, hj1 he'] at h
      exact congrArg Subtype.val (hι (Sum.inl_injective h))
    · rw [hj1 he, hj2 he'] at h
      exact absurd h Sum.inl_ne_inr
    · rw [hj2 he, hj1 he'] at h
      exact absurd h Sum.inr_ne_inl
    · rw [hj2 he, hj2 he'] at h
      exact congrArg Subtype.val (hr (Sum.inr_injective h))
  let φ := Finite.equivFin G.V
  let v₀ : G.V := Classical.arbitrary _
  let Γ : Multigraph (Fin (Nat.card G.V)) (Fin (N * N) ⊕ ℕ) :=
    ⟨fun x b ↦ Function.extend j (fun e ↦ φ (G.graph.ends e b)) (fun _ ↦ φ v₀) x⟩
  let ℓ : Fin (N * N) ⊕ ℕ → ℝ≥0 := Function.extend j G.length 0
  have hends (e : G.E) (b : Bool) : Γ.ends (j e) b = φ (G.graph.ends e b) :=
    hj.extend_apply (fun e ↦ φ (G.graph.ends e b)) (fun _ ↦ φ v₀) e
  have hℓ (e : G.E) : ℓ (j e) = G.length e := hj.extend_apply _ _ e
  have hends' {x} (hx : x ∉ range j) (b : Bool) : Γ.ends x b = φ v₀ :=
    Function.extend_apply' (fun e ↦ φ (G.graph.ends e b)) (fun _ ↦ φ v₀) x hx
  have hℓ' {x} (hx : x ∉ range j) : ℓ x = 0 := Function.extend_apply' _ _ _ hx
  have hd (u v : G.V) : vertexEDist G.graph G.length u v ≤ vertexEDist Γ ℓ (φ u) (φ v) := by
    have := edist_le_vertexEDist (Γ := Γ) (ℓ := ℓ)
      (f := fun w ↦ MetricGraph.vertex G.graph G.length (φ.symm w)) (fun x ↦ by
        by_cases hx : x ∈ range j
        · obtain ⟨e, rfl⟩ := hx
          rw [hends, hends, hℓ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            MetricGraph.edist_vertex_vertex]
          exact vertexEDist_ends_le e false
        · rw [hends' hx, hends' hx, edist_self]
          exact zero_le) (φ u) (φ v)
    simpa using this
  have hd' (u v : G.V) : vertexEDist Γ ℓ (φ u) (φ v) ≤ vertexEDist G.graph G.length u v := by
    have := edist_le_vertexEDist (Γ := G.graph) (ℓ := G.length)
      (f := fun w ↦ MetricGraph.vertex Γ ℓ (φ w)) (fun e ↦ by
        rw [MetricGraph.edist_vertex_vertex, ← hends, ← hends, ← hℓ]
        exact vertexEDist_ends_le (j e) false) u v
    simpa using this
  have hΓ : MetricGraphs.IsConnected Γ := by
    refine ⟨⟨φ v₀⟩, fun u v ↦ vertexEDist_ne_top_iff (ℓ := ℓ).1 ?_⟩
    have := hd' (φ.symm u) (φ.symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact ne_top_of_le_ne_top (vertexEDist_ne_top_iff.2 (G.isConnected.exists_isWalk _ _)) this
  refine ⟨⟨Nat.card G.V, by omega⟩, (Γ, ℓ), hΓ, fun x ↦ ?_, ⟨?_, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨e, rfl⟩ := hx
      exact (hℓ e).trans_le (hB e)
    · exact (hℓ' hx).trans_le zero_le
  · refine (?_ : (fun k ↦ ℓ (.inr k)) = Function.extend r (fun e ↦ G.length e.1) 0) ▸ hrℓ
    funext k
    by_cases hk : k ∈ range r
    · obtain ⟨e, rfl⟩ := hk
      rw [hr.extend_apply, ← hℓ, hj2 e.2]
    · rw [Function.extend_apply' _ _ _ hk]
      refine hℓ' ?_
      rintro ⟨e, he⟩
      by_cases h : e ∈ S
      · rw [hj1 h] at he
        exact Sum.inl_ne_inr he
      · rw [hj2 h] at he
        exact hk ⟨_, Sum.inr_injective he⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨e, rfl⟩ := hx
      let p : {p // ∃ q, R p q} :=
        ⟨(G.graph.ends e false, G.graph.ends e true), (e, false), rfl, rfl⟩
      have hs : (T p).1 ∈ S := mem_range_self p
      have h1 := vertexEDist_ends_le (Γ := edgeSubgraph Γ Sum.inl) (ℓ := ℓ ∘ Sum.inl)
        (ι ⟨(T p).1, hs⟩) (T p).2
      have h2 (b : Bool) : (edgeSubgraph Γ Sum.inl).ends (ι ⟨(T p).1, hs⟩) b =
          φ (G.graph.ends (T p).1 b) := by
        rw [← hends, hj1 hs]
        rfl
      have h3 : (ℓ ∘ Sum.inl) (ι ⟨(T p).1, hs⟩) = G.length (T p).1 := by
        rw [← hℓ, hj1 hs]
        rfl
      rw [h2, h2, h3, (hT p).1, (hT p).2] at h1
      dsimp only
      rw [hends, hends, hℓ]
      exact h1.trans (ENNReal.coe_le_coe.2 (hTmin p (e, false) ⟨rfl, rfl⟩))
    · dsimp only
      rw [hends' hx, hends' hx, vertexEDist_self]
      exact zero_le
  · refine le_antisymm ((correspondenceEGHDist_subgraph_le (hΓ' := G.isConnected) (hΓ := hΓ) hj hℓ
      hends hd (δ := 0) fun x hx ↦ (hℓ' hx).le).trans_eq (by simp)) zero_le

/-- The first edges of a graph with sorted edges. -/
def firstEdges (M K : ℕ) : Fin M ⊕ Fin K → Fin M ⊕ ℕ := Sum.map id Fin.val

theorem injective_firstEdges (M K : ℕ) : Function.Injective (firstEdges M K) :=
  Function.injective_id.sumMap Fin.val_injective

variable {Γ : Multigraph (Fin m) (Fin M ⊕ ℕ)} {ℓ : Fin M ⊕ ℕ → ℝ≥0}

theorem IsSorted.vertexEDist_firstEdges_le (h : IsSorted Γ ℓ) (K : ℕ) (u v : Fin m) :
    vertexEDist (edgeSubgraph Γ (firstEdges M K)) (ℓ ∘ firstEdges M K) u v ≤
      vertexEDist Γ ℓ u v :=
  vertexEDist_edgeSubgraph_le (fun e ↦ (vertexEDist_le_vertexEDist_edgeSubgraph
    (Γ := edgeSubgraph Γ (firstEdges M K)) (j := Sum.inl) _ _).trans (h.vertexEDist_le e)) u v

theorem IsSorted.isConnected_firstEdges (h : IsSorted Γ ℓ) (hΓ : MetricGraphs.IsConnected Γ)
    (K : ℕ) : MetricGraphs.IsConnected (edgeSubgraph Γ (firstEdges M K)) :=
  have := hΓ.nonempty
  isConnected_of_vertexEDist_ne_top fun u v ↦ ne_top_of_le_ne_top
    (vertexEDist_ne_top_iff.2 (hΓ.exists_isWalk u v)) (h.vertexEDist_firstEdges_le K u v)

/-- The subgraph of the first edges is close to the graph if the other edges are short. -/
theorem IsSorted.correspondenceEGHDist_firstEdges_le (h : IsSorted Γ ℓ)
    (hΓ : MetricGraphs.IsConnected Γ) {K : ℕ}
    (hK : MetricGraphs.IsConnected (edgeSubgraph Γ (firstEdges M K))) {δ : ℝ≥0}
    (hδ : ∀ k, K ≤ k → ℓ (.inr k) ≤ δ) :
    correspondenceEGHDist (GraphSpace (edgeSubgraph Γ (firstEdges M K)) (ℓ ∘ firstEdges M K) hK)
      (GraphSpace Γ ℓ hΓ) ≤ ENNReal.ofReal (3 / 2 * δ) := by
  refine correspondenceEGHDist_subgraph_le (φ := Equiv.refl _) (injective_firstEdges M K)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (h.vertexEDist_firstEdges_le K) fun e he ↦ ?_
  rcases e with a | k
  · exact absurd ⟨.inl a, rfl⟩ he
  · exact hδ k (not_lt.1 fun hk ↦ he ⟨.inr ⟨k, hk⟩, rfl⟩)

/-- The lengths of sorted edges tend to zero uniformly, if the metric graphs are close to a given
totally bounded space. -/
theorem exists_forall_length_lt {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (univ : Set X)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (Γ : Multigraph (Fin m) (Fin M ⊕ ℕ)) (ℓ : Fin M ⊕ ℕ → ℝ≥0)
      (hΓ : MetricGraphs.IsConnected Γ), IsSorted Γ ℓ →
        (∃ f : GraphSpace Γ ℓ hΓ → X, IsApproxIsometry (δ / 4) f) →
          ∀ k, K ≤ k → ℓ (.inr k) < δ := by
  have hδ' : (0 : ℝ) < δ := hδ
  obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.1 hX (3 / 8 * δ) (by positivity)
  have hcov' (x : X) : ∃ y : t, dist x y < 3 / 8 * δ := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  choose c hc using hcov'
  have := ht.fintype
  refine ⟨Fintype.card t, fun Γ ℓ hΓ h ⟨f, hf⟩ k hk ↦ not_le.1 fun hle ↦ ?_⟩
  let x (i : Fin (Fintype.card t + 1)) : GraphSpace Γ ℓ hΓ :=
    GraphSpace.point ℓ hΓ (.inr i) (ℓ (.inr i) / 2)
  obtain ⟨i, i', hii, hci⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i ↦ c (f (x i)))
    (by simp)
  have hlong (i : Fin (Fintype.card t + 1)) : δ ≤ ℓ (.inr i) :=
    hle.trans (h.antitone ((Nat.lt_succ_iff.1 i.2).trans hk))
  have h1 : (δ : ℝ) ≤ dist (x i) (x i') := GraphSpace.le_dist_midpoint
    (fun h ↦ hii (Fin.ext (Sum.inr_injective h))) (hlong i) (hlong i')
  have h2 := hf.dist_le' (x i) (x i')
  have h3 := hc (f (x i'))
  rw [← show c (f (x i)) = c (f (x i')) from hci] at h3
  linarith [dist_triangle_right (f (x i)) (f (x i')) (c (f (x i))), hc (f (x i))]

/-! ### Limits of sorted graphs -/

/-- **Limits of sorted graphs.** Let `Γ' n` be connected graphs with sorted edges and the fixed set
`{0, …, m - 1}` of vertices, and let their metric graphs converge to the compact space `X` along an
ultrafilter. If the lengths are bounded, then `X` is isometric to the metric graph of a sorted
graph, whose ends and lengths are the limits of those of `Γ' n`. -/
theorem exists_isometryEquiv_of_forall_isSorted {X ι : Type*} [MetricSpace X] [CompactSpace X]
    (𝒰 : Ultrafilter ι) {B : ℝ≥0} (ε : ι → ℝ) (hε : Tendsto ε 𝒰 (𝓝 0))
    (Γ' : ι → Multigraph (Fin m) (Fin M ⊕ ℕ)) (ℓ' : ι → Fin M ⊕ ℕ → ℝ≥0)
    (h : ∀ᶠ n in 𝒰, ∃ hΓ : MetricGraphs.IsConnected (Γ' n), (∀ e, ℓ' n e ≤ B) ∧
      IsSorted (Γ' n) (ℓ' n) ∧
        correspondenceEGHDist (GraphSpace (Γ' n) (ℓ' n) hΓ) X ≤ ENNReal.ofReal (ε n)) :
    ∃ (Γ : Multigraph (Fin m) (Fin M ⊕ ℕ)) (ℓ : Fin M ⊕ ℕ → ℝ≥0) (hΓ : MetricGraphs.IsConnected Γ),
      IsSorted Γ ℓ ∧ (∀ δ : ℝ≥0, 0 < δ → {e | δ ≤ ℓ e}.Finite) ∧
        Nonempty (X ≃ᵢ GraphSpace Γ ℓ hΓ) := by
  -- The limits of the ends and of the lengths.
  have hends (e : Fin M ⊕ ℕ) (b : Bool) : ∃ v, ∀ᶠ n in 𝒰, (Γ' n).ends e b = v :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n ↦ ⟨_, rfl⟩)
  choose w hw using hends
  let Γ : Multigraph (Fin m) (Fin M ⊕ ℕ) := ⟨w⟩
  obtain ⟨ℓ, -, hℓ⟩ := (isCompact_Icc (a := (0 : Fin M ⊕ ℕ → ℝ≥0))
    (b := fun _ ↦ B)).ultrafilter_le_nhds (𝒰.map ℓ')
    (tendsto_principal.2 (h.mono fun n hn ↦ ⟨fun _ ↦ zero_le, hn.choose_spec.1⟩))
  have hlim (e) : Tendsto (fun n ↦ ℓ' n e) 𝒰 (𝓝 (ℓ e)) := tendsto_pi_nhds.1 hℓ e
  have hclose (η : ℝ≥0) (hη : 0 < η) (e) : ∀ᶠ n in 𝒰, |(ℓ e : ℝ) - ℓ' n e| ≤ η := by
    filter_upwards [(hlim e).eventually (Metric.ball_mem_nhds _ (NNReal.coe_pos.2 hη))] with n hn
    rw [abs_sub_comm]
    exact (mem_ball.1 hn).le
  -- On finitely many edges the graphs are eventually the same.
  have hsub {F : Type} [Finite F] (j : F → Fin M ⊕ ℕ) :
      ∀ᶠ n in 𝒰, edgeSubgraph (Γ' n) j = edgeSubgraph Γ j := by
    have : ∀ᶠ n in 𝒰, ∀ e : F, ∀ b : Bool, (Γ' n).ends (j e) b = w (j e) b :=
      eventually_all.2 fun e ↦ eventually_all.2 fun b ↦ hw (j e) b
    filter_upwards [this] with n hn
    exact congrArg Multigraph.mk (funext fun e ↦ funext fun b ↦ hn e b)
  have hdom (e) : vertexEDist (edgeSubgraph Γ Sum.inl) (ℓ ∘ Sum.inl) (Γ.ends e false)
      (Γ.ends e true) ≤ ℓ e := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set η : ℝ≥0 := ε / (M + 1) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨n, hn1, hn2, hn3, hn4, hn5, -, -, hn6, -⟩ := ((hsub (Sum.inl : Fin M → _)).and
      ((eventually_all.2 fun a : Fin M ↦ hclose η hη0 (.inl a)).and ((hclose η hη0 e).and
        ((hw e false).and ((hw e true).and h))))).exists
    have h1 := vertexEDist_le_add (Γ := edgeSubgraph Γ (Sum.inl : Fin M → _))
      (ℓ := ℓ' n ∘ Sum.inl) (ℓ' := ℓ ∘ Sum.inl) (η := η) (fun a ↦ by
        have h4 : (ℓ (.inl a) : ℝ) ≤ ℓ' n (.inl a) + η := by linarith [(abs_le.1 (hn2 a)).2]
        exact_mod_cast h4) (w e false) (w e true)
    have h2 := hn6.vertexEDist_le e
    rw [hn1, hn4, hn5] at h2
    have h3 : ℓ' n e ≤ ℓ e + η := by
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith [(abs_le.1 hn3).1]
    refine h1.trans ((add_le_add h2 le_rfl).trans ?_)
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    calc ℓ' n e + M * η ≤ ℓ e + η + M * η := by gcongr
      _ = ℓ e + (M + 1) * η := by ring
      _ = ℓ e + ε := by rw [hη, mul_div_cancel₀ _ (by positivity)]
  have hsorted : IsSorted Γ ℓ := by
    refine ⟨fun k k' hk ↦ le_of_tendsto_of_tendsto (hlim _) (hlim _) ?_, hdom⟩
    filter_upwards [h] with n ⟨_, _, hn, _⟩ using hn.antitone hk
  have hΓ : MetricGraphs.IsConnected Γ := by
    obtain ⟨n, hn1, hn2, -, hn3, -⟩ := ((hsub (Sum.inl : Fin M → _)).and h).exists
    have := hn2.nonempty
    refine isConnected_of_vertexEDist_ne_top (ℓ := ℓ' n) fun u v ↦ ?_
    refine ne_top_of_le_ne_top ?_ (vertexEDist_le_vertexEDist_edgeSubgraph (j := Sum.inl) u v)
    rw [← hn1]
    exact ne_top_of_le_ne_top (vertexEDist_ne_top_iff.2 (hn2.exists_isWalk u v))
      (vertexEDist_edgeSubgraph_le hn3.vertexEDist_le u v)
  -- The lengths tend to zero uniformly.
  have hdecay (δ : ℝ≥0) (hδ : 0 < δ) : ∃ K : ℕ, (∀ᶠ n in 𝒰, ∀ k, K ≤ k → ℓ' n (.inr k) ≤ δ) ∧
      ∀ k, K ≤ k → ℓ (.inr k) ≤ δ := by
    obtain ⟨K, hK⟩ := exists_forall_length_lt (m := m) (M := M)
      (isCompact_univ (X := X)).totallyBounded hδ
    have hδ' : (0 : ℝ) < δ := hδ
    have h1 : ∀ᶠ n in 𝒰, ∀ k, K ≤ k → ℓ' n (.inr k) ≤ δ := by
      filter_upwards [h, hε.eventually_lt_const (show (0 : ℝ) < δ / 8 by positivity)]
        with n ⟨hn, _, hn1, hn2⟩ hn3 k hk
      obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt (hn2.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hn3))
      exact (hK _ _ hn hn1 ⟨f, hf.mono (by linarith)⟩ k hk).le
    exact ⟨K, h1, fun k hk ↦ le_of_tendsto (hlim _) (h1.mono fun n hn ↦ hn k hk)⟩
  have hfin (δ : ℝ≥0) (hδ : 0 < δ) : {e | δ ≤ ℓ e}.Finite := by
    obtain ⟨K, -, hK⟩ := hdecay (δ / 2) (half_pos hδ)
    refine (finite_range (firstEdges M K)).subset fun e he ↦ ?_
    rcases e with a | k
    · exact ⟨.inl a, rfl⟩
    · refine ⟨.inr ⟨k, not_le.1 fun hk ↦ ?_⟩, rfl⟩
      exact absurd (he.trans (hK k hk)) (not_le.2 (half_lt_self_iff.2 hδ))
  refine ⟨Γ, ℓ, hΓ, hsorted, hfin, ?_⟩
  have := compactSpace_graphSpace (hΓ := hΓ) hfin
  refine nonempty_isometryEquiv_of_correspondenceEGHDist_eq_zero ?_
  rw [correspondenceEGHDist_comm]
  -- The distance of the limit graph from `X` is zero.
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε' hε' _ ↦ ?_) zero_le
  rw [zero_add]
  set δ : ℝ≥0 := ε' / 6 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨K, hK, hK'⟩ := hdecay δ hδ0
  set c : ℝ≥0 := Nat.card (Fin M ⊕ Fin K) + 2 with hc
  set η : ℝ≥0 := ε' / 4 / c with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5, -, hn6, hn7⟩ := ((hsub (firstEdges M K)).and
    ((eventually_all.2 fun e ↦ hclose η hη0 (firstEdges M K e)).and (hK.and
      ((hε.eventually_lt_const (show (0 : ℝ) < ε' / 4 by positivity)).and h)))).exists
  have hc1 := hsorted.isConnected_firstEdges hΓ K
  have hc2 := hn6.isConnected_firstEdges hn5 K
  have h1 := hsorted.correspondenceEGHDist_firstEdges_le hΓ hc1 hK'
  have h2 := hn6.correspondenceEGHDist_firstEdges_le hn5 hc2 hn3
  have h3 : correspondenceEGHDist (GraphSpace (edgeSubgraph Γ (firstEdges M K))
      (ℓ ∘ firstEdges M K) hc1) (GraphSpace (edgeSubgraph (Γ' n) (firstEdges M K))
        (ℓ' n ∘ firstEdges M K) hc2) ≤ ((c * η : ℝ≥0) : ℝ≥0∞) := by
    have key {Γ₁ Γ₂ : Multigraph (Fin m) (Fin M ⊕ Fin K)} (h₁ : MetricGraphs.IsConnected Γ₁)
        (h₂ : MetricGraphs.IsConnected Γ₂) (h : Γ₂ = Γ₁) :
        correspondenceEGHDist (GraphSpace Γ₁ (ℓ ∘ firstEdges M K) h₁)
          (GraphSpace Γ₂ (ℓ' n ∘ firstEdges M K) h₂) ≤ ((c * η : ℝ≥0) : ℝ≥0∞) := by
      subst h
      exact correspondenceEGHDist_graphSpace_le h₁ hn2
    exact key hc1 hc2 hn1
  have h4 : ENNReal.ofReal (3 / 2 * δ) = ((ε' / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [hδ]
    push_cast
    ring
  have h5 : c * η = ε' / 4 := by rw [hη, mul_div_cancel₀ _ (by positivity)]
  have h6 : ENNReal.ofReal (ε n) ≤ ((ε' / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact hn4.le)
  rw [correspondenceEGHDist_comm, h4] at h1
  rw [h4] at h2
  rw [h5] at h3
  calc correspondenceEGHDist (GraphSpace Γ ℓ hΓ) X
      ≤ ((ε' / 4 : ℝ≥0) : ℝ≥0∞) + (((ε' / 4 : ℝ≥0) : ℝ≥0∞) + (((ε' / 4 : ℝ≥0) : ℝ≥0∞) +
          ((ε' / 4 : ℝ≥0) : ℝ≥0∞))) :=
        (correspondenceEGHDist_triangle _ _ _).trans (add_le_add h1
          ((correspondenceEGHDist_triangle _ _ _).trans (add_le_add h3
            ((correspondenceEGHDist_triangle _ _ _).trans (add_le_add h2 (hn7.trans h6))))))
    _ = ε' := by
        rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
        congr 1
        ring

end Sorted

/-! ### Limits of graphs with a bounded number of vertices -/

section Limits

variable {X : Type*} [MetricSpace X]

/-- **Spaces that are approximated by graphs with at most `N` vertices.** If for each `ε > 0` there
is a finite connected metric graph with at most `N` vertices and with Gromov–Hausdorff distance less
than `ε` from the complete space `X`, then `X` is isometric to the metric graph of a connected graph
with at most `N` vertices and countably many edges of positive lengths, of which only finitely many
are longer than any given positive number. -/
theorem exists_isometryEquiv_graphSpace_of_vertices [CompleteSpace X] {N : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : FiniteMetricGraph.{u}, Nat.card G.V ≤ N ∧
      correspondenceEGHDist G.Space X < ENNReal.ofReal ε) :
    ∃ (V E : Type) (_ : Finite V) (_ : Countable E) (Γ : Multigraph V E) (ℓ : E → ℝ≥0)
      (hΓ : MetricGraphs.IsConnected Γ), Nat.card V ≤ N ∧ (∀ e, 0 < ℓ e) ∧
        (∀ δ : ℝ≥0, 0 < δ → {e | δ ≤ ℓ e}.Finite) ∧ Nonempty (X ≃ᵢ GraphSpace Γ ℓ hΓ) := by
  have hXt : TotallyBounded (univ : Set X) := by
    refine totallyBounded_univ_of_isApproxIsometry.{u} fun ε hε ↦ ?_
    obtain ⟨G, -, hG⟩ := h (ε / 2) (by positivity)
    obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt hG
    exact ⟨G.Space, inferInstance, f, isCompact_univ.totallyBounded, hf.mono (by linarith)⟩
  have hXc : CompactSpace X := ⟨isCompact_iff_totallyBounded_isComplete.2 ⟨hXt, isComplete_univ⟩⟩
  choose G hGN hG using fun n : ℕ ↦ h (1 / (n + 1)) (by positivity)
  have hXn : Nonempty X := by
    obtain ⟨f, -⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt (hG 0)
    exact ⟨f (Classical.arbitrary _)⟩
  -- The lengths of the edges are bounded.
  let D : ℝ := diam (univ : Set X)
  have hD : 0 ≤ D := diam_nonneg
  let B : ℝ≥0 := ⟨2 * (D + 2), by positivity⟩
  have hB (n : ℕ) (e) : (G n).length e ≤ B := by
    have h1 := (abs_le.1 (abs_diam_sub_diam_le (X := (G n).Space) (Y := X))).2
    have h2 : (correspondenceEGHDist (G n).Space X).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one ((hG n).le.trans (ENNReal.ofReal_le_ofReal
        ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))))
    have h3 := length_le_two_mul_diam (ℓ := (G n).length) (G n).isConnected e
    rw [← NNReal.coe_le_coe]
    refine h3.trans ?_
    change 2 * diam (univ : Set (G n).Space) ≤ 2 * (D + 2)
    linarith
  -- Fix the number of the vertices along an ultrafilter, and take the limit.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have key : ∀ᶠ n : ℕ in 𝒰, ∃ m : Fin (N + 1),
      ∃ (p : Multigraph (Fin m) (Fin (N * N) ⊕ ℕ) × (Fin (N * N) ⊕ ℕ → ℝ≥0))
        (hΓ : MetricGraphs.IsConnected p.1), (∀ e, p.2 e ≤ B) ∧ IsSorted p.1 p.2 ∧
          correspondenceEGHDist (GraphSpace p.1 p.2 hΓ) X ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    .of_forall fun n ↦ by
      obtain ⟨m, p, hΓ, h1, h2, h3⟩ := (G n).exists_isSorted (hGN n) (hB n)
      refine ⟨m, p, hΓ, h1, h2, (correspondenceEGHDist_triangle _ (G n).Space _).trans ?_⟩
      rw [correspondenceEGHDist_comm, h3, zero_add]
      exact (hG n).le
  obtain ⟨m, hm⟩ := Ultrafilter.eventually_exists_iff.1 key
  obtain ⟨p, hp⟩ := hm.choice
  obtain ⟨Γ, ℓ, hΓ, -, hfin, ⟨e⟩⟩ := exists_isometryEquiv_of_forall_isSorted 𝒰
    (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop))
    (fun n ↦ (p n).1) (fun n ↦ (p n).2) hp
  obtain ⟨V, π, Γ', hΓ', hπ, ⟨e'⟩⟩ := exists_graphSpace_isometryEquiv_of_pos Γ ℓ hΓ
  refine ⟨V, {e // 0 < ℓ e}, Finite.of_surjective π hπ, inferInstance, Γ', _, hΓ', ?_,
    fun e ↦ e.2, fun δ hδ ↦ (hfin δ hδ).preimage Subtype.val_injective.injOn, ⟨e.trans e'⟩⟩
  refine (Nat.card_le_card_of_surjective π hπ).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Nat.lt_succ_iff.1 m.2

/-- **Limits of graphs with a bounded number of vertices** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 7.5.7 (2)): let the finite connected metric graphs `G i`
have at most `N` vertices, and let them converge to the complete space `X`. Then `X` is isometric to
the metric graph of a connected graph with at most `N` vertices and countably many edges of positive
lengths, of which only finitely many are longer than any given positive number. -/
theorem exists_isometryEquiv_graphSpace_of_tendsto_of_vertices [CompleteSpace X] {N : ℕ}
    {ι : Type*} {l : Filter ι} {G : ι → FiniteMetricGraph.{u}}
    (hN : ∃ᶠ i in l, Nat.card (G i).V ≤ N)
    (h : Tendsto (fun i ↦ correspondenceEGHDist (G i).Space X) l (𝓝 0)) :
    ∃ (V E : Type) (_ : Finite V) (_ : Countable E) (Γ : Multigraph V E) (ℓ : E → ℝ≥0)
      (hΓ : MetricGraphs.IsConnected Γ), Nat.card V ≤ N ∧ (∀ e, 0 < ℓ e) ∧
        (∀ δ : ℝ≥0, 0 < δ → {e | δ ≤ ℓ e}.Finite) ∧ Nonempty (X ≃ᵢ GraphSpace Γ ℓ hΓ) :=
  exists_isometryEquiv_graphSpace_of_vertices fun _ hε ↦
    let ⟨i, h1, h2⟩ := (hN.and_eventually
      (h.eventually_lt_const (ENNReal.ofReal_pos.2 hε))).exists
    ⟨G i, h1, h2⟩

end Limits

end TopComb.LengthSpaceLimits

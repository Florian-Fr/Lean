module

public import TopComb.MetricGraphs.ShortestPaths

/-!
# The topology of metric graphs

* `MetricGraph.point_eq_point_iff`, `MetricGraph.isOpenEmbedding_interiors`: the interiors of
  the edges are not affected by the gluing. Their disjoint union is embedded as an open subset, for
  any lengths.
* `MetricGraph.vertex_injective`: different vertices are different points if the lengths of the
  edges at each vertex are bounded below.
* `MetricGraph.realizationHomeomorph`: for locally finite graphs with positive lengths the metric
  graph is homeomorphic to the topological realization of the graph, which is the topological
  quotient of the disjoint union of points and segments (`MetricGraph.quotHomeomorph`).
* `MetricGraph.bijective_ofQuot`, `MetricGraph.isHomeomorph_ofQuot_iff`: if the lengths at each
  vertex are bounded below, then the canonical map from this quotient to the metric graph is
  bijective, and it is a homeomorphism if and only if the graph is locally finite.
* `MetricGraph.completeSpace`: a metric graph is complete if all lengths are at least some `ε > 0`.
* `MetricGraph.locallyCompactSpace`, `MetricGraph.compactSpace_iff`: local compactness for locally
  finite graphs, compactness for finite graphs.
* `MetricGraph.isCompact_closedEBall`: compact balls.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercises 3.2.12 and
  3.2.13.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti Metric TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGraphs.MetricGraph

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}

/-! ### The interiors of the edges -/

/-- The distance from a point of an edge to a vertex is at least the smaller one of the distances to
the ends in the edge. -/
theorem ofReal_min_le_edist_vertex (e : E) {s : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) (v : V) :
    ENNReal.ofReal (min s (ℓ e - s)) ≤ edist (point Γ ℓ e s) (vertex Γ ℓ v) := by
  rw [edist_point_vertex e hs]
  exact le_min ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans le_self_add)
    ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_self_add)

/-- **Neighbourhoods of the interior points of an edge**: near a point of the interior there are
only points of the same edge, at the distance given by the parameters. -/
theorem exists_eq_point_of_edist_lt {e : E} {s : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ))
    {x : MetricGraph Γ ℓ} (hx : edist (point Γ ℓ e s) x < ENNReal.ofReal (min s (ℓ e - s))) :
    ∃ t ∈ Ioo 0 (ℓ e : ℝ), x = point Γ ℓ e t ∧
      edist (point Γ ℓ e s) x = ENNReal.ofReal |s - t| := by
  have h1 (y : MetricGraph Γ ℓ) : ENNReal.ofReal (min s (ℓ e - s)) ≤
      min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) y)
        (ENNReal.ofReal (ℓ e - s) + edist (vertex Γ ℓ (Γ.ends e true)) y) :=
    le_min ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans le_self_add)
      ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_self_add)
  induction x using ind with
  | hV v => exact absurd hx (ofReal_min_le_edist_vertex e hs v).not_gt
  | hE e' t ht =>
    by_cases hee : e = e'
    · subst hee
      have h2 := edist_point_point (Γ := Γ) e hs ht
      have h3 : edist (point Γ ℓ e s) (point Γ ℓ e t) = ENNReal.ofReal |s - t| := by
        rcases min_choice (ENNReal.ofReal |s - t|)
          (min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e t))
            (ENNReal.ofReal (ℓ e - s) +
              edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e t))) with h | h
        · rw [h2, h]
        · rw [h2, h] at hx
          exact absurd hx (h1 _).not_gt
      refine ⟨t, ?_, rfl, h3⟩
      rw [h3, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _), lt_min_iff, abs_lt] at hx
      exact ⟨by linarith [hx.1.2], by linarith [(abs_lt.1 hx.2).1]⟩
    · rw [edist_point_point_of_ne hee hs] at hx
      exact absurd hx (h1 _).not_gt

theorem point_ne_vertex {e : E} {s : ℝ} (hs : s ∈ Ioo 0 (ℓ e : ℝ)) (v : V) :
    point Γ ℓ e s ≠ vertex Γ ℓ v := fun h => by
  have h1 := ofReal_min_le_edist_vertex (Γ := Γ) e (Ioo_subset_Icc_self hs) v
  rw [h, edist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  exact h1.not_gt (lt_min hs.1 (sub_pos.2 hs.2))

/-- **Points in the interiors of edges are not identified** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 3.2.13), for any lengths of the edges. -/
theorem point_eq_point_iff {e e' : E} {s t : ℝ} (hs : s ∈ Ioo 0 (ℓ e : ℝ))
    (ht : t ∈ Ioo 0 (ℓ e' : ℝ)) : point Γ ℓ e s = point Γ ℓ e' t ↔ e = e' ∧ s = t := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 : 0 < min s (ℓ e - s) := lt_min hs.1 (sub_pos.2 hs.2)
  have hee : e = e' := by
    by_contra hee
    have h1 := edist_point_point_of_ne (Γ := Γ) hee (Ioo_subset_Icc_self hs) t
    rw [h, edist_self] at h1
    have h2 : ENNReal.ofReal (min s (ℓ e - s)) ≤ 0 := by
      rw [h1]
      exact le_min ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans le_self_add)
        ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_self_add)
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    exact h2.not_gt h0
  subst hee
  refine ⟨rfl, ?_⟩
  have h1 := edist_point_point (Γ := Γ) e (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
  rw [h, edist_self, eq_comm] at h1
  rcases min_choice (ENNReal.ofReal |s - t|)
    (min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e t))
      (ENNReal.ofReal (ℓ e - s) + edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e t))) with h2 | h2
  · rw [h2, ENNReal.ofReal_eq_zero] at h1
    exact sub_eq_zero.1 (abs_eq_zero.1 (h1.antisymm (abs_nonneg _)))
  · rw [h2] at h1
    have h3 : ENNReal.ofReal (min s (ℓ e - s)) ≤ 0 := by
      rw [← h1]
      exact le_min ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans le_self_add)
        ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_self_add)
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
    exact absurd h0 h3.not_gt

variable (Γ ℓ) in
/-- The interior of an edge. -/
def openEdge (e : E) : Set (MetricGraph Γ ℓ) := point Γ ℓ e '' Ioo 0 (ℓ e)

theorem eball_subset_image_point {e : E} {s δ : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) :
    eball (point Γ ℓ e s) (ENNReal.ofReal (min δ (min s (ℓ e - s)))) ⊆
      point Γ ℓ e '' (Ioo 0 (ℓ e) ∩ ball s δ) := by
  intro x hx
  rw [mem_eball, edist_comm] at hx
  obtain ⟨t, ht, rfl, h⟩ := exists_eq_point_of_edist_lt hs
    (hx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  refine ⟨t, ⟨ht, ?_⟩, rfl⟩
  rw [h, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at hx
  rw [mem_ball, dist_comm, Real.dist_eq]
  exact hx.trans_le (min_le_left _ _)

theorem image_point_mem_nhds {e : E} {s : ℝ} (hs : s ∈ Ioo 0 (ℓ e : ℝ)) {A : Set ℝ}
    (hA : A ∈ 𝓝 s) : point Γ ℓ e '' (Ioo 0 (ℓ e) ∩ A) ∈ 𝓝 (point Γ ℓ e s) := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hA
  refine mem_of_superset (eball_mem_nhds _ (ENNReal.ofReal_pos.2
    (lt_min hδ (lt_min hs.1 (sub_pos.2 hs.2))))) ((eball_subset_image_point
      (Ioo_subset_Icc_self hs)).trans (image_mono (inter_subset_inter_right _ h)))

theorem isOpen_openEdge (e : E) : IsOpen (openEdge Γ ℓ e) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  exact mem_of_superset (image_point_mem_nhds (Γ := Γ) hs univ_mem) (image_mono inter_subset_left)

theorem isOpen_image_point_Ioo (e : E) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ ℓ e) :
    IsOpen (point Γ ℓ e '' Ioo s t) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  exact mem_of_superset (image_point_mem_nhds (Γ := Γ) ⟨hs.trans_lt hu.1, hu.2.trans_le ht⟩
    (Ioo_mem_nhds hu.1 hu.2)) (image_mono inter_subset_right)

/-- A point of the interior of an edge has only one parameter in the edge. -/
theorem eq_of_point_eq_point {e : E} {s t : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) (ht : t ∈ Ioo 0 (ℓ e : ℝ))
    (h : point Γ ℓ e s = point Γ ℓ e t) : s = t := by
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, point_zero] at h
    exact absurd h.symm (point_ne_vertex ht _)
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1, point_length] at h
    exact absurd h.symm (point_ne_vertex ht _)
  · exact ((point_eq_point_iff ⟨h0, h1⟩ ht).1 h).2

/-- **The disjoint union of the interiors of the edges is embedded** as an open subset in the metric
graph (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.2.13). -/
theorem isOpenEmbedding_interiors :
    Topology.IsOpenEmbedding fun p : Σ e, Ioo (0 : ℝ) (ℓ e) => point Γ ℓ p.1 p.2 := by
  refine .of_continuous_injective_isOpenMap
    (continuous_sigma fun e => (continuous_point e).comp continuous_subtype_val) ?_ ?_
  · rintro ⟨e, s⟩ ⟨e', t⟩ h
    obtain ⟨rfl, h⟩ := (point_eq_point_iff s.2 t.2).1 h
    rw [Subtype.ext h]
  · refine isOpenMap_sigma.2 fun e => IsOpenMap.of_nhds_le fun s A hA => ?_
    rw [mem_map] at hA
    obtain ⟨B, hB, hBA⟩ := mem_nhds_subtype _ _ _ |>.1 hA
    refine mem_of_superset (image_point_mem_nhds s.2 hB) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hBA (show (⟨t, ht.1⟩ : Ioo (0 : ℝ) (ℓ e)) ∈ Subtype.val ⁻¹' B from ht.2)

/-! ### The vertices -/

theorem vertex_eq_vertex_iff {u v : V} : vertex Γ ℓ u = vertex Γ ℓ v ↔ vertexEDist Γ ℓ u v = 0 := by
  rw [← edist_vertex_vertex, edist_eq_zero]

/-- **There are no additional identifications** if the lengths of the edges at each vertex are
bounded below by a positive number (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 3.2.12). -/
theorem vertex_injective (h : HasLengthsBoundedBelow Γ ℓ) : Function.Injective (vertex Γ ℓ) :=
  fun _ _ huv => h.vertexEDist_eq_zero_iff.1 (vertex_eq_vertex_iff.1 huv)

/-- **Neighbourhoods of the vertices**: if all edges at `v` have length at least `ε`, then the ball
of radius `ε` about `v` consists of `v` and of the points of edges at `v`, at the distance given by
the parameters. -/
theorem eq_vertex_or_exists_of_edist_lt {v : V} {ε : ℝ≥0} (hε : ∀ e b, Γ.ends e b = v → ε ≤ ℓ e)
    {x : MetricGraph Γ ℓ} (hx : edist (vertex Γ ℓ v) x < ε) :
    x = vertex Γ ℓ v ∨ ∃ e b, ∃ t ∈ Ioo 0 (ℓ e : ℝ), Γ.ends e b = v ∧ x = point Γ ℓ e t ∧
      edist (vertex Γ ℓ v) x = ENNReal.ofReal |t - endParam ℓ e b| := by
  have h0 {w : V} (hw : vertexEDist Γ ℓ w v < ε) : w = v := by
    by_contra h
    rw [vertexEDist_comm] at hw
    exact (le_vertexEDist_of_ne hε (Ne.symm h)).not_gt hw
  rcases eq_vertex_or_eq_point x with ⟨w, rfl⟩ | ⟨e, t, ht, rfl⟩
  · rw [edist_vertex_vertex, vertexEDist_comm] at hx
    exact .inl (h0 hx ▸ rfl)
  · have ht' := Ioo_subset_Icc_self ht
    rw [edist_comm, edist_point_vertex e ht'] at hx ⊢
    rcases min_choice (ENNReal.ofReal t + vertexEDist Γ ℓ (Γ.ends e false) v)
      (ENNReal.ofReal (ℓ e - t) + vertexEDist Γ ℓ (Γ.ends e true) v) with h1 | h1
    · rw [h1] at hx ⊢
      have h2 := h0 (le_add_self.trans_lt hx)
      refine .inr ⟨e, false, t, ht, h2, rfl, ?_⟩
      rw [h2, vertexEDist_self, add_zero, endParam_false, sub_zero, abs_of_pos ht.1]
    · rw [h1] at hx ⊢
      have h2 := h0 (le_add_self.trans_lt hx)
      refine .inr ⟨e, true, t, ht, h2, rfl, ?_⟩
      rw [h2, vertexEDist_self, add_zero, endParam_true, abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]

/-! ### Comparison with the topological realization -/

variable (Γ ℓ) in
/-- The map from the topological realization of a graph to the metric graph. The parameter
`t ∈ [0, 1]` of an edge becomes `t * ℓ e`. -/
def ofRealization : Γ.Realization → MetricGraph Γ ℓ
  | .vertex v => vertex Γ ℓ v
  | .edge e t => point Γ ℓ e (t * ℓ e)

@[simp] theorem ofRealization_vertex (v : V) : ofRealization Γ ℓ (.vertex v) = vertex Γ ℓ v := rfl

theorem ofRealization_char (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ofRealization Γ ℓ (Γ.char e t) = point Γ ℓ e (t * ℓ e) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  rcases ht.2.eq_or_lt with rfl | h1
  · simp
  · rw [Multigraph.char_of_mem ⟨h0, h1⟩]
    rfl

theorem continuous_ofRealization : Continuous (ofRealization Γ ℓ) :=
  Multigraph.continuous_of_continuousOn (g := fun e t => point Γ ℓ e (t * ℓ e))
    (fun e => by fun_prop) fun e _ ht => ofRealization_char e ht

private theorem div_mem_Ioo {e : E} {t : ℝ} (ht : t ∈ Ioo 0 (ℓ e : ℝ)) :
    t / ℓ e ∈ Ioo (0 : ℝ) 1 ∧ t / ℓ e * ℓ e = t := by
  have h : (0 : ℝ) < ℓ e := ht.1.trans ht.2
  exact ⟨⟨div_pos ht.1 h, (div_lt_one h).2 ht.2⟩, div_mul_cancel₀ _ h.ne'⟩

theorem ofRealization_char_div (e : E) {t : ℝ} (ht : t ∈ Ioo 0 (ℓ e : ℝ)) :
    ofRealization Γ ℓ (Γ.char e (t / ℓ e)) = point Γ ℓ e t := by
  rw [ofRealization_char e (Ioo_subset_Icc_self (div_mem_Ioo ht).1), (div_mem_Ioo ht).2]

theorem surjective_ofRealization : Function.Surjective (ofRealization Γ ℓ) := by
  intro x
  rcases eq_vertex_or_eq_point x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
  · exact ⟨.vertex v, rfl⟩
  · exact ⟨_, ofRealization_char_div e ht⟩

/-- **There are no additional identifications**: the map from the topological realization to the
metric graph is bijective if the lengths of the edges at each vertex are bounded below. -/
theorem bijective_ofRealization (h : HasLengthsBoundedBelow Γ ℓ) :
    Function.Bijective (ofRealization Γ ℓ) := by
  have hmem (e : E) (t : Ioo (0 : ℝ) 1) : (t : ℝ) * ℓ e ∈ Ioo 0 (ℓ e : ℝ) := by
    have h0 : (0 : ℝ) < ℓ e := h.pos e
    exact ⟨mul_pos t.2.1 h0, mul_lt_of_lt_one_left h0 t.2.2⟩
  refine ⟨fun x y hxy => ?_, surjective_ofRealization⟩
  cases x with
  | vertex u =>
    cases y with
    | vertex v => exact congrArg _ (vertex_injective h hxy)
    | edge e t => exact absurd hxy.symm (point_ne_vertex (hmem e t) u)
  | edge e s =>
    cases y with
    | vertex v => exact absurd hxy (point_ne_vertex (hmem e s) v)
    | edge e' t =>
      obtain ⟨rfl, h1⟩ := (point_eq_point_iff (hmem e s) (hmem e' t)).1 hxy
      have h0 : (ℓ e : ℝ) ≠ 0 := (NNReal.coe_pos.2 (h.pos e)).ne'
      rw [Subtype.ext (mul_right_cancel₀ h0 h1)]

/-- For locally finite graphs with positive lengths the map from the topological realization to the
metric graph is open. -/
theorem isOpenMap_ofRealization (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e) :
    IsOpenMap (ofRealization Γ ℓ) := by
  refine IsOpenMap.of_nhds_le fun x A hA => ?_
  rw [mem_map] at hA
  rcases Multigraph.eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
  · -- Near a vertex: a minimum over the finitely many edges at the vertex.
    obtain ⟨ε, hε, hε'⟩ := hfin.hasLengthsBoundedBelow hpos v
    have h1 (p : E × Bool) (hp : Γ.ends p.1 p.2 = v) : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 (ℓ p.1 : ℝ),
        |t - endParam ℓ p.1 p.2| < δ → point Γ ℓ p.1 t ∈ A := by
      have hL : (0 : ℝ) < ℓ p.1 := hpos p.1
      have h2 : (fun t : ℝ => ofRealization Γ ℓ (Γ.char p.1 (t / ℓ p.1))) ⁻¹' A ∈
          𝓝 (endParam ℓ p.1 p.2) := by
        refine ((Multigraph.continuous_char p.1).comp (continuous_id.div_const
          (ℓ p.1 : ℝ))).continuousAt.preimage_mem_nhds (t := ofRealization Γ ℓ ⁻¹' A) ?_
        convert hA using 2
        rw [← hp]
        obtain ⟨e, _ | _⟩ := p
        · simp
        · simp [div_self hL.ne']
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
      refine ⟨δ, hδ, fun t ht ht' => ?_⟩
      have h4 : ofRealization Γ ℓ (Γ.char p.1 (t / ℓ p.1)) ∈ A :=
        h3 (by rwa [mem_ball, Real.dist_eq])
      rwa [ofRealization_char_div p.1 ht] at h4
    choose! δ hδ hδA using h1
    obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ ∀ p : E × Bool, Γ.ends p.1 p.2 = v → η ≤ δ p := by
      rcases eq_empty_or_nonempty {p : E × Bool | Γ.ends p.1 p.2 = v} with he | he
      · exact ⟨1, one_pos, fun p hp => (he.subset hp).elim⟩
      · obtain ⟨p, hp, hp'⟩ := exists_min_image _ δ (hfin v) he
        exact ⟨δ p, hδ p hp, hp'⟩
    refine mem_of_superset (eball_mem_nhds _ (lt_min (ENNReal.coe_pos.2 hε)
      (ENNReal.ofReal_pos.2 hη))) fun x hx => ?_
    rw [mem_eball, edist_comm] at hx
    rcases eq_vertex_or_exists_of_edist_lt hε' (hx.trans_le (min_le_left _ _)) with
      rfl | ⟨e, b, t, ht, hb, rfl, h3⟩
    · exact mem_of_mem_nhds (x := Multigraph.vertex v) hA
    · have h4 := hx.trans_le (min_le_right _ _)
      rw [ofRealization_vertex, h3, ENNReal.ofReal_lt_ofReal_iff hη] at h4
      exact hδA (e, b) hb t ht (h4.trans_le (hη' (e, b) hb))
  · -- Near a point of the interior of an edge.
    have hL : (0 : ℝ) < ℓ e := hpos e
    have hs' : s * ℓ e ∈ Ioo 0 (ℓ e : ℝ) := ⟨mul_pos hs.1 hL, mul_lt_of_lt_one_left hL hs.2⟩
    rw [ofRealization_char e (Ioo_subset_Icc_self hs)]
    have h2 : (fun t : ℝ => ofRealization Γ ℓ (Γ.char e (t / ℓ e))) ⁻¹' A ∈ 𝓝 (s * ℓ e) := by
      refine ((Multigraph.continuous_char e).comp
        (continuous_id.div_const (ℓ e : ℝ))).continuousAt.preimage_mem_nhds
          (t := ofRealization Γ ℓ ⁻¹' A) ?_
      simpa [mul_div_cancel_right₀ _ hL.ne'] using hA
    refine mem_of_superset (image_point_mem_nhds hs' h2) ?_
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    rwa [mem_preimage, ofRealization_char_div e ht] at ht'

variable (Γ ℓ) in
/-- **The metric graph and the topological graph**: for a locally finite graph with positive lengths
the metric graph is homeomorphic to the topological realization (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 3.2.12). -/
def realizationHomeomorph (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e) :
    Γ.Realization ≃ₜ MetricGraph Γ ℓ :=
  Equiv.toHomeomorphOfContinuousOpen
    (.ofBijective _ (bijective_ofRealization (hfin.hasLengthsBoundedBelow hpos)))
    continuous_ofRealization (isOpenMap_ofRealization hfin hpos)

@[simp] theorem realizationHomeomorph_apply (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e)
    (x : Γ.Realization) : realizationHomeomorph Γ ℓ hfin hpos x = ofRealization Γ ℓ x := rfl

theorem continuous_edgePiece (e : E) : Continuous (edgePiece V ℓ e) :=
  (lipschitzWith_edgePiece e).continuous

theorem continuous_pieceMap {X : Type*} [TopologicalSpace X] {f : V → X} {g : E → ℝ → X}
    (hg : ∀ e, ContinuousOn (g e) (Icc 0 (ℓ e))) : Continuous (pieceMap (ℓ := ℓ) f g) := by
  suffices Continuous (pieceMap (ℓ := ℓ) f g ∘ DisjointUnion.homeomorph.symm) by
    simpa [Function.comp_assoc] using this.comp DisjointUnion.homeomorph.continuous
  refine continuous_sigma fun i => ?_
  rcases i with v | e
  · exact continuous_const
  · exact (hg e).domRestrict

variable (Γ ℓ) in
/-- The map from the topological realization to the topological quotient of the disjoint union of
the points and segments. -/
def realizationToQuot : Γ.Realization → Quot (endRel Γ ℓ)
  | .vertex v => Quot.mk _ (vertexPiece V ℓ v)
  | .edge e t => Quot.mk _ (edgePiece V ℓ e (t * ℓ e))

theorem realizationToQuot_char (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    realizationToQuot Γ ℓ (Γ.char e t) = Quot.mk _ (edgePiece V ℓ e (t * ℓ e)) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [Multigraph.char_zero, zero_mul]
    exact (Quot.sound (endRel.mk e false)).symm
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [Multigraph.char_one, one_mul]
    exact (Quot.sound (endRel.mk e true)).symm
  · rw [Multigraph.char_of_mem ⟨h0, h1⟩]
    rfl

variable (Γ) in
/-- **The topological realization is the topological quotient**: for positive lengths the quotient
space of the disjoint union of the points and segments by the gluing relation is homeomorphic to the
realization of the graph. -/
def quotHomeomorph (hpos : ∀ e, 0 < ℓ e) : Quot (endRel Γ ℓ) ≃ₜ Γ.Realization where
  toFun := Quot.lift (pieceMap Multigraph.vertex fun e t => Γ.char e (t / ℓ e)) (by
    rintro _ _ ⟨e, b⟩
    have hL : (ℓ e : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hpos e)).ne'
    rw [pieceMap_edgePiece _ _ e (endParam_mem e b)]
    cases b
    · simp [pieceMap, vertexPiece, DisjointUnion.mk]
    · simp [pieceMap, vertexPiece, DisjointUnion.mk, div_self hL])
  invFun := realizationToQuot Γ ℓ
  left_inv := by
    rintro ⟨⟨v | e, t⟩⟩
    · have h : t = leftEnd (pieceLength V ℓ) (.inl v) := Subsingleton.elim (α := Icc (0 : ℝ) 0) _ _
      subst h
      rfl
    · have hL : (0 : ℝ) < ℓ e := hpos e
      have ht : (t.1 : ℝ) ≤ ℓ e := t.2.2
      refine (realizationToQuot_char e ⟨div_nonneg t.2.1 hL.le, (div_le_one hL).2 ht⟩).trans ?_
      rw [div_mul_cancel₀ _ hL.ne', edgePiece_of_mem e t.2]
      rfl
  right_inv := by
    rintro (v | ⟨e, t⟩)
    · rfl
    · have hL : (0 : ℝ) < ℓ e := hpos e
      change pieceMap _ _ (edgePiece V ℓ e (t * ℓ e)) = _
      rw [pieceMap_edgePiece _ _ e ⟨mul_nonneg t.2.1.le hL.le,
        mul_le_of_le_one_left hL.le t.2.2.le⟩, mul_div_cancel_right₀ _ hL.ne',
        Multigraph.char_of_mem t.2]
  continuous_toFun := continuous_quot_lift _ <| continuous_pieceMap fun e =>
    ((Multigraph.continuous_char e).comp (continuous_id.div_const _)).continuousOn
  continuous_invFun := by
    exact Multigraph.continuous_of_continuousOn
      (g := fun e t => Quot.mk _ (edgePiece V ℓ e (t * ℓ e)))
      (fun e => (continuous_quot_mk.comp ((continuous_edgePiece e).comp
        (continuous_id.mul_const _))).continuousOn) fun e t ht => realizationToQuot_char e ht

/-- **The metric and the topological quotient**: for a locally finite graph with positive lengths
the canonical map from the topological quotient of the disjoint union of points and segments to the
metric graph is a homeomorphism (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 3.2.12). -/
theorem isHomeomorph_ofQuot (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e) :
    IsHomeomorph (MetricQuotient.ofQuot (r := endRel Γ ℓ)) := by
  convert ((quotHomeomorph Γ hpos).trans (realizationHomeomorph Γ ℓ hfin hpos)).isHomeomorph
  refine funext fun q => ?_
  obtain ⟨x, rfl⟩ := (quotHomeomorph Γ hpos).symm.surjective q
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, realizationHomeomorph_apply]
  cases x <;> rfl

/-- **There are no additional identifications**: if the lengths of the edges at each vertex are
bounded below, then the metric graph has the same points as the topological quotient of the disjoint
union of points and segments. -/
theorem bijective_ofQuot (h : HasLengthsBoundedBelow Γ ℓ) :
    Function.Bijective (MetricQuotient.ofQuot (r := endRel Γ ℓ)) := by
  have h1 : MetricQuotient.ofQuot (r := endRel Γ ℓ) ∘ (quotHomeomorph Γ h.pos).symm =
      ofRealization Γ ℓ := funext fun x => by cases x <;> rfl
  rw [← (quotHomeomorph Γ h.pos).symm.bijective.of_comp_iff, h1]
  exact bijective_ofRealization h

/-- **The topology is the quotient topology only for locally finite graphs.** Suppose that the
lengths of the edges at each vertex are bounded below. The canonical map from the topological
quotient of the disjoint union of points and segments to the metric graph is a homeomorphism if and
only if the graph is locally finite. -/
theorem isHomeomorph_ofQuot_iff (h : HasLengthsBoundedBelow Γ ℓ) :
    IsHomeomorph (MetricQuotient.ofQuot (r := endRel Γ ℓ)) ↔ IsLocallyFinite Γ := by
  refine ⟨fun hh v => ?_, fun hfin => isHomeomorph_ofQuot hfin h.pos⟩
  by_contra hinf
  -- Infinitely many different edges have the end `v`.
  have hinf' : {e : E | ∃ b, Γ.ends e b = v}.Infinite := fun hf => hinf <|
    (hf.prod (finite_univ (α := Bool))).subset fun p hp => ⟨⟨p.2, hp⟩, mem_univ _⟩
  let e : ℕ ↪ E := (hinf'.natEmbedding _).trans (.subtype _)
  have he (n : ℕ) : ∃ b, Γ.ends (e n) b = v := (hinf'.natEmbedding _ n).2
  choose b hb using he
  obtain ⟨ε, hε, hle⟩ := h v
  -- Choose a point on each of these edges such that the distances to `v` tend to `0`.
  let δ : ℕ → ℝ := fun n => ε / 2 * (1 / ((n : ℝ) + 1))
  have hε' : (0 : ℝ) < ε := hε
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hδ' (n : ℕ) : δ n < ℓ (e n) := by
    have h1 : (ε : ℝ) ≤ ℓ (e n) := hle (e n) (b n) (hb n)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    have h3 : δ n ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  let t : ℕ → ℝ := fun n => if b n then ℓ (e n) - δ n else δ n
  have ht (n : ℕ) : t n ∈ Ioo 0 (ℓ (e n) : ℝ) := by
    simp only [t]
    split_ifs
    · exact ⟨by linarith [hδ' n], by linarith [hδ n]⟩
    · exact ⟨hδ n, hδ' n⟩
  have hdist (n : ℕ) : edist (point Γ ℓ (e n) (t n)) (vertex Γ ℓ v) ≤ ENNReal.ofReal (δ n) := by
    rw [edist_comm, ← hb n]
    refine (edist_vertex_point_le _ _ _).trans (le_of_eq ?_)
    simp only [t, endParam]
    split_ifs
    · rw [abs_of_nonpos (by linarith [hδ n]), neg_sub, sub_sub_cancel]
    · rw [sub_zero, abs_of_pos (hδ n)]
  have hlim : Tendsto (fun n => point Γ ℓ (e n) (t n)) atTop (𝓝 (vertex Γ ℓ v)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hdist
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((ε : ℝ) / 2)
    rw [mul_zero] at h1
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
  -- The set of these points is closed in the topological quotient.
  have hclosed : IsClosed (range fun n => point Γ ℓ (e n) (t n)) := by
    rw [← (hh.homeomorph _).isClosed_preimage]
    refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
    rw [← DisjointUnion.homeomorph.symm.isClosed_preimage, isClosed_sigma_iff]
    refine fun i => Set.Subsingleton.isClosed ?_
    rcases i with w | e'
    · have h0 (x : Icc (0 : ℝ) (0 : ℝ≥0)) : (x : ℝ) = 0 := le_antisymm x.2.2 x.2.1
      exact fun x _ y _ => Subtype.ext ((h0 x).trans (h0 y).symm)
    · -- Only one of the points lies on the edge `e'`.
      have key (x : Icc (0 : ℝ) (ℓ e')) (n : ℕ) (hx : point Γ ℓ (e n) (t n) = point Γ ℓ e' x) :
          e n = e' ∧ t n = x := by
        rcases eq_or_lt_of_le x.2.1 with h0 | h0
        · rw [← h0, point_zero] at hx
          exact absurd hx (point_ne_vertex (ht n) _)
        rcases eq_or_lt_of_le x.2.2 with h1 | h1
        · rw [h1, point_length] at hx
          exact absurd hx (point_ne_vertex (ht n) _)
        exact (point_eq_point_iff (ht n) ⟨h0, h1⟩).1 hx
      rintro (x : Icc (0 : ℝ) (ℓ e')) ⟨n, hn⟩ (y : Icc (0 : ℝ) (ℓ e')) ⟨m, hm⟩
      have hmk (x : Icc (0 : ℝ) (ℓ e')) : point Γ ℓ e' x = MetricQuotient.mk _ (.mk (.inr e') x) :=
        congrArg _ (edgePiece_of_mem e' x.2)
      have h1 := key x n (hn.trans (hmk x).symm)
      have h2 := key y m (hm.trans (hmk y).symm)
      obtain rfl : n = m := e.injective (h1.1.trans h2.1.symm)
      exact Subtype.ext (h1.2.symm.trans h2.2)
  obtain ⟨n, hn⟩ := hclosed.mem_of_tendsto hlim (.of_forall fun n => mem_range_self n)
  exact point_ne_vertex (ht n) v hn

/-! ### Completeness -/

/-- **A metric graph is complete** if all lengths are at least some `ε > 0`. -/
theorem completeSpace {ε : ℝ≥0} (hε : 0 < ε) (h : ∀ e, ε ≤ ℓ e) :
    CompleteSpace (MetricGraph Γ ℓ) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' := EMetric.cauchySeq_iff.1 hu
  by_cases hcase : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∀ v, δ ≤ edist (u n) (vertex Γ ℓ v)
  · -- The sequence stays away from the vertices, so it stays in one edge.
    obtain ⟨δ, hδ, h1⟩ := hcase
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 h1
    obtain ⟨N₂, hN₂⟩ := hu' δ hδ
    set N := max N₁ N₂
    have h2 := hN₁ N (le_max_left _ _)
    obtain ⟨e, s, hs, hs'⟩ := (eq_vertex_or_eq_point (u N)).resolve_left fun ⟨v, hv⟩ => by
      have := h2 v
      rw [hv, edist_self] at this
      exact this.not_gt hδ
    have hs1 := Ioo_subset_Icc_self hs
    have h3 : δ ≤ ENNReal.ofReal (min s (ℓ e - s)) := by
      rcases min_choice s (ℓ e - s) with h | h
      · rw [h]
        have h4 := (h2 (Γ.ends e false)).trans (edist_comm _ (u N) ▸
          hs' ▸ edist_vertex_point_le (Γ := Γ) e s false)
        rwa [endParam_false, sub_zero, abs_of_pos hs.1] at h4
      · rw [h]
        have h4 := (h2 (Γ.ends e true)).trans (edist_comm _ (u N) ▸
          hs' ▸ edist_vertex_point_le (Γ := Γ) e s true)
        rwa [endParam_true, abs_sub_comm, abs_of_pos (sub_pos.2 hs.2)] at h4
    have hK : IsCompact (point Γ ℓ e '' Icc 0 (ℓ e)) :=
      isCompact_Icc.image (continuous_point e)
    have h4 (n : ℕ) (hn : N ≤ n) : u n ∈ point Γ ℓ e '' Icc 0 (ℓ e) := by
      have h5 := hN₂ N (le_max_right _ _) n ((le_max_right _ _).trans hn)
      rw [hs'] at h5
      obtain ⟨t, ht, h6, -⟩ := exists_eq_point_of_edist_lt hs1 (h5.trans_le h3)
      exact ⟨t, Ioo_subset_Icc_self ht, h6.symm⟩
    obtain ⟨p, -, hp⟩ := cauchySeq_tendsto_of_isComplete hK.isComplete
      (u := fun n => u (n + N)) (fun n => h4 _ (Nat.le_add_left _ _))
      (hu.comp_tendsto (tendsto_add_atTop_nat N))
    exact ⟨p, (tendsto_add_atTop_iff_nat N).1 hp⟩
  · -- There are points of the sequence near vertices, and these vertices agree.
    push Not at hcase
    have hε3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
    obtain ⟨N, hN⟩ := hu' _ hε3
    obtain ⟨n, hn, v, hv⟩ := (frequently_atTop.1 (hcase _ hε3)) N
    refine ⟨vertex Γ ℓ v, EMetric.tendsto_atTop.2 fun δ hδ => ?_⟩
    obtain ⟨N', hN'⟩ := hu' _ (ENNReal.half_pos hδ.ne')
    obtain ⟨m, hm, w, hw⟩ := (frequently_atTop.1
      (hcase _ (lt_min hε3 (ENNReal.half_pos hδ.ne')))) (max N N')
    have hvw : v = w := by
      by_contra hvw
      refine (le_vertexEDist_of_ne (Γ := Γ) (ℓ := ℓ) (fun e _ _ => h e) hvw).not_gt ?_
      rw [← edist_vertex_vertex]
      calc edist (vertex Γ ℓ v) (vertex Γ ℓ w)
          ≤ edist (vertex Γ ℓ v) (u n) + edist (u n) (u m) + edist (u m) (vertex Γ ℓ w) :=
            edist_triangle4 _ _ _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by
            refine ENNReal.add_lt_add (ENNReal.add_lt_add ?_ ?_) (hw.trans_le (min_le_left _ _))
            · rwa [edist_comm]
            · exact hN n hn m ((le_max_left _ _).trans hm)
        _ = ε := ENNReal.add_thirds _
    subst hvw
    refine ⟨N', fun k hk => ?_⟩
    calc edist (u k) (vertex Γ ℓ v) ≤ edist (u k) (u m) + edist (u m) (vertex Γ ℓ v) :=
          edist_triangle _ _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add (hN' k hk m ((le_max_right _ _).trans hm))
          (hw.trans_le (min_le_right _ _))
      _ = δ := ENNReal.add_halves _

instance instCompleteSpaceConst {c : ℝ≥0} [hc : NeZero c] :
    CompleteSpace (MetricGraph Γ fun _ => c) :=
  completeSpace (pos_iff_ne_zero.2 hc.out) fun _ => le_rfl

/-! ### Compactness -/

/-- **A locally finite metric graph** with positive lengths is locally compact. -/
theorem locallyCompactSpace (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e) :
    LocallyCompactSpace (MetricGraph Γ ℓ) := by
  have hK (e : E) : IsCompact (point Γ ℓ e '' Icc 0 (ℓ e)) :=
    isCompact_Icc.image (continuous_point e)
  suffices WeaklyLocallyCompactSpace (MetricGraph Γ ℓ) from inferInstance
  refine ⟨fun x => ?_⟩
  rcases eq_vertex_or_eq_point x with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
  · obtain ⟨ε, hε, hε'⟩ := hfin.hasLengthsBoundedBelow hpos v
    refine ⟨insert (vertex Γ ℓ v) (⋃ p ∈ {p : E × Bool | Γ.ends p.1 p.2 = v},
      point Γ ℓ p.1 '' Icc 0 (ℓ p.1)), ((hfin v).isCompact_biUnion fun p _ => hK p.1).insert _,
      mem_of_superset (eball_mem_nhds _ (ENNReal.coe_pos.2 hε)) fun x hx => ?_⟩
    rw [mem_eball, edist_comm] at hx
    rcases eq_vertex_or_exists_of_edist_lt hε' hx with rfl | ⟨e, b, t, ht, hb, rfl, -⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_biUnion (show (e, b) ∈ {p : E × Bool | _} from hb)
        ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
  · exact ⟨_, hK e, mem_of_superset ((isOpen_openEdge e).mem_nhds (mem_image_of_mem _ hs))
      (image_mono Ioo_subset_Icc_self)⟩

/-- **Compact balls**: in a locally finite metric graph all of whose edges have length at least some
`ε > 0`, the closed balls of finite radius are compact. -/
theorem isCompact_closedEBall (hfin : IsLocallyFinite Γ) {ε : ℝ≥0} (hε : 0 < ε)
    (h : ∀ e, ε ≤ ℓ e) (x : MetricGraph Γ ℓ) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    IsCompact (closedEBall x r) :=
  have := completeSpace (Γ := Γ) hε h
  have := locallyCompactSpace hfin fun e => hε.trans_le (h e)
  isCompact_closedEBall_of_completeSpace x hr

/-- **Shortest paths in locally finite metric graphs** all of whose edges have length at least some
`ε > 0`. -/
theorem isStrictlyIntrinsic_of_isLocallyFinite (hfin : IsLocallyFinite Γ) {ε : ℝ≥0} (hε : 0 < ε)
    (h : ∀ e, ε ≤ ℓ e) : IsStrictlyIntrinsic (MetricGraph Γ ℓ) :=
  have := completeSpace (Γ := Γ) hε h
  have := locallyCompactSpace hfin fun e => hε.trans_le (h e)
  isStrictlyIntrinsic_of_completeSpace

/-- A finite metric graph is compact. -/
instance [Finite V] [Finite E] : CompactSpace (MetricGraph Γ ℓ) := inferInstance

/-- **Compact metric graphs.** Let the lengths of the edges at each vertex be bounded below by a
positive number. Then the metric graph is compact if and only if the graph is finite. -/
theorem compactSpace_iff (h : HasLengthsBoundedBelow Γ ℓ) :
    CompactSpace (MetricGraph Γ ℓ) ↔ Finite V ∧ Finite E := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun ⟨_, _⟩ => inferInstance⟩
  · by_contra hV
    rw [not_finite_iff_infinite] at hV
    obtain ⟨x, hx⟩ := (infinite_range_of_injective (vertex_injective h)).exists_accPt_principal
    rw [accPt_iff_nhds] at hx
    rcases eq_vertex_or_eq_point x with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
    · obtain ⟨ε, hε, hε'⟩ := h v
      obtain ⟨_, ⟨h1, w, rfl⟩, hne⟩ := hx _ (eball_mem_nhds _ (ENNReal.coe_pos.2 hε))
      rw [mem_eball, edist_comm, edist_vertex_vertex] at h1
      exact (le_vertexEDist_of_ne hε' fun h => hne (h ▸ rfl)).not_gt h1
    · obtain ⟨_, ⟨⟨t, ht, h1⟩, w, rfl⟩, -⟩ :=
        hx _ ((isOpen_openEdge e).mem_nhds (mem_image_of_mem _ hs))
      exact point_ne_vertex ht w h1
  · by_contra hE
    rw [not_finite_iff_infinite] at hE
    have hmid (e : E) : (ℓ e / 2 : ℝ) ∈ Ioo 0 (ℓ e : ℝ) := by
      have h0 : (0 : ℝ) < ℓ e := h.pos e
      exact ⟨half_pos h0, half_lt_self h0⟩
    have hinj : Function.Injective fun e => point Γ ℓ e (ℓ e / 2) := fun e e' hee =>
      ((point_eq_point_iff (hmid e) (hmid e')).1 hee).1
    obtain ⟨x, hx⟩ := (infinite_range_of_injective hinj).exists_accPt_principal
    rw [accPt_iff_nhds] at hx
    rcases eq_vertex_or_eq_point x with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
    · obtain ⟨ε, hε, hε'⟩ := h v
      have hε2 : (0 : ℝ≥0∞) < (ε / 2 : ℝ≥0) := ENNReal.coe_pos.2 (half_pos hε)
      obtain ⟨_, ⟨h1, e, rfl⟩, hne⟩ := hx _ (eball_mem_nhds _ hε2)
      rw [mem_eball, edist_comm] at h1
      have h2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤ ε := ENNReal.coe_le_coe.2 (half_le_self zero_le)
      rcases eq_vertex_or_exists_of_edist_lt hε' (h1.trans_le h2) with h3 |
        ⟨e', b, t, ht, hb, h3, h4⟩
      · exact point_ne_vertex (hmid e) v h3
      · obtain ⟨rfl, rfl⟩ := (point_eq_point_iff (hmid e) ht).1 h3
        have h5 : |(ℓ e : ℝ) / 2 - endParam ℓ e b| = ℓ e / 2 := by
          have h0 : (0 : ℝ) ≤ ℓ e := NNReal.coe_nonneg _
          cases b
          · rw [endParam_false, sub_zero, abs_of_nonneg (by linarith)]
          · rw [endParam_true, abs_sub_comm, abs_of_nonneg (by linarith)]
            ring
        rw [h4, h5, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff
          (NNReal.coe_pos.2 (half_pos hε))] at h1
        have h6 : (ε : ℝ) ≤ ℓ e := hε' e b hb
        rw [NNReal.coe_div, NNReal.coe_ofNat] at h1
        linarith
    · obtain ⟨_, ⟨⟨t, ht, h1⟩, e', rfl⟩, hne⟩ := hx _ (image_point_mem_nhds (Γ := Γ) hs
        (A := {t | t = s ∨ t ≠ ℓ e / 2}) (by
          by_cases hs2 : s = ℓ e / 2
          · refine mem_of_superset univ_mem fun t _ => ?_
            rw [hs2]
            exact em _
          · exact mem_of_superset (isOpen_ne.mem_nhds hs2) fun t ht => .inr ht))
      obtain ⟨rfl, h2⟩ := (point_eq_point_iff ht.1 (hmid e')).1 h1
      rcases ht.2 with h3 | h3
      · exact hne (h1 ▸ h3 ▸ rfl)
      · exact h3 h2

/-! ### Connectedness -/

/-- **A metric graph is connected if and only if the graph is connected.** -/
theorem connectedSpace_iff : ConnectedSpace (MetricGraph Γ ℓ) ↔ IsConnected Γ := by
  constructor
  · intro _
    refine ⟨?_, forall_edist_ne_top_iff.1 fun x y =>
      edist_ne_top_of_isPreconnected (isPreconnected_univ (α := MetricGraph Γ ℓ)) (mem_univ x)
        (mem_univ y)⟩
    obtain ⟨x⟩ : Nonempty (MetricGraph Γ ℓ) := inferInstance
    obtain ⟨v, -⟩ := exists_edist_vertex_ne_top x
    exact ⟨v⟩
  · intro h
    have := h.nonempty
    have : PathConnectedSpace (MetricGraph Γ ℓ) := ⟨inferInstance, fun x y =>
      joined_of_edist_ne_top (edist_ne_top h.exists_isWalk x y)⟩
    infer_instance

end TopComb.MetricGraphs.MetricGraph

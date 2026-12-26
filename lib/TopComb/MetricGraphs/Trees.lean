module

public import TopComb.GromovHyperbolic.RealTrees
public import TopComb.GromovHyperbolic.WeightedTrees
public import TopComb.MetricGraphs.SimpleGraphs
public import TopComb.MetricGraphs.Topology

/-!
# Metric trees

* `IsTree.vertexEDist_eq_add`, `IsTree.exists_vertexEDist_eq_add`: distances in a tree. For an edge
  and a vertex, the distances of the vertex to the two ends differ by the length of the edge.
* `MetricGraph.isRealTree`: the metric graph of a tree is a real tree, for any lengths of the edges.
* `MetricGraph.isRealTree_iff`: a connected metric graph with positive lengths is a real tree if and
  only if the graph is a tree. There is no condition on the number of edges, and the lengths may
  have the infimum `0`.
* `not_isEmbedding_circle`: a topological tree contains no subset that is homeomorphic to the
  circle.

## Implementation notes

The vertices of a tree with the path distance form a `0`-hyperbolic space, so they embed
isometrically into a real tree. The extension of this map to the edges is an isometric embedding of
the metric graph.
-/

@[expose] public section

noncomputable section

open Set TauCeti Metric TopComb.LengthStructures TopComb.GromovHyperbolic
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGraphs

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0} {v : V} {e e' : E} {b : Bool}

/-! ### Distances in a tree -/

private theorem exists_eq_append {L : List (E × Bool)} (h : ∃ c, (e, c) ∈ L) :
    ∃ L₁ c L₂, L = L₁ ++ (e, c) :: L₂ ∧ ∀ c, (e, c) ∉ L₁ := by
  induction L with
  | nil => simp at h
  | cons q L ih =>
    by_cases hq : q.1 = e
    · exact ⟨[], q.2, L, by simp [← hq], by simp⟩
    · obtain ⟨c, hc⟩ := h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd rfl hq
      · obtain ⟨L₁, c', L₂, rfl, h1⟩ := ih ⟨c, hc⟩
        refine ⟨q :: L₁, c', L₂, rfl, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hq rfl
        · exact h1 c hc

/-- If every walk from `v` to the end `b` of the edge `e` uses `e`, then the distances from `v` to
the ends of `e` differ by the length of `e`. -/
theorem vertexEDist_eq_add (h : ∀ L, IsWalk Γ v L (Γ.ends e b) → ∃ c, (e, c) ∈ L) :
    vertexEDist Γ ℓ v (Γ.ends e b) = vertexEDist Γ ℓ v (Γ.ends e !b) + ℓ e := by
  refine le_antisymm ((vertexEDist_triangle _ (Γ.ends e !b) _).trans
    (add_le_add le_rfl (by simpa using vertexEDist_ends_le (Γ := Γ) (ℓ := ℓ) e !b)))
    (le_vertexEDist_iff.2 fun L hL => ?_)
  obtain ⟨L₁, c, L₂, rfl, h1⟩ := exists_eq_append (h L hL)
  obtain ⟨w, hw, rfl, -⟩ := isWalk_append.1 hL
  have hc : c = !b := by
    refine Bool.eq_not_of_ne fun hc => ?_
    subst hc
    obtain ⟨c', hc'⟩ := h L₁ hw
    exact h1 c' hc'
  subst hc
  rw [walkLength_append, walkLength_cons, ← add_assoc, ENNReal.coe_add, ENNReal.coe_add]
  exact (add_le_add hw.vertexEDist_le le_rfl).trans le_self_add

/-- In a tree, one of the ends of an edge can be reached from a given vertex only through the
edge. -/
theorem IsTree.exists_forall_mem (h : IsTree Γ) (v : V) (e : E) :
    ∃ b, ∀ L, IsWalk Γ v L (Γ.ends e b) → ∃ c, (e, c) ∈ L := by
  by_contra! hc
  obtain ⟨L₀, h0, h0'⟩ := hc false
  obtain ⟨L₁, h1, h1'⟩ := hc true
  obtain ⟨c, hc⟩ := h.mem_of_isWalk e _ (h0.reverse.append h1)
  rcases List.mem_append.1 hc with hc | hc
  · exact h0' _ (mem_reverseWalk.1 hc)
  · exact h1' _ hc

/-- **The distances from a vertex of a tree to the ends of an edge** differ by the length of the
edge. -/
theorem IsTree.vertexEDist_eq_add (h : IsTree Γ) (v : V) (e : E) :
    ∃ b, vertexEDist Γ ℓ v (Γ.ends e b) = vertexEDist Γ ℓ v (Γ.ends e !b) + ℓ e :=
  let ⟨b, hb⟩ := h.exists_forall_mem v e
  ⟨b, MetricGraphs.vertexEDist_eq_add hb⟩

/-- The ends of an edge of a tree have the distance `ℓ e`. -/
theorem IsTree.vertexEDist_ends (h : IsTree Γ) (e : E) :
    vertexEDist Γ ℓ (Γ.ends e false) (Γ.ends e true) = ℓ e := by
  simpa using MetricGraphs.vertexEDist_eq_add (ℓ := ℓ) (h.mem_of_isWalk e)

/-- **Two different edges of a tree**: for suitable ends of the edges, the shortest walk between
them consists of the two edges and a shortest walk between the other ends. -/
theorem IsTree.exists_vertexEDist_eq_add (h : IsTree Γ) (hee : e ≠ e') :
    ∃ b b', vertexEDist Γ ℓ (Γ.ends e b) (Γ.ends e' b') =
      ℓ e + vertexEDist Γ ℓ (Γ.ends e !b) (Γ.ends e' !b') + ℓ e' := by
  have key {e e' : E} (hee : e ≠ e') : ∃ b, ∀ c, vertexEDist Γ ℓ (Γ.ends e' c) (Γ.ends e b) =
      vertexEDist Γ ℓ (Γ.ends e' c) (Γ.ends e !b) + ℓ e := by
    obtain ⟨b, hb⟩ := h.exists_forall_mem (Γ.ends e' false) e
    refine ⟨b, fun c => MetricGraphs.vertexEDist_eq_add fun L hL => ?_⟩
    cases c
    · exact hb L hL
    · obtain ⟨c, hc⟩ := hb ((e', false) :: L) ⟨rfl, hL⟩
      rcases List.mem_cons.1 hc with hc | hc
      · exact absurd (congrArg Prod.fst hc) hee
      · exact ⟨c, hc⟩
  obtain ⟨b, hb⟩ := key hee
  obtain ⟨b', hb'⟩ := key hee.symm
  refine ⟨b, b', ?_⟩
  rw [hb' b, vertexEDist_comm, hb, vertexEDist_comm, add_comm (ℓ e : ℝ≥0∞)]

namespace MetricGraph

/-! ### The vertices of a tree -/

/-- The distances of the vertices of a tree are given by the paths, in the sense of
`GromovHyperbolic.IsTreeDist`. -/
theorem isTreeDist (h : IsTree Γ) : IsTreeDist (toSimpleGraph Γ)
    (Sym2.lift ⟨fun u v => (vertexEDist Γ ℓ u v).toReal, fun u v =>
      congrArg _ (vertexEDist_comm u v)⟩)
    fun u v => (vertexEDist Γ ℓ u v).toReal := by
  have hG := (isTree_iff_of_isSimple h.isSimple).1 h
  refine ⟨hG, fun e => ?_, fun u v p hp => ?_⟩
  · induction e using Sym2.ind with
    | h u v => exact ENNReal.toReal_nonneg
  · induction p with
    | nil => simp
    | @cons u u' v hadj p ih =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, ih hp.1, Sym2.lift_mk,
        ← ENNReal.toReal_add (h.vertexEDist_ne_top _ _) (h.vertexEDist_ne_top _ _)]
      congr 1
      obtain ⟨-, e, b, rfl, rfl⟩ := toSimpleGraph_adj.1 hadj
      have he : vertexEDist Γ ℓ (Γ.ends e b) (Γ.ends e !b) = ℓ e := by
        cases b
        · exact h.vertexEDist_ends e
        · exact (vertexEDist_comm _ _).trans (h.vertexEDist_ends e)
      obtain ⟨L, hL, -, hmem⟩ := exists_isWalk_of_walk p
      have hL' (c : Bool) : (e, c) ∉ L := fun hc => hp.2 (by
        have h1 := hmem e c hc
        cases b
        · exact p.fst_mem_support_of_mem_edges h1
        · exact p.snd_mem_support_of_mem_edges h1)
      obtain ⟨b', hb'⟩ := h.exists_forall_mem v e
      have hbb : b' = b := by
        by_contra hbb
        have hbb : b' = !b := Bool.eq_not_of_ne hbb
        subst hbb
        obtain ⟨c, hc⟩ := hb' _ hL.reverse
        exact hL' _ (mem_reverseWalk.1 hc)
      subst hbb
      rw [he, vertexEDist_comm _ v, vertexEDist_comm _ v, MetricGraphs.vertexEDist_eq_add hb',
        add_comm]

/-! ### Metric trees are real trees -/

private theorem exists_lift.{u} {V : Type u} {Γ : Multigraph V E} (h : IsTree Γ) :
    letI := metricSpace Γ ℓ h.toIsConnected
    ∃ (T : Type u) (_ : MetricSpace T) (F : MetricGraph Γ ℓ → T), IsGromovHyperbolicWith 0 T ∧
      LipschitzWith 1 F ∧
      (∀ u v, edist (F (vertex Γ ℓ u)) (F (vertex Γ ℓ v)) = vertexEDist Γ ℓ u v) ∧
      ∀ e, ∀ s ∈ Icc 0 (ℓ e : ℝ), ∀ t ∈ Icc 0 (ℓ e : ℝ),
        dist (F (point Γ ℓ e s)) (F (point Γ ℓ e t)) = |s - t| := by
  let _ := metricSpace Γ ℓ h.toIsConnected
  let _ : PseudoMetricSpace V := .induced (vertex Γ ℓ) inferInstance
  have hd (u v : V) : dist u v = (vertexEDist Γ ℓ u v).toReal := by
    rw [← edist_vertex_vertex]; exact dist_edist _ _
  have h0 : IsGromovHyperbolicWith 0 V := (isTreeDist (ℓ := ℓ) h).isGromovHyperbolicWith_zero
    (f := id) hd
  obtain ⟨o⟩ := h.nonempty
  obtain ⟨T, _, f, hT, hf, -⟩ := exists_isometry_isRealTree h0 o
  have := hT.isGeodesicSpace
  choose γ hγ using fun e : E => IsGeodesicSpace.exists_isGeodesicSegment
    (f (Γ.ends e false)) (f (Γ.ends e true))
  have he (e : E) : dist (f (Γ.ends e false)) (f (Γ.ends e true)) = ℓ e := by
    rw [hf.dist_eq, hd, h.vertexEDist_ends, ENNReal.coe_toReal]
  have hmem (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) : t / ℓ e ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 (NNReal.coe_nonneg _), div_le_one_of_le₀ ht.2 (NNReal.coe_nonneg _)⟩
  have hiso (e : E) (s : ℝ) (hs : s ∈ Icc 0 (ℓ e : ℝ)) (t : ℝ) (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
      dist (γ e (s / ℓ e)) (γ e (t / ℓ e)) = |s - t| := by
    rw [(hγ e).dist_eq _ (hmem e hs) _ (hmem e ht), he]
    rcases (NNReal.coe_nonneg (ℓ e)).eq_or_lt with h1 | h1
    · rw [← h1] at hs ht ⊢
      rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]
      simp
    · rw [← sub_div, abs_div, abs_of_pos h1, div_mul_cancel₀ _ h1.ne']
  let F := lift Γ ℓ f (fun e t => γ e (t / ℓ e))
    (fun e => LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [hiso e s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq])
    (fun e => by rw [zero_div, (hγ e).source])
    (fun e => by
      rcases (NNReal.coe_nonneg (ℓ e)).eq_or_lt with h1 | h1
      · rw [← h1, div_zero, (hγ e).source]
        exact dist_eq_zero.1 ((he e).trans h1.symm)
      · rw [div_self h1.ne', (hγ e).target])
  refine ⟨T, _, F, hT.isGromovHyperbolicWith, lipschitzWith_lift, fun u v => ?_,
    fun e s hs t ht => ?_⟩
  · exact (hf.edist_eq u v).trans (edist_vertex_vertex u v)
  · exact (congrArg₂ dist (lift_point e hs) (lift_point e ht)).trans (hiso e s hs t ht)

private theorem isometry_of_forall (h : IsTree Γ) : letI := metricSpace Γ ℓ h.toIsConnected
    ∀ {T : Type*} [MetricSpace T] {F : MetricGraph Γ ℓ → T}, LipschitzWith 1 F →
      (∀ u v, edist (F (vertex Γ ℓ u)) (F (vertex Γ ℓ v)) = vertexEDist Γ ℓ u v) →
      (∀ e, ∀ s ∈ Icc 0 (ℓ e : ℝ), ∀ t ∈ Icc 0 (ℓ e : ℝ),
        dist (F (point Γ ℓ e s)) (F (point Γ ℓ e t)) = |s - t|) → Isometry F := by
  let _ := metricSpace Γ ℓ h.toIsConnected
  intro T _ F hF hV hE
  have hle (x y : MetricGraph Γ ℓ) : dist (F x) (F y) ≤ dist x y := by
    simpa using hF.dist_le_mul x y
  have hd (u v : V) : dist (vertex Γ ℓ u) (vertex Γ ℓ v) = (vertexEDist Γ ℓ u v).toReal := by
    rw [dist_edist, edist_vertex_vertex]
  have hd' (u v : V) :
      dist (F (vertex Γ ℓ u)) (F (vertex Γ ℓ v)) = (vertexEDist Γ ℓ u v).toReal := by
    rw [dist_edist, hV]
  have hsame (e : E) (s t : ℝ) : dist (point Γ ℓ e s) (point Γ ℓ e t) ≤ |s - t| := by
    rw [dist_edist]
    refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) ((edist_point_point_le e s t).trans_eq ?_)
    rw [edist_dist, Real.dist_eq]
  -- The distances from a point of an edge to the two ends.
  have hend (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) (b : Bool) : ∃ r r' : ℝ, r + r' = ℓ e ∧
      dist (F (point Γ ℓ e t)) (F (vertex Γ ℓ (Γ.ends e b))) = r ∧
      dist (point Γ ℓ e t) (vertex Γ ℓ (Γ.ends e !b)) ≤ r' := by
    refine ⟨|t - endParam ℓ e b|, |t - endParam ℓ e !b|, ?_, ?_, ?_⟩
    · cases b
      · simp only [endParam_false, Bool.not_false, endParam_true, sub_zero]
        rw [abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.2 ht.2)]; ring
      · simp only [endParam_false, Bool.not_true, endParam_true, sub_zero]
        rw [abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.2 ht.2)]; ring
    · rw [← point_endParam, hE e t ht _ (endParam_mem e b)]
    · rw [← point_endParam]
      exact hsame e _ _
  have hvp (v : V) (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
      dist (vertex Γ ℓ v) (point Γ ℓ e t) ≤ dist (F (vertex Γ ℓ v)) (F (point Γ ℓ e t)) := by
    obtain ⟨b, hb⟩ := h.vertexEDist_eq_add (ℓ := ℓ) v e
    obtain ⟨r, r', hr, h1, h2⟩ := hend e ht b
    have h3 := congrArg ENNReal.toReal hb
    rw [ENNReal.toReal_add (h.vertexEDist_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ← hd', ← hd] at h3
    have h4 := dist_triangle (F (vertex Γ ℓ v)) (F (point Γ ℓ e t)) (F (vertex Γ ℓ (Γ.ends e b)))
    have h5 := dist_triangle_right (vertex Γ ℓ v) (point Γ ℓ e t) (vertex Γ ℓ (Γ.ends e !b))
    linarith
  refine Isometry.of_dist_eq fun x y => le_antisymm (hle x y) ?_
  induction x using ind with
  | hV u =>
    induction y using ind with
    | hV v => rw [hd, hd']
    | hE e t ht => exact hvp u e ht
  | hE e s hs =>
    induction y using ind with
    | hV v => rw [dist_comm, dist_comm (F _)]; exact hvp v e hs
    | hE e' t ht =>
      by_cases hee : e = e'
      · subst hee
        rw [hE e s hs t ht]
        exact hsame e s t
      · obtain ⟨b, b', hb⟩ := h.exists_vertexEDist_eq_add (ℓ := ℓ) hee
        obtain ⟨r, r', hr, h1, h2⟩ := hend e hs b
        obtain ⟨q, q', hq, h1', h2'⟩ := hend e' ht b'
        have h3 := congrArg ENNReal.toReal hb
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
            h.vertexEDist_ne_top _ _⟩) ENNReal.coe_ne_top,
          ENNReal.toReal_add ENNReal.coe_ne_top (h.vertexEDist_ne_top _ _), ENNReal.coe_toReal,
          ENNReal.coe_toReal, ← hd', ← hd] at h3
        have h4 := dist_triangle4 (F (vertex Γ ℓ (Γ.ends e b))) (F (point Γ ℓ e s))
          (F (point Γ ℓ e' t)) (F (vertex Γ ℓ (Γ.ends e' b')))
        have h5 := dist_triangle4 (point Γ ℓ e s) (vertex Γ ℓ (Γ.ends e !b))
          (vertex Γ ℓ (Γ.ends e' !b')) (point Γ ℓ e' t)
        rw [dist_comm _ (F (point Γ ℓ e s))] at h4
        rw [dist_comm (vertex Γ ℓ (Γ.ends e' !b'))] at h5
        linarith

/-- **The metric graph of a tree is a real tree**, for any lengths of the edges. In particular any
two points are joined by a shortest path, although the number of edges and of their lengths may be
infinite. -/
theorem isRealTree (h : IsTree Γ) :
    @IsRealTree (MetricGraph Γ ℓ) (metricSpace Γ ℓ h.toIsConnected) := by
  let _ := metricSpace Γ ℓ h.toIsConnected
  obtain ⟨T, _, F, hT, h1, h2, h3⟩ := exists_lift (ℓ := ℓ) h
  exact isRealTree_of_isLengthSpace ((isometry_of_forall h h1 h2 h3).isGromovHyperbolicWith hT)

/-- The union of the edges of a walk is connected. -/
private theorem exists_isPreconnected {L : List (E × Bool)} {u v : V} (h : IsWalk Γ u L v) :
    ∃ S : Set (MetricGraph Γ ℓ), IsPreconnected S ∧ vertex Γ ℓ u ∈ S ∧ vertex Γ ℓ v ∈ S ∧
      ∀ e, (∀ b, (e, b) ∉ L) → Disjoint S (openEdge Γ ℓ e) := by
  induction L generalizing u with
  | nil =>
    obtain rfl : u = v := h
    refine ⟨{vertex Γ ℓ u}, isPreconnected_singleton, rfl, rfl, fun e _ => ?_⟩
    rw [disjoint_singleton_left]
    rintro ⟨t, ht, h⟩
    exact point_ne_vertex ht u h
  | cons q L ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨S, hS, h1, h2, h3⟩ := ih h
    have hq (b : Bool) : vertex Γ ℓ (Γ.ends q.1 b) ∈ point Γ ℓ q.1 '' Icc 0 (ℓ q.1) :=
      ⟨_, endParam_mem q.1 b, point_endParam q.1 b⟩
    refine ⟨point Γ ℓ q.1 '' Icc 0 (ℓ q.1) ∪ S, ?_, .inl (hq _), .inr h2, fun e he => ?_⟩
    · exact (isPreconnected_Icc.image _ (continuous_point _).continuousOn).union _ (hq _) h1 hS
    · refine disjoint_union_left.2 ⟨?_, h3 e fun b hb => he b (List.mem_cons_of_mem _ hb)⟩
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, point_zero] at hst
        exact point_ne_vertex ht _ hst
      rcases hs.2.eq_or_lt with h0' | h0'
      · rw [h0', point_length] at hst
        exact point_ne_vertex ht _ hst
      · obtain ⟨rfl, -⟩ := (point_eq_point_iff ht ⟨h0, h0'⟩).1 hst
        exact he q.2 List.mem_cons_self

/-- **Metric graphs that are real trees.** A connected metric graph with positive lengths is a real
tree if and only if the graph is a tree. -/
theorem isRealTree_iff (h : IsConnected Γ) (hpos : ∀ e, 0 < ℓ e) :
    @IsRealTree (MetricGraph Γ ℓ) (metricSpace Γ ℓ h) ↔ IsTree Γ := by
  let _ := metricSpace Γ ℓ h
  refine ⟨fun hT => ⟨h, fun e L hL => ?_⟩, fun hΓ => isRealTree hΓ⟩
  by_contra! hc
  obtain ⟨S, hS, h1, h2, h3⟩ := exists_isPreconnected (ℓ := ℓ) hL
  have he : (0 : ℝ) < ℓ e := hpos e
  have hd {s t : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) (ht : t ∈ Icc 0 (ℓ e : ℝ))
      (hst : 2 * |s - t| ≤ ℓ e) : dist (point Γ ℓ e s) (point Γ ℓ e t) = |s - t| := by
    rw [dist_edist, edist_point_point_of_le e hs ht hst, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hS' : IsPreconnected
      (point Γ ℓ e '' Icc 0 (ℓ e / 4) ∪ S ∪ point Γ ℓ e '' Icc (3 * ℓ e / 4) (ℓ e)) := by
    refine IsPreconnected.union (vertex Γ ℓ (Γ.ends e true)) (.inr h2)
      ⟨ℓ e, ⟨by linarith, le_rfl⟩, point_length e⟩
      (IsPreconnected.union (vertex Γ ℓ (Γ.ends e false)) ⟨0, ⟨le_rfl, by linarith⟩, point_zero e⟩
        h1 ?_ hS) ?_ <;>
    exact isPreconnected_Icc.image _ (continuous_point _).continuousOn
  have hq : (ℓ e / 4 : ℝ) ∈ Icc 0 (ℓ e : ℝ) := ⟨by linarith, by linarith⟩
  have hm : (ℓ e / 2 : ℝ) ∈ Icc 0 (ℓ e : ℝ) := ⟨by linarith, by linarith⟩
  have hq' : (3 * ℓ e / 4 : ℝ) ∈ Icc 0 (ℓ e : ℝ) := ⟨by linarith, by linarith⟩
  have a1 : |(ℓ e / 4 : ℝ) - ℓ e / 2| = ℓ e / 4 := by
    rw [abs_of_nonpos (by linarith)]; ring
  have a2 : |(ℓ e / 2 : ℝ) - 3 * ℓ e / 4| = ℓ e / 4 := by
    rw [abs_of_nonpos (by linarith)]; ring
  have a3 : |(ℓ e / 4 : ℝ) - 3 * ℓ e / 4| = ℓ e / 2 := by
    rw [abs_of_nonpos (by linarith)]; ring
  have hmid : point Γ ℓ e (ℓ e / 2) ∈
      point Γ ℓ e '' Icc 0 (ℓ e / 4) ∪ S ∪ point Γ ℓ e '' Icc (3 * ℓ e / 4) (ℓ e) := by
    refine mem_of_isPreconnected hT.isGromovHyperbolicWith hS'
      (.inl (.inl ⟨ℓ e / 4, ⟨by linarith, le_rfl⟩, rfl⟩))
      (.inr ⟨3 * ℓ e / 4, ⟨le_rfl, by linarith⟩, rfl⟩) ?_
    rw [hd hq hm (by rw [a1]; linarith), hd hm hq' (by rw [a2]; linarith),
      hd hq hq' (by rw [a3]; linarith), a1, a2, a3]
    ring
  have hm' : (ℓ e / 2 : ℝ) ∈ Ioo 0 (ℓ e : ℝ) := ⟨by linarith, by linarith⟩
  rcases hmid with (⟨t, ht, h⟩ | h) | ⟨t, ht, h⟩
  · linarith [eq_of_point_eq_point ⟨ht.1, by linarith [ht.2]⟩ hm' h, ht.2]
  · exact Set.disjoint_left.1 (h3 e hc) h ⟨_, hm', rfl⟩
  · linarith [eq_of_point_eq_point ⟨by linarith [ht.1], ht.2⟩ hm' h, ht.1]

end MetricGraph

/-! ### Trees contain no circle -/

/-- **A topological tree contains no subset that is homeomorphic to the circle**, since the points
`1` and `-1` divide the circle into two different arcs. -/
theorem not_isEmbedding_circle {X : Type*} [TopologicalSpace X] [T2Space X]
    (h : IsTopologicalTree X) (f : Circle → X) : ¬ Topology.IsEmbedding f := by
  intro hf
  have hinj {s t : unitInterval} (h : Circle.exp (Real.pi * s) = Circle.exp (Real.pi * t)) :
      s = t := by
    have hmem (s : unitInterval) : -Real.pi < Real.pi * s ∧ Real.pi * s ≤ Real.pi :=
      ⟨(neg_neg_of_pos Real.pi_pos).trans_le (mul_nonneg Real.pi_pos.le s.2.1),
        mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩
    have h1 := congrArg (fun z : Circle => Complex.arg z) h
    simp only [Circle.arg_exp (hmem s).1 (hmem s).2, Circle.arg_exp (hmem t).1 (hmem t).2] at h1
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero h1)
  -- The two arcs from `1` to `-1`.
  have harc {φ : Circle → Circle} (hφ : Continuous φ) (hφ' : Function.Injective φ) :
      IsArc (range fun t : unitInterval => f (φ (Circle.exp (Real.pi * t)))) (f (φ 1))
        (f (φ (Circle.exp Real.pi))) := by
    have hc : Continuous fun t : unitInterval => Circle.exp (Real.pi * t) := by fun_prop
    exact ⟨_, ((hf.continuous.comp (hφ.comp hc)).isClosedEmbedding fun s t hst =>
      hinj (hφ' (hf.injective hst))).isEmbedding, by simp, by simp, rfl⟩
  have hne : f 1 ≠ f (Circle.exp Real.pi) := fun h => by
    have := hinj (s := 0) (t := 1) (by simpa using hf.injective h)
    exact zero_ne_one this
  have hπ : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := by
    refine Subtype.ext ?_
    rw [Circle.coe_inv, Circle.coe_exp, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h1 := harc continuous_id Function.injective_id
  have h2 := harc continuous_inv inv_injective
  rw [inv_one, hπ] at h2
  -- The point `i` lies on one of them only.
  have h3 := (h hne).unique h1 h2 ▸
    mem_range_self (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
  obtain ⟨t, ht⟩ := h3
  have h4 := congrArg (fun z : Circle => (z : ℂ).im) (hf.injective ht)
  simp only [id_eq, ← Circle.exp_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, mul_one_div,
    Real.sin_pi_div_two, Real.sin_neg] at h4
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le t.2.2)]

end TopComb.MetricGraphs

module

public import TopComb.LengthSpaceLimits.FiniteGraphs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TopComb.MetricConvergence.Convergence
import TopComb.MetricGraphs.SimpleGraphs

/-!
# Limits of metric graphs with a bounded number of edges

The distances in a finite metric graph depend continuously on the lengths of the edges, and the
continuity is uniform in the lengths, because each walk can be shortened to a walk that contains
each edge at most once. Since there are only finitely many connected graphs with at most `N` edges,
it follows that a Gromov–Hausdorff limit of metric graphs with at most `N` edges is a metric graph
with at most `N` edges. Edges whose lengths tend to zero disappear in the limit.

## Main results

* `IsWalk.exists_nodup`: walks can be shortened to walks without repeated edges.
* `correspondenceEGHDist_graphSpace_le`: the metric graph depends continuously on the lengths.
* `exists_graphSpace_isometryEquiv_of_pos`, `exists_finiteMetricGraph_isometryEquiv`: edges of
  length zero can be removed.
* `exists_isometryEquiv_finiteMetricGraph`, `exists_isometryEquiv_finiteMetricGraph_of_tendsto`:
  limits of graphs with at most `N` edges.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 7.5.7.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence TopComb.MetricGraphs
open scoped ENNReal NNReal

universe u

namespace TopComb.LengthSpaceLimits

/-! ### Walks without repeated edges -/

section Walks

variable {V E : Type*} {Γ : Multigraph V E} {ℓ ℓ' : E → ℝ≥0} {u v : V}

/-- **A walk can be shortened to a walk without repeated edges.** -/
theorem IsWalk.exists_nodup {L : List (E × Bool)} (h : IsWalk Γ u L v) :
    ∃ M : List (E × Bool), M.Sublist L ∧ IsWalk Γ u M v ∧ (M.map Prod.fst).Nodup := by
  induction L generalizing u with
  | nil => exact ⟨[], .refl _, h, by simp⟩
  | cons p L ih =>
    obtain ⟨e, b⟩ := p
    obtain ⟨rfl, h'⟩ := isWalk_cons.1 h
    obtain ⟨M, hML, hM, hnd⟩ := ih h'
    by_cases he : e ∈ M.map Prod.fst
    · obtain ⟨⟨_, b'⟩, hb', rfl⟩ := List.mem_map.1 he
      obtain ⟨A, C, rfl⟩ := List.append_of_mem hb'
      obtain ⟨w, -, hw⟩ := isWalk_append.1 hM
      have hC := (isWalk_cons.1 hw).2
      have hCL : C.Sublist L :=
        ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).trans hML
      rw [List.map_append, List.map_cons] at hnd
      have hnd' := hnd.of_append_right
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      · exact ⟨_ :: C, hCL.cons_cons _, isWalk_cons.2 ⟨rfl, hC⟩, hnd'⟩
      · refine ⟨C, hCL.cons _, ?_, (List.nodup_cons.1 hnd').2⟩
        simpa using hC
    · exact ⟨_ :: M, hML.cons_cons _, isWalk_cons.2 ⟨rfl, hM⟩, List.nodup_cons.2 ⟨he, hnd⟩⟩

theorem walkLength_le_add {η : ℝ≥0} {L : List (E × Bool)} (h : ∀ p ∈ L, ℓ' p.1 ≤ ℓ p.1 + η) :
    walkLength ℓ' L ≤ walkLength ℓ L + L.length * η := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have h2 := h p List.mem_cons_self
    simp only [walkLength, List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢
    push_cast
    calc _ ≤ (ℓ p.1 + η) + ((L.map fun p ↦ ℓ p.1).sum + L.length * η) := add_le_add h2 h1
      _ = _ := by ring

theorem _root_.List.Sublist.walkLength_le {L M : List (E × Bool)} (h : M.Sublist L) :
    walkLength ℓ M ≤ walkLength ℓ L :=
  (h.map _).sum_le_sum fun _ _ ↦ zero_le

/-- **The distance of vertices depends continuously on the lengths**: if the lengths increase at
most by `η`, then the distances increase at most by the number of edges times `η`. -/
theorem vertexEDist_le_add [Finite E] {η : ℝ≥0} (h : ∀ e, ℓ' e ≤ ℓ e + η) (u v : V) :
    vertexEDist Γ ℓ' u v ≤ vertexEDist Γ ℓ u v + (Nat.card E * η : ℝ≥0) := by
  rw [vertexEDist.eq_1 Γ ℓ, ENNReal.iInf_add]
  refine le_iInf fun L ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hL ↦ ?_
  obtain ⟨M, hML, hM, hnd⟩ := IsWalk.exists_nodup hL
  refine hM.vertexEDist_le.trans ?_
  have := Fintype.ofFinite E
  have hlen : M.length ≤ Nat.card E := by
    rw [Nat.card_eq_fintype_card]
    simpa using hnd.length_le_card
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  refine (walkLength_le_add fun p _ ↦ h p.1).trans (add_le_add hML.walkLength_le ?_)
  gcongr

end Walks

/-! ### Dependence on the lengths -/

section Lengths

variable {V E : Type*} {Γ : Multigraph V E} {ℓ ℓ' : E → ℝ≥0}

/-- The parameters `s` and `s'` on an edge of the lengths `ℓ` and `ℓ'` have the same distances from
the ends of the edge, up to `η`. -/
structure ParamClose (η : ℝ≥0) (ℓ ℓ' : ℝ≥0) (s s' : ℝ) : Prop where
  mem : s ∈ Icc 0 (ℓ : ℝ)
  mem' : s' ∈ Icc 0 (ℓ' : ℝ)
  left : |s - s'| ≤ η
  right : |(ℓ - s) - (ℓ' - s')| ≤ η

theorem ParamClose.symm {η a b : ℝ≥0} {s s' : ℝ} (h : ParamClose η a b s s') :
    ParamClose η b a s' s :=
  ⟨h.mem', h.mem, by rw [abs_sub_comm]; exact h.left, by rw [abs_sub_comm]; exact h.right⟩

theorem ParamClose.exists_of_mem {η a b : ℝ≥0} (h : |(a : ℝ) - b| ≤ η) {s : ℝ}
    (hs : s ∈ Icc 0 (a : ℝ)) : ∃ s', ParamClose η a b s s' := by
  have h1 := abs_le.1 h
  rcases le_total s b with hsb | hsb
  · exact ⟨s, hs, ⟨hs.1, hsb⟩, by simp, by simpa using h⟩
  · refine ⟨b, hs, ⟨b.2, le_rfl⟩, ?_, ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.2 hsb)]
      linarith [hs.2]
    · rw [sub_self, sub_zero, abs_of_nonneg (sub_nonneg.2 hs.2)]
      linarith

/-- The distance of points with close parameters from a vertex. -/
theorem edist_point_vertex_le_add [Finite E] {η : ℝ≥0} (h : ∀ e, ℓ' e ≤ ℓ e + η) {e : E}
    {s s' : ℝ} (hs : ParamClose η (ℓ e) (ℓ' e) s s') (w : V) :
    edist (MetricGraph.point Γ ℓ' e s') (MetricGraph.vertex Γ ℓ' w) ≤
      edist (MetricGraph.point Γ ℓ e s) (MetricGraph.vertex Γ ℓ w) +
        ((Nat.card E + 1) * η : ℝ≥0) := by
  have h1 := abs_le.1 hs.left
  have h2 := abs_le.1 hs.right
  have key {a a' : ℝ} (ha : 0 ≤ a) (haa : a' ≤ a + η) {x x' : ℝ≥0∞}
      (hx : x' ≤ x + (Nat.card E * η : ℝ≥0)) :
      ENNReal.ofReal a' + x' ≤ ENNReal.ofReal a + x + ((Nat.card E + 1) * η : ℝ≥0) := by
    calc ENNReal.ofReal a' + x' ≤ (ENNReal.ofReal a + η) + (x + (Nat.card E * η : ℝ≥0)) := by
          refine add_le_add ((ENNReal.ofReal_le_ofReal haa).trans_eq ?_) hx
          rw [ENNReal.ofReal_add ha (NNReal.coe_nonneg η), ENNReal.ofReal_coe_nnreal]
      _ = _ := by push_cast; ring
  rw [MetricGraph.edist_point_vertex e hs.mem, MetricGraph.edist_point_vertex e hs.mem',
    ← min_add_add_right]
  exact min_le_min (key hs.mem.1 (by linarith) (vertexEDist_le_add h _ _))
    (key (sub_nonneg.2 hs.mem.2) (by linarith) (vertexEDist_le_add h _ _))

/-- The distance of points with close parameters. -/
theorem edist_point_point_le_add [Finite E] {η : ℝ≥0} (h : ∀ e, ℓ' e ≤ ℓ e + η) {e f : E}
    {s s' t t' : ℝ} (hs : ParamClose η (ℓ e) (ℓ' e) s s') (ht : ParamClose η (ℓ f) (ℓ' f) t t') :
    edist (MetricGraph.point Γ ℓ' e s') (MetricGraph.point Γ ℓ' f t') ≤
      edist (MetricGraph.point Γ ℓ e s) (MetricGraph.point Γ ℓ f t) +
        ((Nat.card E + 2) * η : ℝ≥0) := by
  have h1 := abs_le.1 hs.left
  have h2 := abs_le.1 hs.right
  have h3 := abs_le.1 ht.left
  have key {a a' : ℝ} (ha : 0 ≤ a) (haa : a' ≤ a + η) (w : V) :
      ENNReal.ofReal a' + edist (MetricGraph.vertex Γ ℓ' w) (MetricGraph.point Γ ℓ' f t') ≤
        ENNReal.ofReal a + edist (MetricGraph.vertex Γ ℓ w) (MetricGraph.point Γ ℓ f t) +
          ((Nat.card E + 2) * η : ℝ≥0) := by
    rw [edist_comm, edist_comm (MetricGraph.vertex Γ ℓ w)]
    calc _ ≤ (ENNReal.ofReal a + η) +
          (edist (MetricGraph.point Γ ℓ f t) (MetricGraph.vertex Γ ℓ w) +
            ((Nat.card E + 1) * η : ℝ≥0)) := by
          refine add_le_add ((ENNReal.ofReal_le_ofReal haa).trans_eq ?_)
            (edist_point_vertex_le_add h ht w)
          rw [ENNReal.ofReal_add ha (NNReal.coe_nonneg η), ENNReal.ofReal_coe_nnreal]
      _ = _ := by push_cast; ring
  have key0 := key hs.mem.1 (a' := s') (by linarith) (Γ.ends e false)
  have key1 := key (sub_nonneg.2 hs.mem.2) (a' := ℓ' e - s') (by linarith) (Γ.ends e true)
  by_cases hef : e = f
  · subst hef
    rw [MetricGraph.edist_point_point e hs.mem ht.mem, MetricGraph.edist_point_point e hs.mem'
      ht.mem', ← min_add_add_right, ← min_add_add_right]
    refine min_le_min ?_ (min_le_min key0 key1)
    have h4 : |s' - t'| ≤ |s - t| + 2 * η := by
      have := abs_le.1 (le_refl |s - t|)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith [η.2, (Nat.cast_nonneg (Nat.card E) : (0 : ℝ) ≤ _)]
  · rw [MetricGraph.edist_point_point_of_ne hef hs.mem, MetricGraph.edist_point_point_of_ne hef
      hs.mem', ← min_add_add_right]
    exact min_le_min key0 key1

/-- **Metric graphs depend continuously on the lengths of the edges**: if the lengths differ at most
by `η`, then the Gromov–Hausdorff distance is at most `(N + 2) η`, where `N` is the number of
edges. -/
theorem correspondenceEGHDist_graphSpace_le [Finite E] (hΓ : MetricGraphs.IsConnected Γ) {η : ℝ≥0}
    (h : ∀ e, |(ℓ e : ℝ) - ℓ' e| ≤ η) :
    correspondenceEGHDist (GraphSpace Γ ℓ hΓ) (GraphSpace Γ ℓ' hΓ) ≤
      ((Nat.card E + 2) * η : ℝ≥0) := by
  -- Corresponding points: the same vertex, or points of the same edge with close parameters.
  let R : Set (GraphSpace Γ ℓ hΓ × GraphSpace Γ ℓ' hΓ) :=
    {p | (∃ v, p = (MetricGraph.vertex Γ ℓ v, MetricGraph.vertex Γ ℓ' v)) ∨
      ∃ e s s', ParamClose η (ℓ e) (ℓ' e) s s' ∧
        p = (MetricGraph.point Γ ℓ e s, MetricGraph.point Γ ℓ' e s')}
  have hle (e : E) : ℓ e ≤ ℓ' e + η := by
    have := (abs_le.1 (h e)).2
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  have hle' (e : E) : ℓ' e ≤ ℓ e + η := by
    have := (abs_le.1 (h e)).1
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  have hR : IsCorrespondence R := by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · induction x using MetricGraph.ind with
      | hV v => exact ⟨_, .inl ⟨v, rfl⟩⟩
      | hE e s hs =>
        obtain ⟨s', hs'⟩ := ParamClose.exists_of_mem (h e) hs
        exact ⟨_, .inr ⟨e, s, s', hs', rfl⟩⟩
    · induction y using MetricGraph.ind with
      | hV v => exact ⟨_, .inl ⟨v, rfl⟩⟩
      | hE e s hs =>
        obtain ⟨s', hs'⟩ := ParamClose.exists_of_mem (by rw [abs_sub_comm]; exact h e) hs
        exact ⟨_, .inr ⟨e, s', s, hs'.symm, rfl⟩⟩
  have hd : ∀ p ∈ R, ∀ q ∈ R, edist p.1 q.1 ≤ edist p.2 q.2 + ((Nat.card E + 2) * η : ℝ≥0) ∧
      edist p.2 q.2 ≤ edist p.1 q.1 + ((Nat.card E + 2) * η : ℝ≥0) := by
    have hN0 : (Nat.card E * η : ℝ≥0) ≤ (Nat.card E + 2) * η := by gcongr; simp
    have hN1 : ((Nat.card E + 1) * η : ℝ≥0) ≤ (Nat.card E + 2) * η := by gcongr; norm_num
    have hN0' := ENNReal.coe_le_coe.2 hN0
    have hN1' := ENNReal.coe_le_coe.2 hN1
    rintro _ (⟨v, rfl⟩ | ⟨e, s, s', hs, rfl⟩) _ (⟨w, rfl⟩ | ⟨f, t, t', ht, rfl⟩)
    · change edist (MetricGraph.vertex Γ ℓ v) (MetricGraph.vertex Γ ℓ w) ≤
        edist (MetricGraph.vertex Γ ℓ' v) (MetricGraph.vertex Γ ℓ' w) + _ ∧
          edist (MetricGraph.vertex Γ ℓ' v) (MetricGraph.vertex Γ ℓ' w) ≤
            edist (MetricGraph.vertex Γ ℓ v) (MetricGraph.vertex Γ ℓ w) + _
      simp only [MetricGraph.edist_vertex_vertex]
      exact ⟨(vertexEDist_le_add hle v w).trans (add_le_add le_rfl hN0'),
        (vertexEDist_le_add hle' v w).trans (add_le_add le_rfl hN0')⟩
    · change edist (MetricGraph.vertex Γ ℓ v) (MetricGraph.point Γ ℓ f t) ≤
        edist (MetricGraph.vertex Γ ℓ' v) (MetricGraph.point Γ ℓ' f t') + _ ∧
          edist (MetricGraph.vertex Γ ℓ' v) (MetricGraph.point Γ ℓ' f t') ≤
            edist (MetricGraph.vertex Γ ℓ v) (MetricGraph.point Γ ℓ f t) + _
      rw [edist_comm, edist_comm (MetricGraph.vertex Γ ℓ' v)]
      exact ⟨(edist_point_vertex_le_add hle ht.symm v).trans (add_le_add le_rfl hN1'),
        (edist_point_vertex_le_add hle' ht v).trans (add_le_add le_rfl hN1')⟩
    · exact ⟨(edist_point_vertex_le_add hle hs.symm w).trans (add_le_add le_rfl hN1'),
        (edist_point_vertex_le_add hle' hs w).trans (add_le_add le_rfl hN1')⟩
    · exact ⟨edist_point_point_le_add hle hs.symm ht.symm, edist_point_point_le_add hle' hs ht⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  refine hR.correspondenceEGHDist_le (NNReal.coe_nonneg _) fun p hp q hq ↦ ?_
  obtain ⟨h1, h2⟩ := hd p hp q hq
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add dist_nonneg
    (NNReal.coe_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1 h2
  have h3 := NNReal.coe_nonneg ((Nat.card E + 2) * η : ℝ≥0)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The length of an edge is at most twice the diameter of the metric graph. -/
theorem length_le_two_mul_diam [Finite V] [Finite E] (hΓ : MetricGraphs.IsConnected Γ) (e : E) :
    (ℓ e : ℝ) ≤ 2 * diam (univ : Set (GraphSpace Γ ℓ hΓ)) := by
  have h0 := (ℓ e).2
  have h1 := MetricGraph.edist_point_point_of_le (Γ := Γ) (ℓ := ℓ) e (s := 0) (t := ℓ e / 2)
    ⟨le_rfl, h0⟩ ⟨by positivity, half_le_self h0⟩ (by
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; linarith)
  rw [zero_sub, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ ℓ e / 2 by positivity)] at h1
  let x : GraphSpace Γ ℓ hΓ := MetricGraph.point Γ ℓ e 0
  let y : GraphSpace Γ ℓ hΓ := MetricGraph.point Γ ℓ e (ℓ e / 2)
  change edist x y = _ at h1
  rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (by positivity)] at h1
  linarith [dist_le_diam_of_mem (isCompact_univ (X := GraphSpace Γ ℓ hΓ)).isBounded (mem_univ x)
    (mem_univ y)]

end Lengths

/-! ### Edges of length zero -/

section ZeroLengths

/-- **Edges of length zero can be removed**: the metric graph of a connected graph with lengths
`ℓ e ≥ 0` is the metric graph of a connected graph with positive lengths, whose edges are the edges
of positive length. The vertices with distance zero are identified. -/
theorem exists_graphSpace_isometryEquiv_of_pos {V : Type u} {E : Type*} (Γ : Multigraph V E)
    (ℓ : E → ℝ≥0) (hΓ : MetricGraphs.IsConnected Γ) :
    ∃ (V' : Type u) (π : V → V') (Γ' : Multigraph V' {e // 0 < ℓ e})
      (hΓ' : MetricGraphs.IsConnected Γ'), Function.Surjective π ∧
        Nonempty (GraphSpace Γ ℓ hΓ ≃ᵢ GraphSpace Γ' (fun e ↦ ℓ e.1) hΓ') := by
  let σ : Setoid V :=
    { r := fun u v ↦ vertexEDist Γ ℓ u v = 0
      iseqv := ⟨fun u ↦ vertexEDist_self u, fun h ↦ (vertexEDist_comm _ _).trans h, fun h h' ↦
        le_antisymm ((vertexEDist_triangle _ _ _).trans_eq (by rw [h, h', add_zero])) zero_le⟩ }
  let Γ' : Multigraph (Quotient σ) {e // 0 < ℓ e} := ⟨fun e b ↦ Quotient.mk σ (Γ.ends e.1 b)⟩
  let ℓ' : {e // 0 < ℓ e} → ℝ≥0 := fun e ↦ ℓ e.1
  classical
  -- The two maps between the metric graphs.
  let F : MetricGraph Γ ℓ → MetricGraph Γ' ℓ' := MetricGraph.lift Γ ℓ
    (fun v ↦ MetricGraph.vertex Γ' ℓ' (Quotient.mk σ v))
    (fun e t ↦ if he : 0 < ℓ e then MetricGraph.point Γ' ℓ' ⟨e, he⟩ t else
      MetricGraph.vertex Γ' ℓ' (Quotient.mk σ (Γ.ends e false)))
    (fun e ↦ by
      by_cases he : 0 < ℓ e
      · simpa only [he, dite_true] using
          (MetricGraph.lipschitzWith_point (Γ := Γ') (ℓ := ℓ') ⟨e, he⟩).lipschitzOnWith
      · simpa only [he, dite_false] using (LipschitzWith.const' _).lipschitzOnWith)
    (fun e ↦ by
      by_cases he : 0 < ℓ e
      · simp only [he, dite_true]
        exact MetricGraph.point_zero (Γ := Γ') (ℓ := ℓ') ⟨e, he⟩
      · simp only [he, dite_false])
    (fun e ↦ by
      by_cases he : 0 < ℓ e
      · simp only [he, dite_true]
        exact MetricGraph.point_length (Γ := Γ') (ℓ := ℓ') ⟨e, he⟩
      · simp only [he, dite_false]
        refine congrArg _ (Quotient.sound (le_antisymm ?_ zero_le))
        refine (vertexEDist_ends_le e false).trans_eq ?_
        rw [nonpos_iff_eq_zero.1 (not_lt.1 he), ENNReal.coe_zero])
  let B : MetricGraph Γ' ℓ' → MetricGraph Γ ℓ := MetricGraph.lift Γ' ℓ'
    (Quotient.lift (fun v ↦ MetricGraph.vertex Γ ℓ v) fun u v huv ↦ by
      rw [← edist_eq_zero, MetricGraph.edist_vertex_vertex]
      exact huv)
    (fun e t ↦ MetricGraph.point Γ ℓ e.1 t)
    (fun e ↦ (MetricGraph.lipschitzWith_point e.1).lipschitzOnWith)
    (fun e ↦ MetricGraph.point_zero e.1) (fun e ↦ MetricGraph.point_length e.1)
  have hF : LipschitzWith 1 F := MetricGraph.lipschitzWith_lift
  have hB : LipschitzWith 1 B := MetricGraph.lipschitzWith_lift
  have hBF (x : MetricGraph Γ ℓ) : B (F x) = x := by
    induction x using MetricGraph.ind with
    | hV v => rfl
    | hE e t ht =>
      by_cases he : 0 < ℓ e
      · have h1 : F (MetricGraph.point Γ ℓ e t) = MetricGraph.point Γ' ℓ' ⟨e, he⟩ t := by
          simp only [F, MetricGraph.lift_point e ht, he, dite_true]
        rw [h1]
        exact MetricGraph.lift_point (Γ := Γ') (ℓ := ℓ') ⟨e, he⟩ ht
      · have h0 : t = 0 := by
          have := ht.2
          rw [nonpos_iff_eq_zero.1 (not_lt.1 he), NNReal.coe_zero] at this
          exact le_antisymm this ht.1
        rw [h0, MetricGraph.point_zero]
        rfl
  have hFB (x : MetricGraph Γ' ℓ') : F (B x) = x := by
    induction x using MetricGraph.ind with
    | hV v =>
      induction v using Quotient.inductionOn
      rfl
    | hE e t ht =>
      have h1 : B (MetricGraph.point Γ' ℓ' e t) = MetricGraph.point Γ ℓ e.1 t :=
        MetricGraph.lift_point (Γ := Γ') (ℓ := ℓ') e ht
      have h2 : t ∈ Icc 0 (ℓ e.1 : ℝ) := ht
      simp only [h1, F, MetricGraph.lift_point e.1 h2, e.2, dite_true]
  have hiso : Isometry F := fun x y ↦ le_antisymm (by simpa using hF x y) (by
    simpa [hBF] using hB (F x) (F y))
  have hΓ' : MetricGraphs.IsConnected Γ' := by
    refine ⟨hΓ.nonempty.map (Quotient.mk σ), fun u v ↦ ?_⟩
    induction u using Quotient.inductionOn with | _ u
    induction v using Quotient.inductionOn with | _ v
    refine vertexEDist_ne_top_iff (ℓ := ℓ').1 ?_
    have h1 := hiso (MetricGraph.vertex Γ ℓ u) (MetricGraph.vertex Γ ℓ v)
    change edist (MetricGraph.vertex Γ' ℓ' _) (MetricGraph.vertex Γ' ℓ' _) = _ at h1
    rw [MetricGraph.edist_vertex_vertex, MetricGraph.edist_vertex_vertex] at h1
    rw [h1]
    exact vertexEDist_ne_top_iff.2 (hΓ.exists_isWalk u v)
  let e₁ : MetricGraph Γ ℓ ≃ᵢ MetricGraph Γ' ℓ' := ⟨⟨F, B, hBF, hFB⟩, hiso⟩
  exact ⟨Quotient σ, Quotient.mk σ, Γ', hΓ', Quotient.mk_surjective,
    ⟨((graphSpaceIsometryEquiv Γ ℓ hΓ).symm.trans e₁).trans (graphSpaceIsometryEquiv Γ' ℓ' hΓ')⟩⟩

/-- Edges of length zero can be removed from a finite metric graph. -/
theorem exists_finiteMetricGraph_isometryEquiv {V E : Type u} [Finite V] [Finite E]
    (Γ : Multigraph V E) (ℓ : E → ℝ≥0) (hΓ : MetricGraphs.IsConnected Γ) :
    ∃ G : FiniteMetricGraph.{u},
      Nat.card G.E ≤ Nat.card E ∧ Nonempty (GraphSpace Γ ℓ hΓ ≃ᵢ G.Space) := by
  obtain ⟨V', π, Γ', hΓ', hπ, he⟩ := exists_graphSpace_isometryEquiv_of_pos Γ ℓ hΓ
  exact ⟨⟨V', {e // 0 < ℓ e}, Finite.of_surjective π hπ, inferInstance, Γ', _, hΓ', fun e ↦ e.2⟩,
    Nat.card_le_card_of_injective _ Subtype.val_injective, he⟩

end ZeroLengths

/-! ### Limits -/

section Limits

/-- Isometric spaces have Gromov–Hausdorff distance zero. -/
theorem correspondenceEGHDist_eq_zero_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : correspondenceEGHDist X Y = 0 := by
  have h : IsApproxIsometry 0 e := ⟨fun x y ↦ by simp [e.dist_eq], fun y ↦ ⟨e.symm y, by simp⟩⟩
  simpa using h.correspondenceEGHDist_le

/-- **Standard form of a finite metric graph.** The space of a finite connected metric graph with at
most `N` edges is the space of a graph whose vertices are `0, …, m - 1` and whose edges are
`0, …, k - 1`, where `k ≤ N` and `m ≤ N + 1`. -/
theorem FiniteMetricGraph.exists_isometryEquiv_fin (G : FiniteMetricGraph.{u}) {N : ℕ}
    (hN : Nat.card G.E ≤ N) :
    ∃ (m : Fin (N + 2)) (k : Fin (N + 1)) (Γ : Multigraph (Fin m) (Fin k))
      (h : MetricGraphs.IsConnected Γ) (ℓ : Fin k → ℝ≥0),
        Nonempty (G.Space ≃ᵢ GraphSpace Γ ℓ h) := by
  have hV : Nat.card G.V ≤ Nat.card G.E + 1 := by
    have := ((isConnected_iff_toSimpleGraph (Γ := G.graph)).1
      G.isConnected).card_vert_le_card_edgeSet_add_one
    refine this.trans (Nat.add_le_add_right ?_ 1)
    let f : {e : G.E // G.graph.ends e false ≠ G.graph.ends e true} →
        (toSimpleGraph G.graph).edgeSet := fun e ↦
      ⟨s(G.graph.ends e.1 false, G.graph.ends e.1 true),
        toSimpleGraph_adj.2 ⟨e.2, e.1, false, rfl, rfl⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨p, hp⟩
      induction p using Sym2.ind with | _ u v
      obtain ⟨huv, e, b, hb, hb'⟩ := toSimpleGraph_adj.1 hp
      have hb : G.graph.ends e b = u := hb
      have hb' : G.graph.ends e (!b) = v := hb'
      have huv : u ≠ v := huv
      subst hb hb'
      cases b with
      | false => exact ⟨⟨e, huv⟩, rfl⟩
      | true => exact ⟨⟨e, huv.symm⟩, Subtype.ext Sym2.eq_swap⟩
    exact (Nat.card_le_card_of_surjective f hf).trans
      (Nat.card_le_card_of_injective _ Subtype.val_injective)
  let φ := Finite.equivFin G.V
  let ψ := Finite.equivFin G.E
  let Γ : Multigraph (Fin (Nat.card G.V)) (Fin (Nat.card G.E)) :=
    ⟨fun e b ↦ φ (G.graph.ends (ψ.symm e) b)⟩
  let e₁ : MetricGraph G.graph G.length ≃ᵢ MetricGraph Γ (fun e ↦ G.length (ψ.symm e)) :=
    MetricGraph.isometryEquiv _ _ φ ψ (fun _ ↦ false) (fun e ↦ by simp) (fun e b ↦ by simp [Γ])
  have hΓ : MetricGraphs.IsConnected Γ := by
    refine ⟨G.isConnected.nonempty.map φ, fun u v ↦ ?_⟩
    refine vertexEDist_ne_top_iff (ℓ := fun e ↦ G.length (ψ.symm e)).1 ?_
    have h1 := e₁.isometry (MetricGraph.vertex _ _ (φ.symm u)) (MetricGraph.vertex _ _ (φ.symm v))
    simp only [e₁, MetricGraph.isometryEquiv_apply, MetricGraph.map_vertex,
      Equiv.apply_symm_apply, MetricGraph.edist_vertex_vertex] at h1
    rw [h1]
    exact vertexEDist_ne_top_iff.2 (G.isConnected.exists_isWalk _ _)
  exact ⟨⟨Nat.card G.V, by omega⟩, ⟨Nat.card G.E, by omega⟩, Γ, hΓ, fun e ↦ G.length (ψ.symm e),
    ⟨((graphSpaceIsometryEquiv _ _ G.isConnected).symm.trans e₁).trans
      (graphSpaceIsometryEquiv _ _ hΓ)⟩⟩

variable {X : Type*} [MetricSpace X]

/-- **Spaces that are approximated by graphs with at most `N` edges.** If for each `ε > 0` there is
a finite connected metric graph with at most `N` edges and with Gromov–Hausdorff distance less than
`ε` from the complete space `X`, then `X` is itself isometric to a finite connected metric graph
with at most `N` edges. -/
theorem exists_isometryEquiv_finiteMetricGraph [CompleteSpace X] {N : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : FiniteMetricGraph.{u}, Nat.card G.E ≤ N ∧
      correspondenceEGHDist G.Space X < ENNReal.ofReal ε) :
    ∃ G : FiniteMetricGraph.{0}, Nat.card G.E ≤ N ∧ Nonempty (X ≃ᵢ G.Space) := by
  choose G hGN hG using fun n : ℕ ↦ h (1 / (n + 1)) (by positivity)
  -- The diameters of the graphs are bounded.
  have hX : ediam (univ : Set X) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ediam_le_ediam_add_correspondenceEGHDist (Y := (G 0).Space))
    rw [correspondenceEGHDist_comm]
    exact ENNReal.add_ne_top.2 ⟨(isCompact_univ (X := (G 0).Space)).isBounded.ediam_ne_top,
      ENNReal.mul_ne_top (by simp) (hG 0).ne_top⟩
  set D := (ediam (univ : Set X)).toReal + 2 with hD
  have hGD (n : ℕ) : diam (univ : Set (G n).Space) ≤ D := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (ediam_le_ediam_add_correspondenceEGHDist (Y := X)).trans ?_
    rw [hD, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_two, ENNReal.ofReal_toReal hX]
    refine add_le_add le_rfl ?_
    calc 2 * correspondenceEGHDist (G n).Space X ≤ 2 * ENNReal.ofReal 1 := by
          gcongr
          exact (hG n).le.trans (ENNReal.ofReal_le_ofReal
            ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))
      _ = ENNReal.ofReal 2 := by simp
  -- Along an ultrafilter all graphs are the same, and the lengths converge.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hfin (m k : ℕ) : Finite (Multigraph (Fin m) (Fin k)) :=
    Finite.of_injective Multigraph.ends fun Γ Γ' h ↦ by cases Γ; cases Γ'; congr
  have key : ∀ᶠ n : ℕ in 𝒰,
      ∃ c : (m : Fin (N + 2)) × (k : Fin (N + 1)) × Multigraph (Fin m) (Fin k),
      ∃ (h : MetricGraphs.IsConnected c.2.2) (ℓ : Fin c.2.1 → ℝ≥0), (∀ e, ℓ e ≤ (2 * D).toNNReal) ∧
        correspondenceEGHDist (GraphSpace c.2.2 ℓ h) X ≤ ENNReal.ofReal (1 / (n + 1)) :=
    .of_forall fun n ↦ by
      obtain ⟨m, k, Γ, hΓ, ℓ, ⟨e⟩⟩ := (G n).exists_isometryEquiv_fin (hGN n)
      refine ⟨⟨m, k, Γ⟩, hΓ, ℓ, fun e' ↦ ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
        refine (length_le_two_mul_diam hΓ e').trans ?_
        rw [← e.range_eq_univ, ← image_univ, e.diam_image]
        linarith [hGD n]
      · refine (correspondenceEGHDist_triangle _ (G n).Space _).trans ?_
        rw [correspondenceEGHDist_eq_zero_of_isometryEquiv e.symm, zero_add]
        exact (hG n).le
  obtain ⟨⟨m, k, Γ⟩, hc⟩ := 𝒰.eventually_exists_iff.1 key
  obtain ⟨_, hΓ, -⟩ := hc.exists
  have hc' : ∀ n : ℕ, ∃ ℓ : Fin k → ℝ≥0, (∀ e, ℓ e ≤ (2 * D).toNNReal) ∧
      ((∃ (h : MetricGraphs.IsConnected Γ) (ℓ : Fin k → ℝ≥0),
        (∀ e, ℓ e ≤ (2 * D).toNNReal) ∧
          correspondenceEGHDist (GraphSpace Γ ℓ h) X ≤ ENNReal.ofReal (1 / (n + 1))) →
        correspondenceEGHDist (GraphSpace Γ ℓ hΓ) X ≤ ENNReal.ofReal (1 / (n + 1))) := by
    intro n
    by_cases hn : ∃ (h : MetricGraphs.IsConnected Γ) (ℓ : Fin k → ℝ≥0),
        (∀ e, ℓ e ≤ (2 * D).toNNReal) ∧
          correspondenceEGHDist (GraphSpace Γ ℓ h) X ≤ ENNReal.ofReal (1 / (n + 1))
    · obtain ⟨_, ℓ, h1, h2⟩ := hn
      exact ⟨ℓ, h1, fun _ ↦ h2⟩
    · exact ⟨0, fun _ ↦ zero_le, fun h ↦ absurd h hn⟩
  choose ℓ hℓ hℓ' using hc'
  obtain ⟨ℓ₀, -, hℓ₀⟩ := (isCompact_Icc (a := (0 : Fin k → ℝ≥0))
    (b := fun _ ↦ (2 * D).toNNReal)).ultrafilter_le_nhds (𝒰.map ℓ)
    (tendsto_principal.2 (.of_forall fun n ↦ ⟨fun _ ↦ zero_le, hℓ n⟩))
  have hlim : Tendsto ℓ 𝒰 (𝓝 ℓ₀) := hℓ₀
  -- The limit graph has distance zero from `X`.
  have hzero : correspondenceEGHDist (GraphSpace Γ ℓ₀ hΓ) X = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    set η : ℝ≥0 := ε / 2 / (Nat.card (Fin k) + 2) with hη
    have hη0 : 0 < η := by positivity
    have h1 : ∀ᶠ n in 𝒰, ∀ e, |(ℓ₀ e : ℝ) - ℓ n e| ≤ η := by
      refine eventually_all.2 fun e ↦ ?_
      have := (tendsto_pi_nhds.1 hlim e).eventually (Metric.ball_mem_nhds _ (NNReal.coe_pos.2 hη0))
      filter_upwards [this] with n hn
      rw [abs_sub_comm]
      exact (mem_ball.1 hn).le
    have h2 : ∀ᶠ n : ℕ in 𝒰, ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [ENNReal.ofReal_zero] at this
      exact h𝒰 (this.eventually_lt_const (by positivity))
    obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and hc)).exists
    calc correspondenceEGHDist (GraphSpace Γ ℓ₀ hΓ) X ≤
          correspondenceEGHDist (GraphSpace Γ ℓ₀ hΓ) (GraphSpace Γ (ℓ n) hΓ) +
            correspondenceEGHDist (GraphSpace Γ (ℓ n) hΓ) X := correspondenceEGHDist_triangle _ _ _
      _ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
          refine add_le_add ((correspondenceEGHDist_graphSpace_le hΓ hn1).trans_eq ?_)
            ((hℓ' n hn3).trans hn2.le)
          rw [hη, mul_div_cancel₀ _ (by positivity)]
      _ = ε := by rw [← ENNReal.coe_add, add_halves]
  obtain ⟨e⟩ := nonempty_isometryEquiv_of_correspondenceEGHDist_eq_zero hzero
  obtain ⟨G', hG', ⟨e'⟩⟩ := exists_finiteMetricGraph_isometryEquiv Γ ℓ₀ hΓ
  exact ⟨G', hG'.trans ((Nat.card_eq_fintype_card.trans (Fintype.card_fin _)).le.trans
    (Nat.lt_succ_iff.1 k.2)), ⟨e.symm.trans e'⟩⟩

/-- **Limits of graphs with a bounded number of edges** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Exercise 7.5.7 (1)): let the finite connected metric graphs `G i` have at
most `N` edges, and let them converge to the complete space `X`. Then `X` is isometric to a finite
connected metric graph with at most `N` edges. -/
theorem exists_isometryEquiv_finiteMetricGraph_of_tendsto [CompleteSpace X] {N : ℕ} {ι : Type*}
    {l : Filter ι} {G : ι → FiniteMetricGraph.{u}} (hN : ∃ᶠ i in l, Nat.card (G i).E ≤ N)
    (h : Tendsto (fun i ↦ correspondenceEGHDist (G i).Space X) l (𝓝 0)) :
    ∃ G' : FiniteMetricGraph.{0}, Nat.card G'.E ≤ N ∧ Nonempty (X ≃ᵢ G'.Space) :=
  exists_isometryEquiv_finiteMetricGraph fun _ hε ↦
    let ⟨i, h1, h2⟩ := (hN.and_eventually
      (h.eventually_lt_const (ENNReal.ofReal_pos.2 hε))).exists
    ⟨G i, h1, h2⟩

end Limits

end TopComb.LengthSpaceLimits

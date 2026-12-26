module

public import TopComb.MetricGraphs.Basic

/-!
# Shortest paths in metric graphs

A walk in a graph gives a curve in the metric graph whose length is the length of the walk. So if
the distances of the vertices are attained by walks, then the distances of all points are attained
by curves.

* `MetricGraph.isStrictlyIntrinsic_of_forall_exists_isWalk`: this statement.
* `MetricGraph.isStrictlyIntrinsic`: points at finite distance are joined by a shortest path if all
  edges have a positive length and only finitely many numbers occur as lengths. This includes finite
  graphs and the graphs all of whose edges have length `1`.
* `MetricGraph.isGeodesicSpace`: the same for connected graphs, as metric spaces.

For infinitely many lengths this fails in general, see `TopComb.MetricGraphs.Examples`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.2.2.
-/

@[expose] public section

open Set TauCeti TopComb.LengthStructures
open scoped ENNReal NNReal

namespace TopComb.MetricGraphs.MetricGraph

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}

/-- `x` and `y` are joined by a curve of length at most `A`. -/
private def PathLE {X : Type*} [PseudoEMetricSpace X] (x y : X) (A : ℝ≥0∞) : Prop :=
  ∃ γ : Path x y, eVariationOn γ univ ≤ A

private theorem PathLE.trans {X : Type*} [PseudoEMetricSpace X] {x y z : X} {A B : ℝ≥0∞}
    (h : PathLE x y A) (h' : PathLE y z B) : PathLE x z (A + B) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ⟩ := h'
  exact ⟨γ.trans δ, (Path.eVariationOn_trans γ δ).trans_le (add_le_add hγ hδ)⟩

private theorem PathLE.symm {X : Type*} [PseudoEMetricSpace X] {x y : X} {A : ℝ≥0∞}
    (h : PathLE x y A) : PathLE y x A := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ.symm, (Path.eVariationOn_symm γ).trans_le hγ⟩

private theorem pathLE_point (e : E) {s t : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ))
    (ht : t ∈ Icc 0 (ℓ e : ℝ)) :
    PathLE (point Γ ℓ e s) (point Γ ℓ e t) (ENNReal.ofReal |s - t|) := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact (this ht hs (le_of_not_ge hst)).symm
  obtain ⟨γ, hγ, hlen⟩ := exists_isCurveJoining_of_continuousOn hst
    (continuous_point (Γ := Γ) (ℓ := ℓ) e).continuousOn rfl rfl
  let p : Path (point Γ ℓ e s) (point Γ ℓ e t) :=
    { toFun := (Icc (0 : ℝ) 1).domRestrict γ
      continuous_toFun := hγ.continuousOn.domRestrict
      source' := hγ.source
      target' := hγ.target }
  refine ⟨p, le_of_eq ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), ← eVariationOn_point_Icc e hs.1 hst ht.2,
    ← hlen, ← p.eVariationOn_extend]
  exact eVariationOn.eq_of_eqOn fun t ht => p.extend_apply ht

private theorem pathLE_point_vertex (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) (b : Bool) :
    PathLE (point Γ ℓ e t) (vertex Γ ℓ (Γ.ends e b))
      (ENNReal.ofReal |t - endParam ℓ e b|) := by
  rw [← point_endParam]
  exact pathLE_point e ht (endParam_mem e b)

private theorem pathLE_vertex {u v : V} {L : List (E × Bool)} (h : IsWalk Γ u L v) :
    PathLE (vertex Γ ℓ u) (vertex Γ ℓ v) (walkLength ℓ L) := by
  induction L generalizing u with
  | nil =>
    obtain rfl : u = v := h
    exact ⟨Path.refl _, by rw [Path.eVariationOn_refl]; exact zero_le⟩
  | cons p L ih =>
    obtain ⟨rfl, h⟩ := h
    rw [walkLength_cons, ENNReal.coe_add]
    refine PathLE.trans ?_ (ih h)
    obtain ⟨e, b⟩ := p
    have h1 := pathLE_point_vertex (Γ := Γ) (ℓ := ℓ) e (endParam_mem e b) !b
    rw [point_endParam] at h1
    cases b <;> simpa using h1

variable (h : ∀ u v, vertexEDist Γ ℓ u v ≠ ∞ →
  ∃ L, IsWalk Γ u L v ∧ (walkLength ℓ L : ℝ≥0∞) = vertexEDist Γ ℓ u v)

include h

/-- If the distances of the vertices are attained by walks, then a point and a vertex at finite
distance are joined by a shortest path. -/
private theorem pathLE_edist_point_vertex (e : E) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e : ℝ)) (w : V)
    (hfin : edist (point Γ ℓ e t) (vertex Γ ℓ w) ≠ ∞) :
    PathLE (point Γ ℓ e t) (vertex Γ ℓ w) (edist (point Γ ℓ e t) (vertex Γ ℓ w)) := by
  rw [edist_point_vertex e ht] at hfin ⊢
  have key (b : Bool) (hb : vertexEDist Γ ℓ (Γ.ends e b) w ≠ ∞) :
      PathLE (point Γ ℓ e t) (vertex Γ ℓ w)
        (ENNReal.ofReal |t - endParam ℓ e b| + vertexEDist Γ ℓ (Γ.ends e b) w) := by
    obtain ⟨L, hL, hL'⟩ := h _ _ hb
    exact (pathLE_point_vertex e ht b).trans (hL' ▸ pathLE_vertex hL)
  have h0 := key false
  have h1 := key true
  rw [endParam_false, sub_zero, abs_of_nonneg ht.1] at h0
  rw [endParam_true, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h1
  rcases min_choice (ENNReal.ofReal t + vertexEDist Γ ℓ (Γ.ends e false) w)
    (ENNReal.ofReal (ℓ e - t) + vertexEDist Γ ℓ (Γ.ends e true) w) with h2 | h2
  · rw [h2] at hfin ⊢
    exact h0 (ENNReal.add_ne_top.1 hfin).2
  · rw [h2] at hfin ⊢
    exact h1 (ENNReal.add_ne_top.1 hfin).2

/-- **Shortest paths**: if the distances of the vertices are attained by walks, then any two points
at finite distance are joined by a shortest path. -/
theorem isStrictlyIntrinsic_of_forall_exists_isWalk : IsStrictlyIntrinsic (MetricGraph Γ ℓ) := by
  suffices H : ∀ x y : MetricGraph Γ ℓ, edist x y ≠ ∞ → PathLE x y (edist x y) by
    refine ⟨fun x y hxy => ?_⟩
    obtain ⟨γ, hγ⟩ := H x y hxy
    refine ⟨γ.extend, isCurveJoining_extend γ, le_antisymm (γ.eVariationOn_extend.trans_le hγ) ?_⟩
    exact (isCurveJoining_extend γ).edist_le
  intro x y
  induction x using ind with
  | hV u =>
    intro hxy
    induction y using ind with
    | hV v =>
      rw [edist_vertex_vertex] at hxy ⊢
      obtain ⟨L, hL, hL'⟩ := h u v hxy
      exact hL' ▸ pathLE_vertex hL
    | hE e t ht =>
      rw [edist_comm] at hxy ⊢
      exact (pathLE_edist_point_vertex h e ht u hxy).symm
  | hE e s hs =>
    induction y using ind with
    | hV v => exact pathLE_edist_point_vertex h e hs v
    | hE e' t ht =>
      have key (b : Bool) (hb : edist (vertex Γ ℓ (Γ.ends e b)) (point Γ ℓ e' t) ≠ ∞) :
          PathLE (point Γ ℓ e s) (point Γ ℓ e' t) (ENNReal.ofReal |s - endParam ℓ e b| +
            edist (vertex Γ ℓ (Γ.ends e b)) (point Γ ℓ e' t)) := by
        refine (pathLE_point_vertex e hs b).trans ?_
        rw [edist_comm] at hb ⊢
        exact (pathLE_edist_point_vertex h e' ht _ hb).symm
      have h0 := key false
      have h1 := key true
      rw [endParam_false, sub_zero, abs_of_nonneg hs.1] at h0
      rw [endParam_true, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at h1
      have h2 : min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e' t))
            (ENNReal.ofReal (ℓ e - s) + edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e' t)) ≠ ∞ →
          PathLE (point Γ ℓ e s) (point Γ ℓ e' t)
            (min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e' t))
              (ENNReal.ofReal (ℓ e - s) +
                edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e' t))) := by
        intro hfin
        rcases min_choice (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e' t))
          (ENNReal.ofReal (ℓ e - s) +
            edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e' t)) with h2 | h2
        · rw [h2] at hfin ⊢
          exact h0 (ENNReal.add_ne_top.1 hfin).2
        · rw [h2] at hfin ⊢
          exact h1 (ENNReal.add_ne_top.1 hfin).2
      by_cases hee : e = e'
      · subst hee
        rw [edist_point_point e hs ht]
        intro hfin
        rcases min_choice (ENNReal.ofReal |s - t|)
          (min (ENNReal.ofReal s + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e t))
            (ENNReal.ofReal (ℓ e - s) +
              edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e t))) with h3 | h3
        · rw [h3]
          exact pathLE_point e hs ht
        · rw [h3] at hfin ⊢
          exact h2 hfin
      · rw [edist_point_point_of_ne hee hs]
        exact h2

omit h

/-- **Shortest paths in metric graphs** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.2.10): if all edges have a positive length and only finitely many
numbers occur as lengths, for example if the graph is finite, then any two points at finite distance
are joined by a shortest path. -/
theorem isStrictlyIntrinsic (hpos : ∀ e, 0 < ℓ e) (hfin : (range ℓ).Finite) :
    IsStrictlyIntrinsic (MetricGraph Γ ℓ) :=
  isStrictlyIntrinsic_of_forall_exists_isWalk fun _ _ h => exists_isWalk_walkLength_eq hpos hfin h

/-- If all edges have the same positive length, then points at finite distance are joined by a
shortest path. -/
instance instIsStrictlyIntrinsicConst {c : ℝ≥0} [hc : NeZero c] :
    IsStrictlyIntrinsic (MetricGraph Γ fun _ => c) :=
  isStrictlyIntrinsic (fun _ => pos_iff_ne_zero.2 hc.out)
    ((finite_singleton c).subset (range_subset_iff.2 fun _ => rfl))

/-- A connected metric graph with positive lengths, of which there are finitely many, is a geodesic
space. -/
theorem isGeodesicSpace (h : IsConnected Γ) (hpos : ∀ e, 0 < ℓ e) (hfin : (range ℓ).Finite) :
    @IsGeodesicSpace (MetricGraph Γ ℓ) (metricSpace Γ ℓ h).toPseudoMetricSpace :=
  letI := metricSpace Γ ℓ h
  isStrictlyIntrinsic_iff_isGeodesicSpace.1 (isStrictlyIntrinsic hpos hfin)

end TopComb.MetricGraphs.MetricGraph

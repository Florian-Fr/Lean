module

public import TopComb.WheelPartitions.Collapse
public import TopComb.WheelPartitions.Measures

/-!
# Fully disproportionate wheel partitions

Theorem 1.2 of G. McCourt, D. McGinnis and S. Zerbib,
*Disproportionate families of convex partitions in the plane*, arXiv:2612.18899.

The closing side and the consecutive chords of a scaled parabola are
the sides of a polygon. The KKM theorem assigns their parameters so
that all exterior cells and the center have the prescribed masses.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology

namespace TopComb.WheelPartitions

variable {m : ℕ} {μ : Measure Plane} {x : Label m → ℝ} {R : ℝ}

theorem support_box (hb : Bornology.IsBounded μ.support) :
    ∃ R : ℝ, 0 < R ∧ ∀ᵐ p ∂μ, Box R p := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  refine ⟨8 * (|r| + 1), by positivity, ?_⟩
  filter_upwards [μ.support_mem_ae] with p hp
  have hle : ‖p‖ ≤ r := by simpa [Metric.mem_closedBall] using hr hp
  have h (i : Fin 2) : |p i| ≤ 8 * (|r| + 1) / 8 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le p i).trans (by linarith [le_abs_self r])
  exact ⟨h _, h _⟩

theorem vanishing_mass [IsFiniteMeasure μ] (hm : 2 ≤ m) (hR : 0 < R)
    (ha : μ ≪ volume) (hb : ∀ᵐ p ∂μ, Box R p) (i : Label m) (hx : x i = 0) :
    Tendsto (fun y => μ.real ((shape R y).cell i)) (𝓝[positive (Label m)] x) (𝓝 0) := by
  refine mass_zero i ?_
  have hae : ∀ᵐ p ∂μ, p 0 ≠ 0 := by
    simpa using ae_avoid_line ha (a := 1) (b := 0) (Or.inl one_ne_zero) 0
  rcases i with _ | (_ | j)
  · exact hae.mono fun _ hp => center_avoids hm hR hx hp
  · exact hb.mono fun _ hp => closing_avoids hm hR hx hp
  · by_cases hz : param x j = 0
    · filter_upwards [hae, hb] with p hp hbox
      exact lower_avoids hm hR j hx hbox hp fun hn => (hn hz).elim
    · have hl := ae_avoid_line ha (a := param x j ^ 2 - height x)
        (b := -param x j) (Or.inr (neg_ne_zero.mpr hz))
        (-(param x j) * (R * (height x - 1/2)))
      filter_upwards [hae, hb, hl] with p hp hbox hline
      exact lower_avoids hm hR j hx hbox hp fun _ => hline

theorem exists_frame [IsProbabilityMeasure μ] (ha : μ ≪ volume)
    (hb : Bornology.IsBounded μ.support) (hm : 2 ≤ m)
    (a : Label m → ℝ) (h : a ∈ positive (Label m)) :
    ∃ F : Frame m, F.Valid ∧ ∀ i, μ.real (F.cell i) = a i := by
  obtain ⟨R, hR, hr⟩ := support_box hb
  let f (y : Label m → ℝ) (i : Label m) := μ.real ((shape R y).cell i)
  have hc : ContinuousOn f (positive (Label m)) :=
    continuousOn_pi.mpr fun i => mass_continuous ha (fun _ => shape_valid hm hR)
      (continuous_shape_score hm hR) i
  obtain ⟨y, hy, he⟩ := prescribe f hc
    (fun _ hx => (shape_valid hm hR hx).total ha) a h
    (fun i _ _ hx => (vanishing_mass hm hR ha hr i hx).eventually (gt_mem_nhds (h.1 i)))
  exact ⟨shape R y, shape_valid hm hR hy, fun i => congrFun he i⟩

/-- A wheel of `m + 1` sides. The polygon is the convex hull of its
strictly exposed vertices. The closing side has outer label `some none`,
the consecutive sides have labels `some (some i)`, and the polygon has
label `none`. The ray from a vertex has direction away from the point `b`. -/
def IsWheel (C : Label m → Set Plane) : Prop :=
  (∀ i, IsClosed (C i) ∧ Convex ℝ (C i)) ∧ (⋃ i, C i) = univ ∧
  (∀ i j, i ≠ j → C i ∩ C j ⊆ frontier (C i)) ∧
  ∃ (v : Fin (m+1) → Plane) (b : Plane), Function.Injective v ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    C none = convexHull ℝ (range v) ∧ b ∈ interior (C none) ∧
    C (some none) = exterior b (v 0) (v (Fin.last m)) ∧
    ∀ i : Fin m, C (some (some i)) = exterior b (v i.castSucc) (v i.succ)

theorem Frame.Valid.isWheel {F : Frame m} (h : F.Valid) : IsWheel F.cell := by
  refine ⟨fun i => ⟨F.closed_cell i, F.convex_cell i⟩, F.cover, fun _ _ => h.boundary,
    F.vertex, F.hub, h.distinct, h.exposed, h.polygon, h.hub_interior, ?_,
    fun i => h.exterior_eq (some i)⟩
  change F.cell (some none) = exterior F.hub (F.pt (F.t 0)) (F.pt (F.t m))
  rw [h.start, h.finish]
  exact h.exterior_eq none

/-- **Theorem 1.2 of arXiv:2612.18899.** For every `n = m + 1 ≥ 3`,
an n-wheel realizes any prescribed positive vector of masses. -/
theorem wheel_partition [IsProbabilityMeasure μ] (ha : μ ≪ volume)
    (hb : Bornology.IsBounded μ.support) (hm : 2 ≤ m)
    (a : Label m → ℝ) (h : a ∈ positive (Label m)) :
    ∃ C : Label m → Set Plane, IsWheel C ∧ ∀ i, μ.real (C i) = a i := by
  obtain ⟨F, hv, he⟩ := exists_frame ha hb hm a h
  exact ⟨F.cell, hv.isWheel, he⟩

end TopComb.WheelPartitions

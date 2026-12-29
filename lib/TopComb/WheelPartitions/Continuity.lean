module

public import TopComb.WheelPartitions.Triangles

/-!
# Continuous triangle masses, including at collapsed intercepts
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

variable {P : Type*} [TopologicalSpace P]
  {U : P → Idx → Plane} {B R : P → Four}

theorem eventually_triangle (hU : Continuous U) (hB : Continuous B) (hR : Continuous R)
    {x : P} {p : Plane} {i : Idx} (h : side (U x) (B x) i p ≠ 0)
    (h' : side (U x) (B x) (i+1) p ≠ 0)
    (hg : 0 < R x i → gauge (U x) (B x) (R x) i p ≠ 1) :
    ∀ᶠ y in 𝓝 x, p ∈ triangle (U y) (B y) (R y) i ↔ p ∈ triangle (U x) (B x) (R x) i := by
  have hs (j : Idx) : ContinuousAt (fun y => side (U y) (B y) j p) x := by
    unfold side
    fun_prop
  have hr (j : Idx) : ContinuousAt (fun y => R y j) x :=
    ((continuous_apply j).comp hR).continuousAt
  rcases h.lt_or_gt with hi | hi
  · filter_upwards [(hs i).eventually_lt continuousAt_const hi] with y hy
    exact iff_of_false (fun hp => hy.not_ge hp.1.1) (fun hp => hi.not_ge hp.1.1)
  rcases h'.lt_or_gt with hj | hj
  · filter_upwards [(hs _).eventually_lt continuousAt_const hj] with y hy
    exact iff_of_false (fun hp => hy.not_ge hp.1.2) (fun hp => hj.not_ge hp.1.2)
  rcases lt_or_ge 0 (R x i) with hr1 | hr1
  swap
  · have ha := hr1.trans_lt hi
    filter_upwards [(hr _).eventually_lt (hs _) ha] with y hy
    exact iff_of_false (fun hp => hy.not_ge (bounds_of_mem hp).1)
      (fun hp => ha.not_ge (bounds_of_mem hp).1)
  rcases lt_or_ge 0 (R x (i+1)) with hr2 | hr2
  swap
  · have ha := hr2.trans_lt hj
    filter_upwards [(hr _).eventually_lt (hs _) ha] with y hy
    exact iff_of_false (fun hp => hy.not_ge (bounds_of_mem hp).2)
      (fun hp => ha.not_ge (bounds_of_mem hp).2)
  have hh : ContinuousAt (fun y => gauge (U y) (B y) (R y) i p) x :=
    ((hs _).div (hr _) hr1.ne').add ((hs _).div (hr _) hr2.ne')
  rcases (hg hr1).lt_or_gt with he | he
  · filter_upwards [hh.eventually_lt continuousAt_const he,
      continuousAt_const.eventually_lt (hs i) hi,
      continuousAt_const.eventually_lt (hs (i+1)) hj,
      continuousAt_const.eventually_lt (hr i) hr1,
      continuousAt_const.eventually_lt (hr (i+1)) hr2] with y hy h1 h2 h3 h4
    exact iff_of_true ⟨⟨h1.le, h2.le⟩, h3, h4, hy.le⟩ ⟨⟨hi.le, hj.le⟩, hr1, hr2, he.le⟩
  · filter_upwards [continuousAt_const.eventually_lt hh he] with y hy
    exact iff_of_false (fun hp => hy.not_ge hp.2.2.2) (fun hp => he.not_ge hp.2.2.2)

theorem continuous_masses [FirstCountableTopology P] [IsFiniteMeasure μ] (ha : μ ≪ volume)
    (hU : Continuous U) (hB : Continuous B) (hR : Continuous R)
    (hq : ∀ x, Quarters μ (U x) (B x)) :
    Continuous (fun x => masses μ (U x) (B x) (R x)) := by
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun x => ?_
  have hg : ∀ᵐ p ∂μ, 0 < R x i → gauge (U x) (B x) (R x) i p ≠ 1 := by
    by_cases hi : 0 < R x i
    · rw [ae_iff]
      simpa [hi] using ((hq x).transverse ha).gauge_null (b := B x) ha hi
    exact ae_of_all _ fun _ h => (hi h).elim
  refine (ENNReal.tendsto_toReal (measure_ne_top μ (triangle (U x) (B x) (R x) i))).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 x)
      closed_triangle.measurableSet (As := fun y => triangle (U y) (B y) (R y) i)
      (fun _ => closed_triangle.measurableSet) ?_)
  filter_upwards [(hq x).ae_side ha i, (hq x).ae_side ha (i+1), hg] with p h h' hh
  exact eventually_triangle hU hB hR h h' hh

theorem Quarters.tendsto_masses [IsFiniteMeasure μ] (h : Quarters μ u b) (i : Idx) :
    Tendsto (fun R => masses μ u b (fun _ => R) i) atTop (𝓝 (1/4)) := by
  rw [← h.2.2.2 i]
  refine (ENNReal.tendsto_toReal (measure_ne_top μ (sector u b i))).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      closed_sector.measurableSet (As := fun R => triangle u b (fun _ => R) i)
      (fun _ => closed_triangle.measurableSet) ?_)
  refine ae_of_all _ fun p => ?_
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (side u b i p + side u b (i+1) p)] with R hR hR'
  exact ⟨fun hp => hp.1, fun hp => ⟨hp, hR, hR,
    (add_div _ _ _).symm.le.trans ((div_le_one hR).mpr hR')⟩⟩

end TopComb.WheelPartitions.Cobweb

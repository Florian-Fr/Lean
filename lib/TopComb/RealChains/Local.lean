module

public import TopComb.RealChains.Maximal

/-!
# Positive and finite surface mass in a chart

Every neighborhood of a point on a maximal stratum has positive
surface measure. Small enough neighborhoods have finite measure.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

open scoped MeasureTheory NNReal
open MeasureTheory.Measure

variable {n : ℕ} {a r : ℕ → ℕ}
variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]

open Metric

variable {x : Ambient n a}

theorem near_positive (h : Maximum n a r) (hx : x ∈ stratum n a r)
    {s : Set (Ambient n a)} (hs : s ∈ 𝓝 x) : surface n a s ≠ 0 := by
  intro hz
  let := borel (Param n a r)
  have : BorelSpace (Param n a r) := ⟨rfl⟩
  obtain ⟨e,j,hj⟩ := chart_at x hx
  let p := unpack e j x
  have hp : pack e p = x := right_inverse e j x hx hj
  let U := s ∩ regular e j
  have hu : pack e ⁻¹' U ∈ 𝓝 p := (differentiable_pack e).continuous.continuousAt
    (show U ∈ 𝓝 (pack e p) by rw [hp]; exact inter_mem hs ((regular_open e j).mem_nhds hj))
  have hh : pack e ⁻¹' U ⊆ unpack e j '' (U ∩ locus n a) := fun w hw =>
    ⟨pack e w,⟨hw,(pack_mem e w h.1 (full_of_regular e j w hw.2)).1⟩,
      left_inverse e j w h.1 hw.2⟩
  rw [surface,restrict_apply' (closed n a).measurableSet,top_eq h,← count h.1] at hz
  have hd : DifferentiableOn ℝ (unpack e j) (U ∩ locus n a) :=
    (differentiable_unpack e j).mono fun _ hg => hg.1.2
  have hsub : U ∩ locus n a ⊆ s ∩ locus n a := fun _ hv => ⟨hv.1.1,hv.2⟩
  have ht := hd.hausdorffMeasure_image_eq_zero (by positivity) (measure_mono_null hsub hz)
  exact (measure_pos_of_mem_nhds μH[(finrank ℝ (Param n a r) : ℝ)] hu).ne'
    (measure_mono_null hh ht)

theorem finite_image (e : Axes n a r) (p : Param n a r) :
    μH[(finrank ℝ (Param n a r) : ℝ)] (pack e '' closedBall p 1) < ⊤ := by
  let := borel (Param n a r)
  have : BorelSpace (Param n a r) := ⟨rfl⟩
  have hc : ContDiff ℝ 1 (pack e) := by
    unfold pack graph residue
    fun_prop
  obtain ⟨C,hC⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall p 1) (isCompact_closedBall p 1)
  apply (hC.hausdorffMeasure_image_le (by positivity)).trans_lt
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (by finiteness) ((isCompact_closedBall p 1).measure_lt_top)

end TopComb.RealChains

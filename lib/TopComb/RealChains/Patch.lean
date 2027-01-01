module

public import TopComb.RealChains.Local

/-!
# A finite patch of positive measure

Near any point of a largest stratum the locus is covered by the
image of a closed ball under the polynomial parametrization.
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

theorem near_finite (h : Maximum n a r) {x : Ambient n a} (hx : x ∈ stratum n a r) :
    ∃ S ∈ 𝓝 x, surface n a S < ⊤ := by
  obtain ⟨e,j,hj⟩ := chart_at x hx
  let p := unpack e j x
  have hu : ContinuousAt (unpack e j) x :=
    ((differentiable_unpack e j x hj).continuousWithinAt).continuousAt
      ((regular_open e j).mem_nhds hj)
  refine ⟨regular e j ∩ unpack e j ⁻¹' closedBall p 1,
    inter_mem ((regular_open e j).mem_nhds hj) (hu (closedBall_mem_nhds p zero_lt_one)),?_⟩
  rw [surface,restrict_apply' (closed n a).measurableSet,top_eq h,← count h.1]
  apply lt_of_le_of_lt _ (finite_image e p)
  apply measure_mono
  rintro d ⟨⟨hd,hw⟩,hc⟩
  exact ⟨_,hw,right_inverse e j d (pinned e j d h hd hc) hd⟩

theorem patch (n : ℕ) (a : ℕ → ℕ)
    [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)] :
    ∃ x : Ambient n a, ∃ R : ℝ, 0 < R ∧ surface n a (ball x R) < ⊤ ∧
      ∀ t : ℝ, 0 < t → surface n a (ball x t) ≠ 0 := by
  obtain ⟨s,hs⟩ := maximum_exists n a
  obtain ⟨x,hx⟩ := exists_iff.mpr hs.1
  obtain ⟨S,hS,hf⟩ := near_finite hs hx
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hS
  exact ⟨x,R,hR,(measure_mono hr).trans_lt hf,fun _ ht =>
    near_positive hs hx (ball_mem_nhds x ht)⟩

end TopComb.RealChains

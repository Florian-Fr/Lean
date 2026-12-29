module

public import TopComb.WheelPartitions.Cobweb
public import TopComb.WheelPartitions.Rotating

/-!
# Prescribed cobweb masses for planar probabilities
-/

@[expose] public section

open MeasureTheory Set

namespace TopComb.WheelPartitions.Cobweb

/-- **Theorem 1.4 of arXiv:2612.18899.** A cobweb has four triangular regions
of mass `c / 4` and four exterior regions of mass `(1 - c) / 4`. No bound
on the support is needed. -/
theorem cobweb_partition {μ : Measure Plane} [IsProbabilityMeasure μ] (ha : μ ≪ volume)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ T E : Idx → Set Plane, IsCobweb T E ∧ (∀ i, μ.real (T i) = c/4) ∧
      ∀ i, μ.real (E i) = (1-c)/4 := by
  obtain ⟨P,τ,hf,hk,hs,u,b,hu,hb,hq,hr⟩ := rotating ha
  exact exists_cobweb_of_quarters ha hc hc' u b hu hb hq hr

end TopComb.WheelPartitions.Cobweb

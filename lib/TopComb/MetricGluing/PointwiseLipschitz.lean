module

public import TopComb.LengthStructures.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps with a pointwise Lipschitz condition

Let `f` be a map between pseudo extended metric spaces such that for every point `x` and all points
`y` near `x` the distance of `f x` and `f y` is at most `C * edist x y`. The neighbourhood of `x`
depends on `x`, and nothing is assumed on the distance of `f y` and `f y'` for two points near `x`.
Then `f` increases the length of a curve at most by the factor `C`
(`edist_le_mul_eVariationOn_of_eventually`), and on a length space `f` is Lipschitz with constant
`C` (`lipschitzWith_of_eventually`). The version for maps that are Lipschitz on a neighbourhood of
each point is in `TopComb.LengthStructures.LocalProperties`.

This is the tool to compare a space with a space that is glued from its pieces: it is enough to
compare the distances from a point to the points near it.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 2.4.14.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y} {C : ℝ≥0}

/-- If near each point `γ t` of a curve the distance of `f (γ t)` and `f y` is at most
`C * edist (γ t) y`, where `C ≠ 0`, then the distance of the images of the ends of the curve is at
most `C` times the length. -/
theorem edist_le_mul_eVariationOn_of_eventually {γ : ℝ → X} {a b : ℝ} (hC : C ≠ 0)
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hf : ∀ t ∈ Icc a b, ∀ᶠ y in 𝓝 (γ t), edist (f (γ t)) (f y) ≤ C * edist (γ t) y) :
    edist (f (γ a)) (f (γ b)) ≤ C * eVariationOn γ (Icc a b) := by
  by_cases hfin : eVariationOn γ (Icc a b) = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC)]
    exact le_top
  have hadm : (ofMetric X).Adm γ a b := ⟨hab, hγ⟩
  have hlen : ContinuousOn (fun t => eVariationOn γ (Icc a t)) (Icc a b) :=
    (ofMetric X).continuousOn_len hadm hfin
  have hcont : ContinuousOn (fun t => edist (f (γ a)) (f (γ t))) (Icc a b) := by
    have h : ContinuousOn (f ∘ γ) (Icc a b) := by
      intro t ht
      have h1 : ContinuousAt f (γ t) := by
        refine tendsto_iff_edist_tendsto_0.2 ?_
        have h2 : Tendsto (fun y => C * edist (γ t) y) (𝓝 (γ t)) (𝓝 0) := by
          have h3 : Tendsto (fun y => edist (γ t) y) (𝓝 (γ t)) (𝓝 0) := by
            have h4 : Continuous fun y => edist (γ t) y := continuous_const.edist continuous_id
            simpa only [edist_self] using h4.tendsto (γ t)
          simpa using ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h3 (.inr ENNReal.coe_ne_top)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
          (.of_forall fun _ => bot_le) ?_
        filter_upwards [hf t ht] with y hy
        rwa [edist_comm]
      exact h1.comp_continuousWithinAt (hγ t ht)
    exact fun t ht => tendsto_const_nhds.edist (h t ht)
  have hsub : Icc a b ⊆ {t | edist (f (γ a)) (f (γ t)) ≤ C * eVariationOn γ (Icc a t)} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp) fun t ht u hu => ?_
    · rw [inter_comm]
      exact isClosed_Icc.isClosed_le hcont (ENNReal.continuous_const_mul ENNReal.coe_ne_top
        |>.comp_continuousOn hlen)
    · have h := ((hγ t (Ico_subset_Icc_self ht.2)).eventually (hf t (Ico_subset_Icc_self ht.2)))
      have h1 : ∀ᶠ s in 𝓝[>] t, edist (f (γ t)) (f (γ s)) ≤ C * edist (γ t) (γ s) :=
        h.filter_mono (nhdsWithin_le_of_mem (mem_of_superset
          (Ioc_mem_nhdsGT ht.2.2) (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.2.1))))
      obtain ⟨s, ⟨hs, hs'⟩, hsb⟩ :=
        ((h1.and (Ioc_mem_nhdsGT hu)).and (Ioc_mem_nhdsGT ht.2.2)).exists
      refine ⟨s, ?_, hs'⟩
      have h2 := (ofMetric X).len_add_len (γ := γ) (a := a) (b := t) (c := s)
        ⟨ht.2.1.trans hs'.1.le, hγ.mono (Icc_subset_Icc_right hsb.2)⟩ ht.2.1 hs'.1.le
      simp only [ofMetric_len] at h2
      calc edist (f (γ a)) (f (γ s))
          ≤ edist (f (γ a)) (f (γ t)) + edist (f (γ t)) (f (γ s)) := edist_triangle _ _ _
        _ ≤ C * eVariationOn γ (Icc a t) + C * eVariationOn γ (Icc t s) := by
            refine add_le_add ht.1 (hs.trans ?_)
            gcongr
            exact eVariationOn.edist_le γ (left_mem_Icc.2 hs'.1.le) (right_mem_Icc.2 hs'.1.le)
        _ = C * eVariationOn γ (Icc a s) := by rw [← mul_add, h2]
  exact hsub (right_mem_Icc.2 hab)

/-- **Pointwise Lipschitz maps on length spaces.** Let `X` be a length space and `C ≠ 0`. If for
every `x` and all `y` near `x` the distance of `f x` and `f y` is at most `C * edist x y`, then `f`
is Lipschitz with constant `C`. -/
theorem lipschitzWith_of_eventually [IsLengthSpace X] (hC : C ≠ 0)
    (hf : ∀ x, ∀ᶠ y in 𝓝 x, edist (f x) (f y) ≤ C * edist x y) : LipschitzWith C f := by
  intro x y
  have hC' : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC
  rw [IsLengthSpace.edist_eq_iInf x y, ENNReal.mul_iInf_of_ne hC' ENNReal.coe_ne_top]
  refine le_iInf fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne hC' ENNReal.coe_ne_top]
  refine le_iInf fun hγ => ?_
  have h := edist_le_mul_eVariationOn_of_eventually hC zero_le_one hγ.continuousOn
    fun t _ => hf (γ t)
  rwa [hγ.source, hγ.target] at h

end TopComb.MetricGluing

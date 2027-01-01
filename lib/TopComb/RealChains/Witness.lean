module

public import TopComb.RealChains.Patch

/-!
# Existence of a conditional probability and the seven-arrow obstruction

A continuous bounded weight supported in a chart has finite positive
mass. The dimension vector in Conjecture 5.1 therefore gives an
actual probability law for which the proposed equality fails.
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

theorem mass_eq (f : Ambient n a → ℝ≥0∞) :
    mass f = ∫⁻ x, f x ∂surface n a := by
  rw [mass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

/-- There are bounded continuous weights with finite positive surface integral. -/
theorem exists_law (n : ℕ) (a : ℕ → ℕ)
    [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)] :
    ∃ f : Ambient n a → ℝ≥0∞, Continuous f ∧
      (∃ R : ℝ, ∀ x, f x ≤ ENNReal.ofReal R) ∧
      mass f ≠ 0 ∧ mass f ≠ ⊤ ∧ IsProbabilityMeasure (law f) := by
  obtain ⟨x,R,hR,hf,hp⟩ := patch n a
  let f : Ambient n a → ℝ≥0∞ := fun y => ENNReal.ofReal (R - dist y x)
  have hc : Continuous f := ENNReal.continuous_ofReal.comp
    (show Continuous (fun y => R - dist y x) by fun_prop)
  have hb (y) : f y ≤ ENNReal.ofReal R :=
    ENNReal.ofReal_le_ofReal (sub_le_self _ dist_nonneg)
  have hz : mass f ≠ 0 := by
    intro h
    rw [mass_eq,lintegral_eq_zero_iff hc.measurable] at h
    have hh := ae_iff.mp h
    refine hp R hR (measure_mono_null ?_ hh)
    intro y hy
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (mem_ball.mp hy))).ne'
  have ht : mass f ≠ ⊤ := by
    rw [mass_eq]
    have hu : f ≤ (ball x R).indicator (fun _ => ENNReal.ofReal R) := by
      intro y
      by_cases hy : y ∈ ball x R
      · rw [indicator_of_mem hy]
        exact hb y
      rw [indicator_of_notMem hy]
      exact le_of_eq (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr
        (le_of_not_gt (mt mem_ball.mpr hy))))
    apply ne_of_lt
    refine (lintegral_mono hu).trans_lt ?_
    rw [lintegral_indicator measurableSet_ball,lintegral_const,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  exact ⟨f,hc,⟨R,hb⟩,hz,ht,probability f hz ht⟩

/-- A probability law witnessing the failure of Conjecture 5.1. -/
theorem seven_law :
    let _ := borel (Ambient 7 seven)
    let _ : BorelSpace (Ambient 7 seven) := ⟨rfl⟩
    LocalTest 7 seven ∧ euler 7 seven = 0 ∧
      ∃ f : Ambient 7 seven → ℝ≥0∞, Continuous f ∧ IsProbabilityMeasure (law f) ∧
        ∀ᵐ d ∂law f, total 7 seven (ranks d) = 2 := by
  intro _ _
  obtain ⟨f,hc,_,_,_,hp⟩ := exists_law 7 seven
  exact ⟨seven_test,seven_euler,f,hc,hp,seven_ae f⟩

end TopComb.RealChains

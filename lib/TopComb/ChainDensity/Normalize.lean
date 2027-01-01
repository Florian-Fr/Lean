module

public import TopComb.ChainDensity.Tent

/-!
# A density adapted to a surface patch

Dividing a tent by its ambient mass preserves the positivity
set, so it is enough to choose a ball in an appropriate chart.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt TopComb.RealChains TopComb.RealChainMetric Filter
open MeasureTheory MeasureTheory.Measure Metric
open scoped MeasureTheory Topology ENNReal NNReal Classical

namespace TopComb.ChainDensity

variable {n : ℕ} {a r s : ℕ → ℕ}
variable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]

theorem normalize {x : E} {R : ℝ} {ν μ : Measure E}
    (hp : 0 < ν (ball x R)) (hf : ν (ball x R) < ⊤) (hm : μ (ball x R) < ⊤) :
    ∃ g : E → ℝ, Density ν g ∧
      (∀ y, 0 < weightOf g y ↔ y ∈ ball x R) ∧
      (∫⁻ y, weightOf g y ∂μ) < ⊤ := by
  let C := (∫⁻ y, tent x R y ∂ν)⁻¹
  have hc : C ≠ ⊤ := ENNReal.inv_ne_top.mpr (tent_positive hp)
  have hn : C ≠ 0 := ENNReal.inv_ne_zero.mpr (tent_finite hf).ne
  let f := fun y => C * tent x R y
  have hf₁ : Continuous f :=
    (ENNReal.continuous_const_mul hc).comp (tent_continuous x R)
  have hu (y : E) : f y ≤ C * ENNReal.ofReal R :=
    mul_le_mul_right (tent_bound x R y) C
  have ht : C * ENNReal.ofReal R < ⊤ :=
    ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) ENNReal.ofReal_lt_top
  have hf₂ (y : E) : f y ≠ ⊤ := ((hu y).trans_lt ht).ne
  let g := fun y => (f y).toReal
  have he : weightOf g = f := funext fun y => ENNReal.ofReal_toReal (hf₂ y)
  refine ⟨g,⟨?_,?_,?_⟩,?_,?_⟩
  · exact continuous_iff_continuousAt.mpr fun y =>
      (ENNReal.continuousAt_toReal (hf₂ y)).comp hf₁.continuousAt
  · exact ⟨_,fun y => ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ht.ne (hu y)⟩⟩
  · rw [he]
    unfold f
    rw [lintegral_const_mul C (tent_continuous x R).measurable]
    exact ENNReal.inv_mul_cancel (tent_positive hp) (tent_finite hf).ne
  · intro y
    rw [he]
    change 0 < C * ENNReal.ofReal (R - dist y x) ↔ _
    rw [pos_iff_ne_zero,mul_ne_zero_iff, and_iff_right hn,← pos_iff_ne_zero,
      ENNReal.ofReal_pos,sub_pos,mem_ball]
  rw [he]
  unfold f
  rw [lintegral_const_mul C (tent_continuous x R).measurable]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (tent_finite hm)

end TopComb.ChainDensity

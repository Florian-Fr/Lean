module

public import AdmissiblePrescribable.PLTop.Surgery.Par.LegNear

@[expose] public section

/-!
# The saturated middle stays near the `G`-ribbon (C1♭, for the field `S8Data.hthin`)

Where the depth is full (`D m = 1`) and `‖z‖ ≤ 1/4`, the box map has the chart form
`Q = GWs + dispS (z₀/εc, (ε₁/εc) z)` (`SBox.Data.Q_sat`, at the shifted base). The step
displacement is linearly bounded, `‖S.disp s v‖ ≤ C ‖v‖` (`Steps.exists_norm_disp_le`). In the
middle `t ∈ [μ, 1 − μ]`, if `λ τ ≤ μ`, then `|z₀| ≤ μ` (`abs_z0_le_of_mid`). So

`‖Q t m z − GWs t m ‖z‖‖ ≤ C · max μ (ε₁ ‖z‖)` (`norm_sat_sub_le`).

With a bound `‖GWs t m ρ − GW t 0‖ ≤ κ_W` from the instantiation (the shift is
`G(W + (z₀ + dep) • v) − G(W)` with `‖v‖ ≤ ε₀`, plus the `M`-offset `O(ε₁)`), every saturated point
lies within `C · max μ ε₁ + κ_W` of the `G`-curve `GW (·, 0)`.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable

namespace Steps

variable {d p : ℕ} (S : Steps d p)

/-- **The step displacement is linearly bounded**, uniformly in the base point. -/
theorem exists_norm_disp_le : ∃ C, 0 ≤ C ∧ ∀ s z, ‖S.disp s z‖ ≤ C * ‖z‖ := by
  set A := LinearMap.toContinuousLinearMap (Matrix.mulVecLin S.N₀)
  refine ⟨‖A‖ + ∑ k, ‖S.w k‖, by positivity, fun s z => ?_⟩
  rw [disp, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (A.le_opNorm z) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact (abs_clampS_le (S.ramp_nonneg k s)).trans
    ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm z _))

end Steps

namespace SBox

variable {k nN d : ℕ} {D : Data k nN d} {tlo thi : ℝ}

namespace Data

/-- **The saturated middle is within `C · max μ (ε₁ ‖z‖)` of the shifted base `GWs`.** -/
theorem norm_sat_sub_le (hD : Good D tlo thi) (hlam : 0 ≤ D.lam) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s v, ‖D.S.disp s v‖ ≤ C * ‖v‖) {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ))
    {m : Fin k → ℝ} (hDm : D.D m = 1) (hτ : D.lam * D.τ m ≤ D.μ) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖D.Q t m z - D.GWs t m ‖z‖‖ ≤ C * max D.μ (D.ε₁ * ‖z‖) := by
  have hεc := hD.hεc
  rw [Q_sat hD ht hDm hz, add_sub_cancel_left, dispS, norm_smul, Real.norm_of_nonneg hεc.le]
  set r := max D.μ (D.ε₁ * ‖z‖)
  have hcons : ‖(Fin.cons (D.z0 t m ‖z‖ / D.εc) ((D.ε₁ / D.εc) • z) : Fin (nN + 1) → ℝ)‖ ≤
      r / D.εc := by
    refine Box.norm_cons_le ?_ ?_
    · rw [abs_div, abs_of_pos hεc]
      exact div_le_div_of_nonneg_right ((abs_z0_le_of_mid hD hlam ht hτ _).trans (le_max_left _ _))
        hεc.le
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hD.hε₁ hεc.le), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hεc.le
  calc D.εc * ‖D.S.disp (D.sWs t m ‖z‖) _‖ ≤ D.εc * (C * (r / D.εc)) :=
        mul_le_mul_of_nonneg_left ((hC _ _).trans (mul_le_mul_of_nonneg_left hcons hC0)) hεc.le
    _ = C * r := by field_simp

end Data

end SBox

end AdmissiblePrescribable

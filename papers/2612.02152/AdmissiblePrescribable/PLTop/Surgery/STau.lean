module

public import AdmissiblePrescribable.PLTop.Surgery.SBoxPL

@[expose] public section

/-!
# The push `τ` and the excursion depth `D` on the `M`-box (C1♭)

* `Dfun m = c01 (2 - 2 ‖m‖)`: `1` for `‖m‖ ≤ 1/2`, `0` for `‖m‖ ≥ 1`.
* `τfun μ' c₂ m₀ r m = min μ' (c₂ · max 0 (r - ‖m - m₀‖))`: a PL bump of height `μ'` around `m₀`.

If `‖m₀‖ + r ≤ 1/2` then `τ > 0` forces `D = 1` (`D_of_tau_pos`); if `r < ‖m₀‖` then `τ = 0`
near `0` (`tau_eq_zero_near_zero`), so the surgery leaves `F` unchanged near `u_X`, `u_Y`.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable

namespace SBox

open Box (c01 c01_nonneg c01_le_one c01_of_nonpos c01_of_one_le)

variable {k : ℕ}

/-- The excursion depth. -/
def Dfun (m : Fin k → ℝ) : ℝ := c01 (2 - 2 * ‖m‖)

/-- The push. -/
def τfun (μ' c₂ : ℝ) (m₀ : Fin k → ℝ) (r : ℝ) (m : Fin k → ℝ) : ℝ :=
  min μ' (c₂ * max 0 (r - ‖m - m₀‖))

theorem Dfun_mem (m : Fin k → ℝ) : Dfun m ∈ Icc (0 : ℝ) 1 := ⟨c01_nonneg _, c01_le_one _⟩

theorem Dfun_of_le {m : Fin k → ℝ} (h : ‖m‖ ≤ 1 / 2) : Dfun m = 1 := c01_of_one_le (by linarith)

theorem Dfun_of_ge {m : Fin k → ℝ} (h : 1 ≤ ‖m‖) : Dfun m = 0 := c01_of_nonpos (by linarith)

theorem isPL_Dfun : TauCeti.IsPiecewiseAffineOn (Dfun (k := k)) univ :=
  Box.pl_c01 ((TauCeti.isPiecewiseAffineOn_const 2 _).sub (Box.pl_const_mul (isPL_norm k) 2))

theorem isPL_τfun (μ' c₂ : ℝ) (m₀ : Fin k → ℝ) (r : ℝ) :
    TauCeti.IsPiecewiseAffineOn (τfun μ' c₂ m₀ r) univ := by
  have hn : TauCeti.IsPiecewiseAffineOn (fun m : Fin k → ℝ => ‖m - m₀‖) univ :=
    (isPL_norm k).comp (Box.pl_vsub (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin k → ℝ)) univ) (TauCeti.isPiecewiseAffineOn_vconst m₀ _))
      (mapsTo_univ _ _)
  exact (TauCeti.isPiecewiseAffineOn_const μ' _).min (Box.pl_const_mul
    ((TauCeti.isPiecewiseAffineOn_const 0 _).max ((TauCeti.isPiecewiseAffineOn_const r _).sub hn)) c₂)

variable {μ' c₂ r : ℝ} {m₀ : Fin k → ℝ}

theorem τfun_nonneg (hμ' : 0 ≤ μ') (hc₂ : 0 ≤ c₂) (m : Fin k → ℝ) : 0 ≤ τfun μ' c₂ m₀ r m :=
  le_min hμ' (mul_nonneg hc₂ (le_max_left _ _))

theorem τfun_le (m : Fin k → ℝ) : τfun μ' c₂ m₀ r m ≤ μ' := min_le_left _ _

theorem τfun_of_far {m : Fin k → ℝ} (h : r ≤ ‖m - m₀‖) (hμ' : 0 ≤ μ') :
    τfun μ' c₂ m₀ r m = 0 := by
  rw [τfun, max_eq_left (by linarith), mul_zero, min_eq_right hμ']

theorem τfun_pos {m : Fin k → ℝ} (hμ' : 0 ≤ μ') (h : 0 < τfun μ' c₂ m₀ r m) : ‖m - m₀‖ < r := by
  by_contra h'
  rw [τfun_of_far (not_lt.1 h') hμ'] at h
  exact lt_irrefl _ h

/-- **The push lives where the depth is `1`.** -/
theorem D_of_tau_pos (hμ' : 0 ≤ μ') (hm₀ : ‖m₀‖ + r ≤ 1 / 2) {m : Fin k → ℝ}
    (h : 0 < τfun μ' c₂ m₀ r m) : Dfun m = 1 := by
  have h1 := τfun_pos hμ' h
  have h2 : ‖m‖ ≤ ‖m - m₀‖ + ‖m₀‖ := by
    calc ‖m‖ = ‖(m - m₀) + m₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  exact Dfun_of_le (by linarith)

/-- **No push near `0`.** -/
theorem tau_eq_zero_near_zero (hμ' : 0 ≤ μ') {m : Fin k → ℝ} (h : ‖m‖ ≤ ‖m₀‖ - r) :
    τfun μ' c₂ m₀ r m = 0 := by
  refine τfun_of_far ?_ hμ'
  have : ‖m₀‖ ≤ ‖m - m₀‖ + ‖m‖ := by
    calc ‖m₀‖ = ‖m - (m - m₀)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖m‖ + ‖m - m₀‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

/-- **The full push on the inner ball.** -/
theorem τfun_of_near (hc₂ : 0 ≤ c₂) {m : Fin k → ℝ} (h : μ' ≤ c₂ * (r - ‖m - m₀‖)) :
    τfun μ' c₂ m₀ r m = μ' := by
  rw [τfun, min_eq_left (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hc₂))]

end SBox

end AdmissiblePrescribable

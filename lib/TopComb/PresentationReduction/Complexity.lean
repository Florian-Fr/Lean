module

public import TopComb.PresentationReduction.Recurrence

/-!
# Multiplication-time column reduction

For every exponent `ω > 2`, with a square product of side `s` charged
`s^ω`, the algorithm costs at most a constant depending only on `ω`
times `(m+n) n^(ω-1)` for positive column bound `n`.
-/

@[expose] public section

noncomputable section

namespace TopComb.PresentationReduction

/-- The growth factor of the cost per row when column capacity doubles. -/
def scale (ω : ℝ) := (2 : ℝ)^(ω-1)

variable {ω : ℝ} {m n : ℕ}

theorem scale_gt (h : 2 < ω) : 2 < scale ω := by
  have hh : (1 : ℝ) < ω-1 := by linarith
  simpa [scale] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hh

theorem power_eq (x : ℝ) (d : ℕ) :
    ((2:ℝ)^x)^d = ((2:ℝ)^d)^x := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem square_spec (ω : ℝ) (d : ℕ) :
    square (scale ω) d = ((2:ℝ)^d)^ω := by
  unfold square scale
  rw [mul_comm,← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),sub_add_cancel,power_eq]

theorem depth_le (hn : 0 < n) {r : ℕ} (hr : r ≤ n) :
    2^depth r ≤ 2*n := by
  unfold depth
  by_cases h : r ≤ 1
  · rw [Nat.clog_of_right_le_one h,pow_zero]
    omega
  have hpos := Nat.clog_pos (by decide : 1 < 2) (lt_of_not_ge h)
  have hlt := Nat.pow_pred_clog_lt_self 2 (lt_of_not_ge h)
  have hs : Nat.clog 2 r = (Nat.clog 2 r).pred + 1 :=
    (Nat.succ_pred_eq_of_pos hpos).symm
  rw [hs,pow_succ]
  omega

theorem rect_bound (h : 2 < ω) (hn : 0 < n) {s r : ℕ} (hs : s ≤ m) (hr : r ≤ n) :
    rect (scale ω) s (depth r) ≤ 2 * ((m:ℝ)+n) * (scale ω * (n:ℝ)^(ω-1)) := by
  have hc : (2:ℝ)^depth r ≤ 2*n := by exact_mod_cast depth_le hn hr
  have hsm : (s:ℝ) ≤ m := by exact_mod_cast hs
  have hf : ((2:ℝ)^depth r) ^ (ω-1) ≤ (2*(n:ℝ))^(ω-1) := by
    exact Real.rpow_le_rpow (by positivity) hc (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at hf
  unfold rect scale
  rw [power_eq]
  exact mul_le_mul (by linarith [show (0:ℝ) ≤ m by positivity]) hf
    (by positivity) (by positivity)

/-- A constant independent of the matrix, field, and index orders. -/
def constant (ω : ℝ) := (factor (scale ω)+1)*2*scale ω

theorem constant_pos (h : 2 < ω) : 0 < constant ω := by
  have hq := scale_gt h
  have hf := factor_ge hq
  unfold constant
  exact mul_pos (by linarith) (by linarith)

variable {ι κ K : Type*} [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  [Field K] (A : Matrix ι κ K) (track : Bool)

/-- Algorithm 1 with rectangular dimension bounds. These include the case
of zero columns, in which the positive capacity may be chosen to be one. -/
theorem oneParam_tall (h : 2 < ω) (hn : 0 < n)
    (hi : Fintype.card ι ≤ m) (hk : Fintype.card κ ≤ n) :
    cost (scale ω) (oneParam A track).ops ≤
      constant ω * ((m:ℝ)+n) * (n:ℝ)^(ω-1) := by
  have hq := scale_gt h
  have hf := factor_ge hq
  apply (oneParam_cost hq A track).trans
  apply (mul_le_mul_of_nonneg_left (rect_bound h hn hi hk)
    (by linarith : 0 ≤ factor (scale ω) + 1)).trans
  unfold constant
  exact le_of_eq (by ring)

/-- The multiplication-time bound of §4.1. -/
theorem oneParam_bound (h : 2 < ω) (hn : 0 < n)
    (hi : Fintype.card ι ≤ m) (hk : Fintype.card κ ≤ n) :
    cost (scale ω) (oneParam A track).ops ≤ constant ω * ((m:ℝ)+n)^ω := by
  have he : ((m:ℝ)+n)^ω = ((m:ℝ)+n) * ((m:ℝ)+n)^(ω-1) := by
    rw [mul_comm,← Real.rpow_add_one (by positivity : (m:ℝ)+n ≠ 0),sub_add_cancel]
  rw [he,← mul_assoc]
  apply (oneParam_tall A track h hn hi hk).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by simp) (by linarith))
    (mul_nonneg (constant_pos h).le (by positivity))

end TopComb.PresentationReduction

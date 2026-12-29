module

public import TopComb.ShortIE.Block
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Size reduction in one stage

For Theorem 1.1 of arXiv:1207.2591, the rate `b/(2K)` bounds all
intersections by `b` and hits every region of size at least `K/e`.
The integer `K` denotes the current maximum region size.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset Real

/-- The block size parameter in Theorem 1.1. -/
noncomputable def width (m : ℕ) : ℕ := ⌈2 * exp 1 * log m⌉₊

/-- The number of stages allowed in Theorem 1.1. -/
noncomputable def stages (n m : ℕ) : ℕ := ⌈2 + log (n / log m)⌉₊

/-- The printed dimension parameter `D`. -/
noncomputable def bound (n m : ℕ) := width m * stages n m

/-- The rational inclusion rate in the potential. -/
def rate (b K : ℕ) : ℚ := b / (2*K : ℚ)

variable {m K b n : ℕ}

theorem log_pos_of_two (hm : 2 ≤ m) : 0 < log (m : ℝ) :=
  log_pos (by exact_mod_cast (show 1 < m from hm))

theorem width_pos (hm : 2 ≤ m) : 0 < width m :=
  Nat.ceil_pos.mpr (by have := log_pos_of_two hm; positivity)

theorem width_le (m : ℕ) : 2 * exp 1 * log m ≤ width m := Nat.le_ceil _

private theorem exponent_bound (hm : 2 ≤ m) :
    log (m : ℝ) + (width m : ℝ)/2 < (width m : ℝ) * log 2 := by
  have h := log_pos_of_two hm
  have hp : 0 < (width m : ℝ) := by exact_mod_cast width_pos hm
  nlinarith [width_le m,mul_lt_mul_of_pos_right exp_one_gt_d9 h,
    mul_lt_mul_of_pos_left log_two_gt_d9 hp]

theorem rate_bounds (h : b < K) : 0 ≤ rate b K ∧ rate b K ≤ 1 := by
  have hp : 0 < (K : ℚ) := by exact_mod_cast (show 0 < K by omega)
  have : (b : ℚ) < K := by exact_mod_cast h
  unfold rate
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem start_bound (hm : 2 ≤ m) (hk : width m < K) :
    (m : ℚ) * (1+rate (width m) K)^K < 2^width m := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let x := (width m : ℝ) / (2*K)
  have he : K*x = (width m : ℝ)/2 := by unfold x; field_simp
  have h : (m : ℝ)*(1+x)^K < 2^width m := by
    calc
      _ ≤ m * (exp x)^K := by
        gcongr
        linarith [add_one_le_exp x]
      _ = exp (log m + K*x) := by rw [exp_add,exp_log hm',exp_nat_mul]
      _ < exp (width m * log 2) := by rw [exp_lt_exp,he]; exact exponent_bound hm
      _ = _ := by rw [exp_nat_mul,exp_log (by norm_num)]
  unfold x at h
  unfold rate
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact h

theorem hit_bound (hm : 2 ≤ m) (hk : width m < K) (A : Finset (Fin n))
    (ha : K ≤ exp 1 * #A) : required m (rate (width m) K) A := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let x := (width m : ℝ) / (2*K)
  have he : log m ≤ #A * x := by
    rw [show #A * x = (#A * (width m : ℝ))/(2*K) by unfold x; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ha (log_pos_of_two hm).le,
      mul_le_mul_of_nonneg_left (width_le m) (Nat.cast_nonneg (α := ℝ) #A)]
  have hx : x ≤ 1 := by
    unfold x
    exact (div_le_one (by positivity)).mpr
      (by linarith [show (width m : ℝ) < K by exact_mod_cast hk])
  have h : (m : ℝ)*(1-x)^#A ≤ 1 := by
    calc
      _ ≤ m * (exp (-x))^#A := by
        gcongr
        linarith [add_one_le_exp (-x)]
      _ = exp (log m + #A*(-x)) := by rw [exp_add,exp_log hm',exp_nat_mul]
      _ ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold x at h
  unfold required rate
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

end TopComb.ShortIE

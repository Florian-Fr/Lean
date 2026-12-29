module

public import TopComb.ShortIE.Support
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Quasi-polynomial estimates for arXiv:1207.2591

A common bound for the binomial sum and the sizes of the loops
in the deterministic algorithm of Theorem 1.1.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset Real

variable {n m : ℕ}

theorem terms_le (n k : ℕ) : terms n k ≤ (n+1)^k := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have h := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) k)
    unfold terms at ih ⊢
    rw [sum_range_succ,pow_succ]
    have h' := Nat.choose_le_pow n (k+1)
    rw [pow_succ] at h'
    nlinarith

theorem dimension_pos {V : Diagram n} (hm : 2 ≤ #V) (hn : ∀ A ∈ V, A.Nonempty) : 2 ≤ n := by
  have hp : #V < 2^n := by
    have hs : V ⊂ univ := by
      refine ⟨subset_univ _,fun h => ?_⟩
      exact not_nonempty_empty (hn _ (h (mem_univ _)))
    simpa using card_lt_card hs
  by_contra! h
  have : 2^n ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem log_succ (hn : 2 ≤ n) : log ((n : ℝ)+1) ≤ 2 * log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ)+1 ≤ (n : ℝ)^2 := by nlinarith
  simpa [log_pow] using log_le_log (by positivity) h

theorem width_upper (hm : 2 ≤ m) : (width m : ℝ) ≤ 8 * log m := by
  have h := log_pos_of_two hm
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have he : (width m : ℝ) < 2 * exp 1 * log m + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  nlinarith [exp_one_lt_three,log_le_log (by norm_num) h₂,log_two_gt_d9]

theorem stages_upper (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : m ≤ 2^n) :
    (stages n m : ℝ) ≤ 9 * log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := size_log hm hv
  have hp := log_pos_of_two hm
  have ht : 1 ≤ n / log m := (one_le_div hp).mpr h₂
  have h₃ : n / log m ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right h₁.le (sq_nonneg (n:ℝ))]
  have h₄ := log_le_log (by linarith : 0 < n / log m) h₃
  rw [log_pow] at h₄
  have h₅ : (stages n m : ℝ) < 2 + log (n / log m) + 1 :=
    Nat.ceil_lt_add_one (by linarith [log_nonneg ht])
  push_cast at h₄
  linarith [log_le_log (by norm_num) hn',log_two_gt_d9]

/-- A common bound for the index count, the region count and the number of candidates. -/
noncomputable def scale (n m : ℕ) := (m+1)*(n+1)*(n+1)^bound n m

theorem scale_pos (n m : ℕ) : 0 < scale n m := by unfold scale; positivity

theorem scale_growth (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : m ≤ 2^n) :
    (scale n m : ℝ) ≤ (m : ℝ) ^ (160 * (log n)^2 : ℝ) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := (size_log hm hv).1
  have h₂ : 1/2 < log n := by linarith [log_le_log (by norm_num) hn',log_two_gt_d9]
  have hb : (bound n m : ℝ) ≤ 8 * log m * (9 * log n) := by
    rw [bound,Nat.cast_mul]
    exact mul_le_mul (width_upper hm) (stages_upper hm hn hv) (by positivity)
      (by linarith)
  have h₃ := mul_le_mul hb (log_succ hn) (log_nonneg (by simp)) (by positivity)
  have h₄ : 2 * log m ≤ 8 * log m * (log n)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 / 4 ≤ (log n)^2 by nlinarith)
      (log_pos_of_two hm).le]
  have h₅ : 2 * log n ≤ 8 * log m * (log n)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 / 4 ≤ log m * log n by nlinarith)
      (log_pos_of_two hn).le]
  rw [rpow_def_of_pos (by linarith),← log_le_iff_le_exp (by exact_mod_cast scale_pos n m)]
  unfold scale
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  linarith [log_succ hm,log_succ hn]

end TopComb.ShortIE

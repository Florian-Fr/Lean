module

public import TopComb.TopologicalPach.Box
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # The logarithmic side length for the lower bound of arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

private theorem exponential_bound {d s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    (d:ℝ) * s^2 + s ≤ (4 * ((d:ℝ)+1)) ^ (s^d) := by
  have h : s ≤ s^d := Nat.le_self_pow hd.ne' s
  have h₁ : (s:ℝ) ≤ 2 ^ (s^d) := by
    exact_mod_cast h.trans (Nat.lt_two_pow_self (n := s^d)).le
  have h₂ : (s:ℝ) ≤ s^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) s
  rw [mul_pow]
  calc
    _ ≤ (s:ℝ)^2 * (d+1) := by linarith
    _ ≤ _ := mul_le_mul (by
        convert pow_le_pow_left₀ (by positivity : 0 ≤ (s:ℝ)) h₁ 2 using 1
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num) (le_self_pow₀ (by simp) (by positivity)) (by positivity) (by positivity)

/-- The box estimate in the partite case of Theorem 4.2 of arXiv:1610.05053.
If a box of side `m+1` is absent, the largest side is at least a constant times
the `d`th root of the logarithm, provided `m` is that largest side. -/
theorem logarithmic_bound {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) [NeZero n] (A : Finset (Fin (d+1) → Fin n)),
      1 ≤ m → δ * (n:ℝ)^(d+1) ≤ #A → ¬ HasBox A (m+1) →
      c * (log n) ^ (d:ℝ)⁻¹ ≤ m := by
  let b := min δ 1
  have hb : 0 < b := lt_min hδ one_pos
  let B := 4 * ((d:ℝ)+1) / b
  have hB : 1 < B := by
    rw [show B = _ from rfl, lt_div_iff₀ hb]
    linarith [show b ≤ 1 from min_le_right _ _, Nat.cast_nonneg (α := ℝ) d]
  let L := (log B) ^ (d:ℝ)⁻¹
  have hL : 0 < L := rpow_pos_of_pos (log_pos hB) _
  refine ⟨(2*L)⁻¹, by positivity, ?_⟩
  intro n m _ A hm ha he
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh : (n:ℝ) ≤ B ^ ((m+1)^d) := by
    unfold B
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (le_of_not_gt fun h => he (hasBox_of_dense hb ?_ h))
      (exponential_bound hd (Nat.succ_pos m))
    exact (mul_le_mul_of_nonneg_right (min_le_left δ 1) (by positivity)).trans ha
  have h := log_le_log hn hh
  rw [log_pow, Nat.cast_pow] at h
  have he' : 0 ≤ log n := log_nonneg (by exact_mod_cast NeZero.pos n)
  have hx := rpow_le_rpow he' h (by positivity : 0 ≤ (d:ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity) (log_pos hB).le, ← rpow_natCast_mul (by positivity),
    mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0), rpow_one, Nat.cast_add, Nat.cast_one] at hx
  rw [inv_mul_le_iff₀ (by positivity)]
  refine hx.trans ?_
  change ((m:ℝ)+1) * L ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]) hL.le

end TopComb.TopologicalPach

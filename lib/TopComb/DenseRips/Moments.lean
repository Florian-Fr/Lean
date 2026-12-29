module

public import TopComb.DenseRips.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Weighted power bounds for a finite configuration

Centering eliminates the linear terms of the scalar estimates. The
diagonal terms of the pair-distance matrix vanish, giving the dimension
factor n/(n+1) for n+1 sites.
-/

@[expose] public section

open Finset

namespace TopComb.DenseRips

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {p : ℝ}

theorem sum_product (f g : ι → ℝ) :
    ∑ i, ∑ j, f i * g j = (∑ i, f i) * (∑ j, g j) := by
  simp_rw [sum_mul, mul_sum]

/-- A centered real observation has controlled p-th moment. -/
theorem moment_bound (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : ι → ℝ) (hx : ∑ i, w i * x i = 0) :
    momentFactor p * ∑ i, w i * |x i| ^ p ≤
      ∑ i, ∑ j, w i * w j * |x i - x j| ^ p := by
  let b (i : ι) := w i * x i
  let R (i : ι) := w i * |x i| ^ p
  let F (i : ι) := w i * linearTerm p (x i)
  let H (i : ι) := kernelScale p (x i)
  have ht (i j : ι) :
      momentFactor p / 2 * (R i * w j + w i * R j) - F i * b j - b i * F j +
        b i * b j * min (H i) (H j) ≤ w i * w j * |x i - x j| ^ p := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (scalar_bound hp (x i) (x j))
      (mul_nonneg (hw i) (hw j)))
    unfold b R F H
    ring
  have he := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => ht i j
  have hb : ∑ i, b i = 0 := hx
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hb, hs, mul_zero,
    zero_mul, sub_zero, mul_one, one_mul] at he
  have hpos := min_positive univ H b (fun i _ => kernelScale_nonneg hp (x i))
  change momentFactor p * ∑ i, R i ≤ _
  linarith

theorem centered_moment_bound (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : ι → ℝ) :
    momentFactor p * ∑ i, w i * |x i - ∑ j, w j * x j| ^ p ≤
      ∑ i, ∑ j, w i * w j * |x i - x j| ^ p := by
  let c := ∑ j, w j * x j
  have hz : ∑ i, w i * (x i - c) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, c, sub_self]
  simpa only [sub_sub_sub_cancel_right] using moment_bound hp hw hs (fun i => x i - c) hz

variable {n : ℕ}

/-- The sum of squares is minimized by constant weights. -/
theorem diagonal_bound {w : Fin (n+1) → ℝ} (hs : ∑ i, w i = 1) :
    1 - ∑ i, w i * w i ≤ (n : ℝ) / (n + 1) := by
  let N := (n : ℝ) + 1
  have hN : 0 < N := by unfold N; positivity
  have h : 0 ≤ ∑ i, (N^2 * (w i * w i) - 2*N*w i + 1) := by
    apply sum_nonneg
    intro i _
    linarith [sq_nonneg (N*w i - 1)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs, mul_one,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at h
  rw [le_div_iff₀ hN]
  apply le_of_mul_le_mul_left _ hN
  unfold N at *
  nlinarith

theorem pair_bound {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (d : Fin (n+1) → Fin (n+1) → ℝ) (hzero : ∀ i, d i i = 0)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i j, d i j ≤ D) :
    ∑ i, ∑ j, w i * w j * d i j ≤ (n / ((n : ℝ) + 1)) * D := by
  have h (i j) : w i * w j * d i j ≤
      (w i * w j - if i = j then w i * w i else 0) * D := by
    by_cases he : i = j
    · subst j; simp [hzero]
    · simp only [he, ite_false, sub_zero]
      exact mul_le_mul_of_nonneg_left (hd i j) (mul_nonneg (hw i) (hw j))
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans ?_
  simp only [← sum_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [sum_product, hs, one_mul]
  exact mul_le_mul_of_nonneg_right (diagonal_bound hs) hD

end TopComb.DenseRips

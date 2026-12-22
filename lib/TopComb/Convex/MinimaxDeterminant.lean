module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring

/-!
# Best approximation on n + 1 nodes

The determinant formula for the least error on n + 1 nodes, as used for Theorem 4 of
Rademacher and Schoenberg, *Helly's theorems on convex domains and Tchebycheff's
approximation problem* (1950). The minors in the expansion along the first column are positive
Vandermonde determinants. Correcting the data by an alternating vector makes
the determinant vanish and allows interpolation by a polynomial of degree < n.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix

namespace TopComb.Minimax

variable {n : ℕ}

/-- Matrix with first column y followed by the columns of powers 0 through n−1. -/
def augmented (x y : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i => Fin.cons (y i) (fun j : Fin n => x i ^ (j : ℕ))

/-- The alternating signs of the cofactors of the first column. -/
def alt (i : Fin (n + 1)) : ℝ := (-1 : ℝ) ^ (i : ℕ)

/-- The local minimax error in determinant form. -/
def localError (x y : Fin (n + 1) → ℝ) : ℝ :=
  |(augmented x y).det / (augmented x alt).det|

private def minorDet (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (vandermonde (x ∘ i.succAbove)).det

private theorem minor_pos {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (i : Fin (n + 1)) :
    0 < minorDet x i := by
  rw [minorDet, det_vandermonde]
  exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ h =>
    sub_pos.mpr (hx (i.strictMono_succAbove (Finset.mem_Ioi.mp h)))

private theorem expansion (x y : Fin (n + 1) → ℝ) :
    (augmented x y).det = ∑ i, alt i * y i * minorDet x i := by
  rw [det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h : (augmented x y).submatrix i.succAbove Fin.succ = vandermonde (x ∘ i.succAbove) := by
    ext j k
    simp [augmented, vandermonde_apply]
  rw [h]
  simp [augmented, alt, minorDet]

private theorem abs_alt (i : Fin (n + 1)) : |alt i| = 1 := by simp [alt, abs_pow]

private theorem denominator (x : Fin (n + 1) → ℝ) :
    (augmented x alt).det = ∑ i, minorDet x i := by
  rw [expansion]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sq, ← sq_abs, abs_alt, one_pow, one_mul]

/-- The determinant in the denominator of the local formula is positive. -/
theorem denominator_pos {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    0 < (augmented x alt).det := by
  rw [denominator]
  exact Finset.sum_pos (fun i _ => minor_pos hx i) univ_nonempty

theorem augmented_eval_eq_zero (x : Fin (n + 1) → ℝ) {P : ℝ[X]} (hp : P.degree < n) :
    (augmented x (fun i => P.eval (x i))).det = 0 := by
  let a := degreeLTEquiv ℝ n ⟨P, mem_degreeLT.mpr hp⟩
  let v : Fin (n + 1) → ℝ := Fin.cons (-1) a
  refine det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := 0) ?_
    (mem_nonZeroDivisors_of_ne_zero (by simp [v]))
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [augmented, of_apply, Fin.cons_zero, Fin.cons_succ, v, Pi.zero_apply, mul_neg,
    mul_one, neg_add_eq_zero]
  rw [eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr hp)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem sub_smul (x y z : Fin (n + 1) → ℝ) (c : ℝ) :
    (augmented x (fun i => y i - c * z i)).det =
      (augmented x y).det - c * (augmented x z).det := by
  rw [expansion, expansion, expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem interpolate_of_det_zero {x y : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (hz : (augmented x y).det = 0) :
    ∃ P : ℝ[X], P.degree < n ∧ ∀ i, P.eval (x i) = y i := by
  let u : Fin n → ℝ := x ∘ Fin.succ
  have hu : Set.InjOn u ↑(univ : Finset (Fin n)) :=
    (hx.injective.comp (Fin.succ_injective n)).injOn
  let P := Lagrange.interpolate univ u (y ∘ Fin.succ)
  have hp : P.degree < n := by
    simpa only [card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (y ∘ Fin.succ) hu
  have hps : ∀ i : Fin n, P.eval (x i.succ) = y i.succ := fun i =>
    Lagrange.eval_interpolate_at_node (y ∘ Fin.succ) hu (mem_univ i)
  have he := (augmented_eval_eq_zero x hp).trans hz.symm
  rw [expansion, expansion, Fin.sum_univ_succ, Fin.sum_univ_succ] at he
  simp only [hps, add_left_inj] at he
  refine ⟨P, hp, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    apply mul_left_cancel₀ (show alt (0 : Fin (n + 1)) ≠ 0 by simp [alt])
    exact mul_right_cancel₀ (minor_pos hx 0).ne' he
  | succ j => exact hps j

/-- The error of any polynomial of degree < n on the given nodes is at least
the absolute determinant quotient. -/
theorem localError_le {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    {P : ℝ[X]} (hp : P.degree < n) {r : ℝ}
    (h : ∀ i, |y i - P.eval (x i)| ≤ r) : localError x y ≤ r := by
  rw [localError, abs_div, abs_of_pos (denominator_pos hx), div_le_iff₀ (denominator_pos hx)]
  have hd := sub_smul x y (fun i => P.eval (x i)) 1
  simp only [one_mul, augmented_eval_eq_zero x hp, sub_zero] at hd
  rw [← hd, expansion, denominator, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_alt, one_mul, abs_of_pos (minor_pos hx i)]
  exact mul_le_mul_of_nonneg_right (h i) (minor_pos hx i).le

/-- There is a polynomial attaining the determinant bound at every node,
with alternating residuals. -/
theorem exists_local_minimizer {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (n + 1) → ℝ) :
    ∃ P : ℝ[X], P.degree < n ∧ ∀ i, y i - P.eval (x i) =
      (augmented x y).det / (augmented x alt).det * alt i := by
  let c := (augmented x y).det / (augmented x alt).det
  have hz : (augmented x (fun i => y i - c * alt i)).det = 0 := by
    unfold c
    rw [sub_smul, div_mul_cancel₀ _ (denominator_pos hx).ne', sub_self]
  obtain ⟨P, hp, he⟩ := interpolate_of_det_zero hx hz
  exact ⟨P, hp, fun i => by rw [he, sub_sub_cancel]⟩

/-- The least simultaneous error on n + 1 nodes is the determinant quotient `localError`. -/
theorem localError_isLeast {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (n + 1) → ℝ) :
    IsLeast {r : ℝ | ∃ P : ℝ[X], P.degree < n ∧ ∀ i, |y i - P.eval (x i)| ≤ r}
      (localError x y) := by
  obtain ⟨P, hp, he⟩ := exists_local_minimizer hx y
  refine ⟨⟨P, hp, fun i => ?_⟩, ?_⟩
  · rw [he, abs_mul, abs_alt, mul_one]; exact le_rfl
  · rintro r ⟨Q, hQ, hr⟩
    exact localError_le hx y hQ hr

end TopComb.Minimax

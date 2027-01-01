module

public import TopComb.PuzzleStability.Board
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Continuous ranking of one coordinate

Count each strictly smaller coordinate with weight one above the
chosen separation scale. Between zero and this scale the weight
increases linearly.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- A continuous approximation to the indicator of a positive difference. -/
def weight (r x : ℝ) := min 1 (max 0 (x/r))

theorem weight_nonneg (r x : ℝ) : 0 ≤ weight r x := le_min zero_le_one (le_max_left _ _)

theorem weight_mono {r x y : ℝ} (hr : 0 < r) (h : x ≤ y) :
    weight r x ≤ weight r y :=
  min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right h hr.le))

theorem weight_one {r x : ℝ} (hr : 0 < r) (h : r ≤ x) : weight r x = 1 :=
  min_eq_left ((one_le_div hr).mpr h |>.trans (le_max_right _ _))

@[simp] theorem weight_zero (r : ℝ) : weight r 0 = 0 := by simp [weight]

/-- The reparametrized coordinate on one axis. -/
def axis (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  -(1/2 : ℝ) - (∑ l, weight r (x l - x i))

theorem axis_inside (hw : n ≤ w) (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    Inside w (axis r x i) := by
  have he : ∑ l, (weight r (x l - x i) + if l = i then 1 else 0) ≤
      ∑ _l : Fin n, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · simp [hj]
    simp [hj,weight]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  have hp := Finset.sum_nonneg (s := Finset.univ) fun l _ => weight_nonneg r (x l - x i)
  have hb : (n:ℝ) ≤ w := by exact_mod_cast hw
  unfold Inside axis
  constructor <;> linarith

theorem axis_step {r : ℝ} (x : Fin n → ℝ) (i j : Fin n) (hr : 0 < r)
    (h : r ≤ x i - x j) : 1 ≤ axis r x i - axis r x j := by
  have he : ∑ l, (weight r (x l - x i) + if l = i then 1 else 0) ≤
      ∑ l, weight r (x l - x j) := by
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : l = i
    · simp [hl,weight_one hr h]
    simpa [hl] using weight_mono hr (show x l - x i ≤ x l - x j by linarith)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  unfold axis
  linarith

end TopComb.PuzzleStability

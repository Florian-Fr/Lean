module

public import TopComb.FastReduction.Correctness

/-!
# Accounting for the two tiled products

The cost records each square multiplication separately. At a node
whose child width is b and whose parent uses q row blocks, the
children use 2q blocks and the two batches together call 4q products
of side b. See §4.3 of arXiv:2505.08755.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

namespace Bill

/-- Evaluation in the model charging side to the power ω per square product. -/
def weight (x : Bill) (ω : ℝ) : ℝ := (x.scalar : ℝ) + (x.calls.map fun b : ℕ => (b : ℝ)^ω).sum

theorem weight_plus (x y : Bill) (ω : ℝ) :
    (x.plus y).weight ω = x.weight ω + y.weight ω := by
  simp only [plus,weight,Nat.cast_add,List.map_append,List.sum_append]
  ring

theorem weight_tile (b q : ℕ) (ω : ℝ) :
    (tile b q).weight ω = (q : ℝ) * (4*(b : ℝ)^2 + (b : ℝ)^ω) := by
  simp only [weight,tile,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  push_cast
  ring

theorem square_le {ω : ℝ} (hω : 2 ≤ ω) {b : ℕ} (hb : 1 ≤ b) :
    (b : ℝ)^2 ≤ (b : ℝ)^ω := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb) hω

theorem weight_node (x y : Bill) {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    {ω : ℝ} (hω : 2 ≤ ω) :
    (node x y b q).weight ω ≤ x.weight ω + y.weight ω + 25 * q * (b : ℝ)^ω := by
  rw [node, weight_plus,weight_plus,weight_plus,weight_plus,weight_tile]
  have h : (⟨4*b+1,[]⟩ : Bill).weight ω = 4 * (b : ℝ) + 1 := by simp [weight]
  rw [h]
  push_cast
  have h₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have h₂ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have h₃ : 4 * (b : ℝ) + 1 ≤ 5 * q * (b : ℝ)^2 := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (b : ℝ)),sq_nonneg ((b : ℝ)-1)]
  linarith only [h₃,mul_le_mul_of_nonneg_left (square_le hω hb) (by positivity : (0:ℝ) ≤ q)]

end Bill

/-- A constant uniform in the matrix size once ω is fixed. -/
def factor (ω : ℝ) : ℝ := 4 + 25 / (2^ω - 4)

theorem gap {ω : ℝ} (hω : 2 < ω) : 0 < (2 : ℝ)^ω - 4 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) hω
  rw [Real.rpow_two] at h
  linarith

theorem factor_ge {ω : ℝ} (hω : 2 < ω) : 4 ≤ factor ω :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (gap hω).le)

theorem factor_step {ω : ℝ} (hω : 2 < ω) :
    4 * factor ω + 25 ≤ factor ω * 2^ω := by
  have h := div_mul_cancel₀ 25 (gap hω).ne'
  unfold factor
  linarith only [h,gap hω]

end TopComb.FastReduction

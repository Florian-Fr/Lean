module

public import TopComb.StrassenProduct.Exponent

/-!
# Expanding all square multiplication calls

The arithmetic count for each dyadic tile replaces its entry in
the reduction's list of calls. A factor of seven suffices to pass
from the power-charge estimate to the explicit count.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

open TopComb.FastReduction

/-- Total count with charged square products. -/
def expense (x : Bill) := x.scalar + (x.calls.map price).sum

theorem expense_plus (x y : Bill) : expense (x.plus y) = expense x + expense y := by
  simp only [expense,Bill.plus,List.map_append,List.sum_append]
  omega

theorem expense_tile (d q : ℕ) :
    expense (Bill.tile (2^d) q) = 4*q*(2^d)^2 + q*arithmetic d := by
  rw [expense,Bill.tile,List.map_replicate,price_pow,List.sum_replicate,smul_eq_mul]

theorem expense_node (x y : Bill) (d q : ℕ) :
    expense (Bill.node x y (2^d) q) =
      expense x + expense y + (expense (Bill.tile (2^d) (2*q)) +
        expense (Bill.tile (2^d) (2*q))) + (4*2^d+1) := by
  rw [Bill.node,expense_plus,expense_plus,expense_plus,expense_plus]
  rfl

theorem calls_le (l : List ℕ) :
    ((l.map price).sum : ℝ) ≤ 7 * (l.map fun b : ℕ => (b : ℝ)^exponent).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    linarith only [ih,price_le b]

theorem expense_le (x : Bill) : (expense x : ℝ) ≤ 7 * x.weight exponent := by
  rw [expense,Bill.weight,Nat.cast_add]
  linarith only [calls_le x.calls,Nat.cast_nonneg (α := ℝ) x.scalar]

end TopComb.StrassenProduct

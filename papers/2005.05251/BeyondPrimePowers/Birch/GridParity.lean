module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Grid parity

The parity on the outside row of a cylindrical grid equals that on the inside row whenever
the sum around each cell is zero. A constant inside row gives zero outside parity.
-/

namespace BeyondPrimePowers.Birch

open Finset
open scoped BigOperators

/-- Summing the cell identity across a strip leaves only the two end edges. -/
private theorem strip_sum {h v : ℕ → ℕ → ZMod 2} (i n : ℕ)
    (hcell : ∀ j < n, h i j + v i (j + 1) = v i j + h (i + 1) j) :
    (∑ j ∈ range n, h i j) + v i n = v i 0 + ∑ j ∈ range n, h (i + 1) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstrip := ih fun j hj => hcell j (Nat.lt_succ_of_lt hj)
    have hc := hcell n (Nat.lt_succ_self n)
    simp only [sum_range_succ]
    linear_combination hstrip + hc

/-- If paired seam edges have equal labels, grid-cell parity identifies the first and last
row sums. The rows and columns are indexed from zero. -/
theorem grid_row_sum_eq (h v : ℕ → ℕ → ZMod 2) (m n : ℕ)
    (hcell : ∀ i < m, ∀ j < n, h i j + v i (j + 1) = v i j + h (i + 1) j)
    (hseam : ∀ i < m, v i n = v i 0) :
    (∑ j ∈ range n, h m j) = ∑ j ∈ range n, h 0 j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := strip_sum m n (hcell m (Nat.lt_succ_self m))
    rw [hseam m (Nat.lt_succ_self m), add_comm (∑ j ∈ range n, h m j)] at he
    exact (add_left_cancel he).symm.trans (ih
      (fun i hi => hcell i (Nat.lt_succ_of_lt hi)) (fun i hi => hseam i (Nat.lt_succ_of_lt hi)))

/-- Cell parities vanish on a cylindrical grid after summation along its outside row if the
inside row is constant. -/
theorem grid_boundary_sum_eq_zero {X : Type*} (a : ℕ → ℕ → X)
    (d : X → X → ZMod 2) (m n : ℕ) (hd : ∀ x, d x x = 0)
    (hcell : ∀ i < m, ∀ j < n,
      d (a i j) (a i (j + 1)) + d (a i (j + 1)) (a (i + 1) (j + 1)) =
      d (a i j) (a (i + 1) j) + d (a (i + 1) j) (a (i + 1) (j + 1)))
    (hseam : ∀ i ≤ m, a i n = a i 0) (hcenter : ∀ j ≤ n, a 0 j = a 0 0) :
    ∑ j ∈ range n, d (a m j) (a m (j + 1)) = 0 := by
  have he := grid_row_sum_eq (fun i j => d (a i j) (a i (j + 1)))
    (fun i j => d (a i j) (a (i + 1) j)) m n hcell
    (fun i hi => by rw [hseam i (Nat.le_of_lt hi), hseam (i + 1) (Nat.succ_le_of_lt hi)])
  rw [he]
  refine sum_eq_zero fun j hj => ?_
  have h := mem_range.mp hj
  rw [hcenter j (Nat.le_of_lt h), hcenter (j + 1) (Nat.succ_le_of_lt h), hd]

end BeyondPrimePowers.Birch

module

public import TopComb.ChainOpt.Total

/-!
# A test for equality with the Euler bound

The greedy recurrence maximizes the total rank of a feasible
sequence using one step per arrow. It computes the total homology
of every maximum-dimensional stratum without choosing such a stratum.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- At each differential take the greatest rank allowed by the
preceding rank and the current dimension. -/
def fill (n : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i < n then min (a i - fill n a i) (a (i+1)) else 0

theorem fill_step (a : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    fill n a (i+1) = min (a i - fill n a i) (a (i+1)) := by
  rw [fill,ite_eq_left hi]

theorem fill_le (n : ℕ) (a : ℕ → ℕ) (i : ℕ) : fill n a i ≤ a i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [fill]
    split
    · exact min_le_right _ _
    exact Nat.zero_le _

theorem fill_feasible (n : ℕ) (a : ℕ → ℕ) : Feasible n a (fill n a) := by
  refine ⟨rfl,by rw [fill,ite_eq_right (by omega)],fun i _ => ?_⟩
  have hu := fill_le n a i
  conv_lhs => rhs; rw [fill]
  split
  · exact (Nat.add_le_add_left (min_le_left _ _) _).trans_eq (Nat.add_sub_of_le hu)
  omega

/-- Greedy ranks maximize each prefix sum. -/
theorem fill_prefix (h : Feasible n a r) (i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ range (i+1), r j) ≤ ∑ j ∈ range (i+1), fill n a j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [h.1]
    | succ i =>
      have h₁ := h.2.2 i (Nat.le_of_succ_le hi)
      have h₂ := h.2.2 (i+1) hi
      have h₃ := ih i (Nat.lt_succ_self i) (Nat.le_of_succ_le hi)
      have h₄ : (∑ j ∈ range i, r j) ≤ ∑ j ∈ range i, fill n a j := by
        cases i with
        | zero => simp
        | succ i => exact ih i (by omega) (by omega)
      rw [sum_range_succ,sum_range_succ (fill n a),fill_step a hi,Nat.min_def]
      split
      · rw [sum_range_succ,sum_range_succ (fill n a)]
        omega
      omega

/-- The total homology dimension common to all largest strata. -/
theorem Maximum.total_eq_fill (h : Maximum n a r) :
    total n a r = total n a (fill n a) := by
  have hf := fill_feasible n a
  refine le_antisymm (h.le_total hf) ?_
  have he := (total_formula h.1).symm.trans (total_formula hf)
  have hr := fill_prefix h.1 n le_rfl
  omega

theorem Maximum.fill_test (h : Maximum n a r) :
    total n a r = (euler n a).natAbs ↔ total n a (fill n a) = (euler n a).natAbs := by
  rw [h.total_eq_fill]

end TopComb.ChainOpt

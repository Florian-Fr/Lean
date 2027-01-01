module

public import TopComb.ChainOpt.Greedy
public import TopComb.ChainOpt.Seven

/-!
# Sharp length threshold for the local dimension test

Conjecture 5.1 holds through length six. In length seven the
dimension vector from the obstruction has minimum total homology two.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- No largest stratum reaches the Euler bound in the example. -/
theorem seven_minimum (h : Maximum 7 seven r) : total 7 seven r = 2 := by
  rw [h.total_eq_fill]
  simp [total,sum_range_succ,betti,fill,seven]

private theorem test_zero (a : ℕ → ℕ) : total 0 a (fill 0 a) = (euler 0 a).natAbs := by
  simp [total,euler,betti,fill]


private theorem full (a : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    betti a (fill n a) i = 0 ∨ fill n a (i+1) = a (i+1) := by
  rw [betti,fill_step a hi,Nat.min_def]
  split <;> omega

private theorem test_four (h : LocalTest 4 a) :
    total 4 a (fill 4 a) = (euler 4 a).natAbs := by
  have hf := fill_feasible 4 a
  have hu := hf.1
  have hv := hf.2.1
  have b₀ := hf.split (i := 0) (by decide)
  have f₀ := full (n := 4) a (i := 0) (by decide)
  have h₀ := h 0 (by decide)
  have b₁ := hf.split (i := 1) (by decide)
  have f₁ := full (n := 4) a (i := 1) (by decide)
  have h₁ := h 1 (by decide)
  have b₂ := hf.split (i := 2) (by decide)
  have f₂ := full (n := 4) a (i := 2) (by decide)
  have b₃ := hf.split (i := 3) (by decide)
  have f₃ := full (n := 4) a (i := 3) (by decide)
  have h₃ := h 3 (by decide)
  have b₄ := hf.split (i := 4) (by decide)
  have h₄ := h 4 (by decide)
  rw [eq_comm,Int.natAbs_eq_iff,euler_formula hf]
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceEqDiff,ite_false,ite_true,
    zero_add,add_zero] at *
  simp [total,euler,sum_range_succ]
  omega

private theorem test_five (h : LocalTest 5 a) :
    total 5 a (fill 5 a) = (euler 5 a).natAbs := by
  have hf := fill_feasible 5 a
  have hu := hf.1
  have hv := hf.2.1
  have b₀ := hf.split (i := 0) (by decide)
  have f₀ := full (n := 5) a (i := 0) (by decide)
  have h₀ := h 0 (by decide)
  have b₁ := hf.split (i := 1) (by decide)
  have f₁ := full (n := 5) a (i := 1) (by decide)
  have h₁ := h 1 (by decide)
  have b₂ := hf.split (i := 2) (by decide)
  have f₂ := full (n := 5) a (i := 2) (by decide)
  have b₃ := hf.split (i := 3) (by decide)
  have f₃ := full (n := 5) a (i := 3) (by decide)
  have h₃ := h 3 (by decide)
  have b₄ := hf.split (i := 4) (by decide)
  have f₄ := full (n := 5) a (i := 4) (by decide)
  have h₄ := h 4 (by decide)
  have b₅ := hf.split (i := 5) (by decide)
  have h₅ := h 5 (by decide)
  rw [eq_comm,Int.natAbs_eq_iff,euler_formula hf]
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceEqDiff,ite_false,ite_true,
    zero_add,add_zero] at *
  simp [total,euler,sum_range_succ]
  omega

private theorem test_six (h : LocalTest 6 a) :
    total 6 a (fill 6 a) = (euler 6 a).natAbs := by
  have hf := fill_feasible 6 a
  have hu := hf.1
  have hv := hf.2.1
  have b₀ := hf.split (i := 0) (by decide)
  have f₀ := full (n := 6) a (i := 0) (by decide)
  have h₀ := h 0 (by decide)
  have b₁ := hf.split (i := 1) (by decide)
  have f₁ := full (n := 6) a (i := 1) (by decide)
  have h₁ := h 1 (by decide)
  have b₂ := hf.split (i := 2) (by decide)
  have f₂ := full (n := 6) a (i := 2) (by decide)
  have b₃ := hf.split (i := 3) (by decide)
  have f₃ := full (n := 6) a (i := 3) (by decide)
  have h₃ := h 3 (by decide)
  have b₄ := hf.split (i := 4) (by decide)
  have f₄ := full (n := 6) a (i := 4) (by decide)
  have h₄ := h 4 (by decide)
  have b₅ := hf.split (i := 5) (by decide)
  have f₅ := full (n := 6) a (i := 5) (by decide)
  have h₅ := h 5 (by decide)
  have b₆ := hf.split (i := 6) (by decide)
  have h₆ := h 6 (by decide)
  rw [eq_comm,Int.natAbs_eq_iff,euler_formula hf]
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceEqDiff,ite_false,ite_true,
    zero_add,add_zero] at *
  simp [total,euler,sum_range_succ]
  omega

theorem small_test (h : Maximum n a r) (ht : LocalTest n a) (hn : n ≤ 6) :
    total n a r = (euler n a).natAbs := by
  have hb : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.fill_test.mpr (test_zero a)
  · exact one_total h
  · exact two_total h
  · exact length_three h (by simpa using ht 0 (by decide))
  · exact h.fill_test.mpr (test_four ht)
  · exact h.fill_test.mpr (test_five ht)
  exact h.fill_test.mpr (test_six ht)

end TopComb.ChainOpt

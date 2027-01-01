module

public import TopComb.ChainOpt.Euler

/-!
# Chains of length one and three

For length three, positive Betti numbers at both ends give an
improving change of the three ranks by (1,-1,1).
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- A simultaneous decrease in some Betti numbers and increase in none
is impossible on a stratum of maximum dimension. -/
theorem Maximum.no_drop (h : Maximum n a r) (hs : Feasible n a s)
    (hle : ∀ i ≤ n, betti a s i ≤ betti a r i) (hlt : ∃ i ≤ n, betti a s i < betti a r i) :
    False := by
  apply (h.le_squares hs).not_gt
  apply sum_lt_sum
  · intro i hi
    exact Nat.pow_le_pow_left (hle i (Nat.le_of_lt_succ (mem_range.mp hi))) 2
  obtain ⟨i,hi,hb⟩ := hlt
  exact ⟨i,mem_range.mpr (by omega),Nat.pow_lt_pow_left hb (by decide)⟩

/-- The rank and the two Betti numbers of Theorem 3.1.
Subtraction in the natural numbers takes the positive part. -/
theorem length_one (h : Maximum 1 a r) :
    r 1 = min (a 0) (a 1) ∧ betti a r 0 = a 0 - a 1 ∧ betti a r 1 = a 1 - a 0 := by
  have h₀ := h.1.1
  have h₂ := h.1.2.1
  have h₃ := h.1.split (i := 0) (by decide)
  have h₄ := h.1.split (i := 1) (by decide)
  have h₅ := h.adjacent 0 (by decide)
  simp only [Nat.reduceAdd] at *
  rw [Nat.min_def]
  split <;> omega

theorem one_total (h : Maximum 1 a r) :
    total 1 a r = (euler 1 a).natAbs := by
  rw [euler_formula h.1,eq_comm,Int.natAbs_eq_iff]
  have h₀ := h.adjacent 0 (by decide)
  simp [total,euler,sum_range_succ]
  simp only [Nat.reduceAdd] at h₀
  omega

private def triple (x y z : ℕ) : ℕ → ℕ
  | 1 => x
  | 2 => y
  | 3 => z
  | _ => 0

private theorem ends (h : Maximum 3 a r) (hl : a 0 ≤ a 1) :
    betti a r 0 = 0 ∨ betti a r 3 = 0 := by
  by_contra! hn
  have h₀ := h.1.split (i := 0) (by decide)
  have h₁ := h.1.split (i := 1) (by decide)
  have h₂ := h.1.split (i := 2) (by decide)
  have h₃ := h.1.split (i := 3) (by decide)
  have h₄ := h.adjacent 0 (by decide)
  have hx := h.1.1
  have hy := h.1.2.1
  simp only [Nat.reduceAdd] at *
  let s := triple (r 1+1) (r 2-1) (r 3+1)
  have hs : Feasible 3 a s := by
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    have hb : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hb with rfl|rfl|rfl|rfl <;> simp only [s,triple,Nat.reduceAdd] <;> omega
  apply h.no_drop hs
  · intro i hi
    have hb : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hb with rfl|rfl|rfl|rfl <;> simp only [betti,s,triple,Nat.reduceAdd] <;> omega
  exact ⟨0,by decide,by simp only [betti,s,triple,Nat.reduceAdd]; omega⟩

/-- Theorem 3.3. The inequality at the left endpoint suffices. -/
theorem length_three (h : Maximum 3 a r) (hl : a 0 ≤ a 1) :
    total 3 a r = (euler 3 a).natAbs := by
  rw [euler_formula h.1,eq_comm,Int.natAbs_eq_iff]
  have he := ends h hl
  have h₀ := h.adjacent 0 (by decide)
  have h₁ := h.adjacent 1 (by decide)
  have h₂ := h.adjacent 2 (by decide)
  simp only [Nat.reduceAdd] at h₁ h₂
  simp [total,euler,sum_range_succ]
  simp only [Nat.reduceAdd] at h₀
  omega

end TopComb.ChainOpt

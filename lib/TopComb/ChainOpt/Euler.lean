module

public import TopComb.ChainOpt.Squares

/-!
# Euler characteristic and monotonicity

Ranks enter with opposite signs in two consecutive degrees.
Increasing any ranks without decreasing others reduces the squared norm.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

theorem euler_formula (h : Feasible n a r) : euler n a = euler n (betti a r) := by
  let w (i : ℕ) := (-1 : ℤ)^i * (r i : ℤ)
  have he (i : ℕ) (hi : i ∈ range (n+1)) :
      (-1 : ℤ)^i * a i = (-1 : ℤ)^i * betti a r i + (w i - w (i+1)) := by
    have h₁ := congrArg (Nat.cast : ℕ → ℤ) (h.split (Nat.le_of_lt_succ (mem_range.mp hi)))
    push_cast at h₁
    rw [h₁]
    unfold w
    rw [pow_succ]
    ring
  have h₀ : w 0 = 0 := by simp [w,h.1]
  have hn : w (n+1) = 0 := by simp [w,h.2.1]
  have hz : (∑ i ∈ range (n+1), (w i - w (i+1))) = 0 := by
    rw [sum_sub_distrib, show (∑ i ∈ range (n+1), w (i+1)) =
        ∑ i ∈ range (n+1), w i by
      have hh := sum_range_succ' w (n+1)
      rw [sum_range_succ w (n+1),hn,h₀,add_zero,add_zero] at hh
      exact hh.symm,sub_self]
  unfold euler
  rw [sum_congr rfl he,sum_add_distrib,hz,add_zero]

/-- Lemma 2.3 with any positive number of simultaneous increases. -/
theorem monotonicity (hr : Feasible n a r) (hs : Feasible n a s)
    (hle : ∀ i ≤ n, r i ≤ s i) (hlt : ∃ i ≤ n, r i < s i) :
    dim n a r < dim n a s := by
  have hd : squares n a s < squares n a r := by
    apply sum_lt_sum
    · intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have h₁ := hle i hi'
      have h₂ : r (i+1) ≤ s (i+1) := by
        by_cases h : i = n
        · rw [h,hr.2.1]
          omega
        exact hle _ (by omega)
      unfold betti
      exact Nat.pow_le_pow_left (by omega) 2
    obtain ⟨i,hi,h⟩ := hlt
    have h₁ := hr.split hi
    have h₂ := hs.split hi
    have h₃ : r (i+1) ≤ s (i+1) := by
      by_cases e : i = n
      · rw [e,hr.2.1]
        omega
      exact hle _ (by omega)
    exact ⟨i,mem_range.mpr (by omega),Nat.pow_lt_pow_left (by omega) (by decide)⟩
  exact lt_of_not_ge fun h => hd.not_ge ((reverse_order hr hs).mp h)

/-- Consecutive Betti numbers cannot both be positive on a largest stratum. -/
theorem Maximum.adjacent (h : Maximum n a r) (i : ℕ) (hi : i < n) :
    betti a r i = 0 ∨ betti a r (i+1) = 0 := by
  by_contra! hn
  let s (j : ℕ) := if j = i+1 then r j + 1 else r j
  have hs : Feasible n a s := by
    refine ⟨by simp [s,h.1.1], by simp [s,h.1.2.1,show n ≠ i by omega],?_⟩
    intro j hj
    have h₁ := h.1.split hj
    have h₂ : j = i ∨ j = i+1 → betti a r j ≠ 0 := by
      rintro (rfl|rfl)
      · exact hn.1
      exact hn.2
    unfold s
    split_ifs <;> omega
  exact (h.2 s hs).not_gt (monotonicity h.1 hs
    (fun j _ => by unfold s; split <;> omega) ⟨i+1,hi,by simp [s]⟩)

end TopComb.ChainOpt

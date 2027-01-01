module

public import TopComb.ChainOpt.Reach

/-!
# Total homology in all lengths

Every largest-dimensional stratum minimizes the sum of Betti numbers
among all feasible ranks, whether or not the Euler bound is attained.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

theorem Maximum.excess_nonpos (h : Maximum n a r) (g : Feasible n a s) :
    excess r s n ≤ 0 := by
  by_contra! hp
  have he : 0 < excess r s (n+1) := by
    rw [excess_step,h.1.2.1,g.2.1]
    simpa
  have hr := h.excess_reach g n le_rfl he
  cases n with
  | zero => exact hp.ne' (excess_zero h.1 g)
  | succ i =>
    exact h.separated (Nat.lt_succ_self i) (h.excess_reach g i (by omega) hp) hr

theorem Maximum.rank_sum (h : Maximum n a r) (g : Feasible n a s) :
    (∑ i ∈ range (n+1), s i) ≤ ∑ i ∈ range (n+1), r i := by
  have he := h.excess_nonpos g
  rw [excess,sum_sub_distrib] at he
  exact_mod_cast sub_nonpos.mp he

theorem total_formula (h : Feasible n a r) :
    (∑ i ∈ range (n+1), a i) = 2 * (∑ i ∈ range (n+1), r i) + total n a r := by
  have he := sum_range_succ' r (n+1)
  rw [sum_range_succ r (n+1),h.1,h.2.1,add_zero,add_zero] at he
  rw [sum_congr (s₁ := range (n+1)) rfl
    (fun i hi => h.split (Nat.le_of_lt_succ (mem_range.mp hi))),
    sum_add_distrib,sum_add_distrib,← he,two_mul,total]

theorem Maximum.le_total (h : Maximum n a r) (g : Feasible n a s) :
    total n a r ≤ total n a s := by
  have he := (total_formula h.1).symm.trans (total_formula g)
  have hr := h.rank_sum g
  omega

theorem absolute_sum (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, (-1 : ℤ)^i * a i).natAbs ≤ ∑ i ∈ range n, a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ a]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih ?_)
    simp [Int.natAbs_mul,Int.natAbs_pow]

theorem euler_bound (h : Feasible n a r) : (euler n a).natAbs ≤ total n a r := by
  rw [euler_formula h]
  exact absolute_sum _ _

/-- The numerical test replacing the triple inequalities of Conjecture 5.1. -/
theorem Maximum.euler_iff (h : Maximum n a r) :
    total n a r = (euler n a).natAbs ↔
      ∃ s, Feasible n a s ∧ total n a s = (euler n a).natAbs := by
  refine ⟨fun he => ⟨r,h.1,he⟩,?_⟩
  rintro ⟨s,hs,he⟩
  exact le_antisymm ((h.le_total hs).trans_eq he) (euler_bound h.1)

end TopComb.ChainOpt

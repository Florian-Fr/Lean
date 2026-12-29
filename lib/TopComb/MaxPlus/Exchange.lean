module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

/-! # Exchanging two rows of a finite assignment -/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus

open Finset Equiv Equiv.Perm
open scoped Classical

variable {I : Type} [Fintype I]

private theorem first_hit (p : Perm I) {i r : I} (hne : i ≠ r) (h : p.SameCycle i r) :
    ∃ m : ℕ, 0 < m ∧ (p^m) i = r ∧ ∀ k : ℕ, 0 < k → k < m →
      (p^k) i ≠ r ∧ (p^k) i ≠ i := by
  obtain ⟨m, hm, hmin⟩ := Nat.findX h.exists_nat_pow_eq
  refine ⟨m, Nat.pos_of_ne_zero (fun he => hne (by simpa [he] using hm)), hm, ?_⟩
  intro k hk hkm
  refine ⟨hmin k hkm, fun he => hmin (m-k) (by omega) ?_⟩
  calc
    _ = (p^(m-k)) ((p^k) i) := by rw [he]
    _ = r := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkm.le, hm]

/-- Interchanging the successors of two points of a cycle splits the cycle. -/
private theorem split_cycle (p : Perm I) {i r : I} (hne : i ≠ r) (h : p.SameCycle i r) :
    ¬ (p * swap i r).SameCycle i r := by
  let t := p * swap i r
  intro ht
  obtain ⟨m,hm,hem,h₁⟩ := first_hit p hne h
  obtain ⟨n,hn,hen,h₂⟩ := first_hit t (Ne.symm hne) ht.symm
  have eq (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) : (t^k) r = (p^k) i := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
      rcases k.eq_zero_or_pos with rfl|hpos
      · simp [t]
      · rw [ih hpos (by omega)]
        obtain ⟨hr, hi⟩ := h₁ k hpos (by omega)
        exact congrArg p (swap_apply_of_ne_of_ne hi hr)
  rcases lt_trichotomy n m with hlt|he|hgt
  · exact (h₁ n hn hlt).2 ((eq n hn hlt.le).symm.trans hen)
  · subst n
    exact hne (hen.symm.trans ((eq m hm le_rfl).trans hem))
  · exact (h₂ m hm hgt).2 ((eq m hm le_rfl).trans hem)

variable {G : Type} [AddCommGroup G]

/-- The weight of the assignment sending row `i` to column `p i`. -/
def score (a : I → I → G) (p : Perm I) := ∑ i, a i (p i)

private theorem score_split (a : I → I → G) (p : Perm I) (i : I) :
    score a (p.cycleOf i) + score a (p * (p.cycleOf i)⁻¹) = score a p + score a 1 := by
  unfold score
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : p.SameCycle i j
  · have h' : p⁻¹.SameCycle i j := sameCycle_inv.mpr h
    rw [h.cycleOf_apply, Perm.mul_apply, cycleOf_inv, h'.cycleOf_apply,
      ← Perm.mul_apply, mul_inv_cancel]
  · rw [cycleOf_apply_of_not_sameCycle h, Perm.mul_apply, cycleOf_inv,
      cycleOf_apply_of_not_sameCycle (mt sameCycle_inv.mp h), Perm.one_apply, add_comm]

private theorem swap_score (a : I → I → G) (r i : I) (h : ∀ j, a r j = 0) (p : Perm I) :
    score a (p * swap i r) + a i (p i) = score a p + a i (p r) := by
  have ht : score a (p * swap i r) = ∑ j, a (swap i r j) (p j) := by
    refine Fintype.sum_equiv (swap i r) _ _ ?_
    intro j
    simp
  rw [ht]
  unfold score
  by_cases he : i = r
  · simp [he]
  let s : Finset I := (univ.erase r).erase i
  have aux (f : I → G) : ∑ j, f j = ∑ j ∈ s, f j + f i + f r := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨he, mem_univ i⟩), sum_erase_add _ _ (mem_univ r)]
  rw [aux (fun j => a (swap i r j) (p j)), aux (fun j => a j (p j))]
  have e : ∑ j ∈ s, a (swap i r j) (p j) = ∑ j ∈ s, a j (p j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [swap_apply_of_ne_of_ne (mem_erase.mp hj).1 (mem_erase.mp (mem_erase.mp hj).2).1]
  rw [e, swap_apply_left, swap_apply_right, h, h, add_zero, add_zero, add_right_comm]

/-- An assignment with one free row can be rerouted so that this row takes
the diagonal column of row `i`, with the weight at row `i` counted twice.
The identity maximizes the weight without the extra term. -/
theorem exchange [LinearOrder G] [IsOrderedAddMonoid G]
    (a : I → I → G) (r i : I) (hi : i ≠ r) (h : ∀ j, a r j = 0)
    (opt : ∀ p, score a p ≤ score a 1) (p : Perm I) :
    ∃ q : Perm I, q r = i ∧ score a p + a i (p r) ≤ score a q + a i i := by
  have aux (s : Perm I) (hs : ¬ s.SameCycle i r) :
      ∃ q : Perm I, q r = i ∧ score a s + a i (s r) ≤ score a q + a i i := by
    let t := s * (s.cycleOf i)⁻¹
    have ht : score a s ≤ score a t := by
      apply le_of_add_le_add_left (a := score a 1)
      rw [add_comm _ (score a s), ← score_split a s i]
      exact add_le_add_left (opt _) _
    have ti : t i = i := by
      simp [t, cycleOf_inv]
    have tr : t r = s r := by
      simp [t, cycleOf_inv, cycleOf_apply_of_not_sameCycle (mt sameCycle_inv.mp hs)]
    refine ⟨t * swap i r, by simp [ti], ?_⟩
    have he := swap_score a r i h t
    rw [ti,tr] at he
    rw [he]
    gcongr
  by_cases hs : p.SameCycle i r
  · obtain ⟨q,hq,hq'⟩ := aux _ (split_cycle p hi hs)
    rw [Perm.mul_apply, swap_apply_right, swap_score a r i h p] at hq'
    exact ⟨q,hq,hq'⟩
  exact aux p hs

end TopComb.MaxPlus

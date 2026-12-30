module

public import TopComb.ShatterHelly.AlgCech
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Counting monomials by their support

There are `(k - 1).choose (|S| - 1)` exponent vectors of degree `k ≥ 1` with the support `S`. The
sum of a function of the support over the exponent vectors of degree `k` is therefore a sum over
the sets of labels with these weights (`sum_degSet`).
-/

@[expose] public section

open Finset

namespace TopComb.ShatterHelly

variable {n : ℕ}

/-- The exponent vectors of degree `k`. -/
abbrev degSet (n k : ℕ) : Finset (Fin n → ℕ) := piAntidiag univ k

theorem mem_degSet {k : ℕ} {a : Fin n → ℕ} : a ∈ degSet n k ↔ ∑ i, a i = k := by
  simp [degSet]

theorem card_piAntidiag_nat (S : Finset (Fin n)) (m : ℕ) :
    (piAntidiag S m).card = (S.card + m - 1).choose m := by
  rw [← card_finsuppAntidiag_nat_eq_choose, finsuppAntidiag, card_map, card_attach]

theorem ind_le {S : Finset (Fin n)} {a : Fin n → ℕ} (h : msupp a = S) (i : Fin n) :
    ind S i ≤ a i := by
  subst h
  simp only [ind, mem_msupp]
  split_ifs <;> omega

/-- The number of the exponent vectors of degree `k` with the support `S`. -/
theorem card_degSet_msupp {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ((degSet n k).filter (msupp · = S)).card = (k - 1).choose (S.card - 1) := by
  have hS1 := hS.card_pos
  have hsub {a : Fin n → ℕ} (h : msupp a = S) :
      ∑ i, (a i - ind S i) + S.card = ∑ i, a i := by
    rw [← sum_ind S, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (ind_le h i)
  rcases lt_or_ge k S.card with h1 | h1
  · rw [Nat.choose_eq_zero_of_lt (by omega), card_eq_zero, filter_eq_empty_iff]
    intro a ha h2
    have := hsub h2
    rw [mem_degSet.mp ha] at this
    omega
  · have h2 : ((degSet n k).filter (msupp · = S)).card = (piAntidiag S (k - S.card)).card := by
      refine card_bij' (fun a _ i => a i - ind S i) (fun a _ i => a i + ind S i) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨ha, h3⟩ := mem_filter.mp ha
        have h4 := hsub h3
        rw [mem_degSet.mp ha] at h4
        have h5 : ∀ i, a i - ind S i ≠ 0 → i ∈ S := fun i hi => by
          rw [← h3, mem_msupp]
          omega
        refine mem_piAntidiag.mpr ⟨?_, h5⟩
        rw [sum_subset (subset_univ S) fun i _ hi => by
          by_contra h6
          exact hi (h5 i h6)]
        omega
      · intro a ha
        obtain ⟨ha, h3⟩ := mem_piAntidiag.mp ha
        refine mem_filter.mpr ⟨mem_degSet.mpr ?_, ?_⟩
        · rw [sum_add_distrib, sum_ind, ← sum_subset (subset_univ S) fun i _ hi => by
            by_contra h6
            exact hi (h3 i h6), ha]
          omega
        · ext i
          have := h3 i
          simp only [mem_msupp, ind]
          split_ifs with h6
          · simp [h6]
          · simp only [add_zero, h6, iff_false]
            exact fun h => h6 (this h)
      · intro a ha
        funext i
        exact Nat.sub_add_cancel (ind_le (mem_filter.mp ha).2 i)
      · intro a _
        funext i
        exact Nat.add_sub_cancel _ _
    rw [h2, card_piAntidiag_nat, show S.card + (k - S.card) - 1 = k - 1 by omega,
      ← Nat.choose_symm (by omega)]
    congr 1
    omega

/-- The sum over the exponent vectors of degree `k ≥ 1` of a function of the support. -/
theorem sum_degSet {k : ℕ} (hk : 1 ≤ k) (g : Finset (Fin n) → ℕ) :
    ∑ a ∈ degSet n k, g (msupp a) =
      ∑ s ∈ Icc 1 k, (k - 1).choose (s - 1) * ∑ S ∈ powersetCard s univ, g S := by
  have h1 : ∑ a ∈ degSet n k, g (msupp a) =
      ∑ S : Finset (Fin n), ((degSet n k).filter (msupp · = S)).card * g S := by
    rw [← sum_fiberwise_of_maps_to (g := msupp) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], sum_const, smul_eq_mul]
  have h2 : ∀ s ∈ Icc 1 k, (k - 1).choose (s - 1) * ∑ S ∈ powersetCard s univ, g S =
      ∑ S : Finset (Fin n) with S.card = s, ((degSet n k).filter (msupp · = S)).card * g S := by
    intro s hs
    rw [mul_sum, powersetCard_eq_filter, powerset_univ]
    refine sum_congr rfl fun S hS => ?_
    have hS' := (mem_filter.mp hS).2
    rw [card_degSet_msupp hk S (card_pos.mp (by have := (mem_Icc.mp hs).1; omega)), hS']
  rw [h1, sum_congr rfl h2]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_eq]
  split_ifs with hS
  · rfl
  · refine mul_eq_zero_of_left ?_ _
    rcases S.eq_empty_or_nonempty with rfl | hS0
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro a ha h3
      have h4 : ∑ i, a i = 0 := sum_eq_zero fun i _ => by
        by_contra h5
        have := mem_msupp.mpr h5
        simp [h3] at this
      rw [mem_degSet.mp ha] at h4
      omega
    · rw [card_degSet_msupp hk S hS0]
      refine Nat.choose_eq_zero_of_lt ?_
      have := hS0.card_pos
      rw [mem_Icc] at hS
      omega

end TopComb.ShatterHelly

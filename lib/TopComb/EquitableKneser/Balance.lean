module

public import TopComb.EquitableKneser.Basic
import all TopComb.Kneser.ColorfulParts

/-! # Trimming equitable tuples for the product step -/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset TopComb.ColorfulParts

variable {α ι : Type*} [Fintype ι] [Nonempty ι] {A B : ι → Finset α}

private theorem total_eq_capacity (h : Balanced A) : (∑ i, #(A i)) = capacity A := by
  classical
  obtain ⟨j,hj⟩ := base_eq A
  have he (i) : #(A i) = base A + if i ∈ extra A then 1 else 0 := by
    have := h i j
    have := base_le A i
    simp only [mem_extra]
    split <;> omega
  simp_rw [he]
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, sum_boole]
  simp [capacity]

/-- Trim to any prescribed smaller total, keeping all sizes within one. -/
theorem Balanced.trim (h : Balanced A) {t : ℕ} (ht : t ≤ ∑ i, #(A i)) :
    ∃ B : ι → Finset α, (∀ i, B i ⊆ A i) ∧ Balanced B ∧ (∑ i, #(B i)) = t := by
  rw [total_eq_capacity h] at ht
  obtain ⟨a,ha,he,hb⟩ := balanced_counts _ _ ht
  choose B hB hcard using fun i => exists_subset_card_eq (ha i)
  exact ⟨B,hB,fun i j => by rw [hcard,hcard]; exact hb _ _, by simp_rw [hcard]; exact he⟩

omit [Nonempty ι] in
/-- Two equitable blocks of the same length and totals differing by at most
one remain equitable across their common boundary. -/
theorem Balanced.compare (ha : Balanced A) (hb : Balanced B)
    (ht : (∑ i, #(A i)) ≤ (∑ i, #(B i)) + 1) (i j : ι) : #(A i) ≤ #(B j) + 1 := by
  by_contra! hn
  have h₁ : ∑ k, #(A k) > ∑ _ : ι, (#(B j) + 1) := by
    refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,hn⟩
    have := ha i k
    omega
  have h₂ : ∑ k, #(B k) < ∑ _ : ι, (#(B j) + 1) :=
    sum_lt_sum (fun k _ => hb k j) ⟨j,mem_univ _, Nat.lt_succ_self _⟩
  omega

end TopComb.EquitableKneser

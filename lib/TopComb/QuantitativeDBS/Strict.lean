module

public import TopComb.QuantitativeDBS.Signs
import Mathlib.Tactic.Linarith

/-! # Unique tight rows of the signed supports -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}

theorem flag_bounds (s : Finset (Fin n)) (i) : 0 ≤ flag s i ∧ flag s i ≤ 1 := by
  simp only [flag]; split <;> simp

theorem strict_same (s t : Finset (Fin n)) (hne : s ≠ t) :
    (n+1 : ℝ) * ∑ i ∈ t, (flag s i - 1) - ∑ i ∈ tᶜ, flag s i < 0 := by
  have hi : ∀ i ∈ t, flag s i - 1 ≤ 0 := fun i _ => sub_nonpos.mpr (flag_bounds s i).2
  have hj : ∀ i ∈ tᶜ, 0 ≤ flag s i := fun i _ => (flag_bounds s i).1
  by_contra! h
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n+1 : ℝ)) (sum_nonpos hi)
  have h₂ := sum_nonneg hj
  have h₃ : (∑ i ∈ tᶜ, flag s i) = 0 := by linarith
  have h₄ : (n+1 : ℝ) * ∑ i ∈ t, (flag s i - 1) = 0 := by linarith
  have h₅ := (sum_eq_zero_iff_of_nonpos hi).mp
    ((mul_eq_zero.mp h₄).resolve_left (by positivity))
  apply hne
  apply Subset.antisymm
  · intro i hs
    by_contra ht
    have hz := (sum_eq_zero_iff_of_nonneg hj).mp h₃ i (mem_compl.mpr ht)
    simp [flag,hs] at hz
  · intro i ht
    by_contra hs
    simpa [flag,hs] using h₅ i ht

theorem strict_other (s t : Finset (Fin n)) (ht : t.Nonempty) :
    (n+1 : ℝ) * ∑ i ∈ t, ((-flag s) i - 1) - ∑ i ∈ tᶜ, (-flag s) i < 0 := by
  have h₁ : (∑ i ∈ t, ((-flag s) i - 1)) ≤ -1 := by
    calc
      _ ≤ ∑ _i ∈ t, (-1 : ℝ) :=
        sum_le_sum fun i _ => by rw [Pi.neg_apply]; linarith [(flag_bounds s i).1]
      _ ≤ -1 := by
        simp only [sum_const,nsmul_eq_mul,mul_neg,mul_one,neg_le_neg_iff]
        exact_mod_cast card_pos.mpr ht
  have h₂ : -(n : ℝ) ≤ ∑ i ∈ tᶜ, (-flag s) i := by
    calc
      _ ≤ ∑ _i ∈ tᶜ, (-1 : ℝ) := by
        simp only [sum_const,nsmul_eq_mul,mul_neg,mul_one,neg_le_neg_iff]
        exact_mod_cast (card_le_univ tᶜ).trans_eq (Fintype.card_fin n)
      _ ≤ _ := sum_le_sum fun i _ => neg_le_neg (flag_bounds s i).2
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n+1 : ℝ)),h₂]

theorem test_strict (a b : Label n) (hne : b ≠ a) : test b (witness a) < 0 := by
  rw [test_apply,witness]
  by_cases h : b.1 = a.1
  · rw [h,orient_self]
    exact strict_same _ _ fun he => hne (Prod.ext h (Subtype.ext he.symm))
  have he : orient b.1 (orient a.1 (flag a.2.val)) = -flag a.2.val := by
    cases ha : a.1 <;> cases hb : b.1 <;> simp_all [orient]
  rw [he]
  exact strict_other _ _ b.2.property

end TopComb.QuantitativeDBS

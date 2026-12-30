module

public import TopComb.FacetTransversals.Gaps
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Transversal bounds for the families of equal-length pairs

The complement of a minimum transversal contains no facet. The gap bounds for that
complement and the explicit periodic transversal give both inequalities of Theorem 3.6
of arXiv:2407.19693.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals

private theorem lower_of_complement {n t a b c : ℕ} (ht : t ≤ n) (hc : 0 < c)
    (h : (n - t) * c ≤ a * n + b * c) :
    (n : ℝ) * (1 - (a : ℝ) / c) - b ≤ t := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have h' : ((n : ℝ) - t) * c ≤ (a : ℝ) * n + b * c := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast h
  apply (mul_le_mul_iff_left₀ hc').mp
  rw [sub_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ hc'.ne']
  linarith

/-- **Even case of Theorem 3.6 of arXiv:2407.19693.** For `d = 2k` the transversal
number is at least `n(1 - 1/(s+1)) - ks` and at most `n - ⌊n/(s+1)⌋`. -/
theorem evenFacets_bounds (n s : ℕ) {k : ℕ} (hk : 0 < k) :
    (n : ℝ) * (1 - 1 / (s + 1 : ℝ)) - (k : ℝ) * s ≤
      transversalNumber (Icc 1 n) (evenFacets n k s) ∧
    transversalNumber (Icc 1 n) (evenFacets n k s) ≤ n - n / (s + 1) := by
  refine ⟨?_, (isTransversal_evenFacets n s hk).number_le.trans
    (card_periodicTransversal n s).le⟩
  obtain ⟨T, hT, ht⟩ := exists_min_transversal (uniform_evenFacets n k s) (by omega)
  have hc : #T ≤ n := by simpa [Nat.card_Icc] using card_le_card hT.1
  have h := card_mul_le_of_no_evenFacets (S := Icc 1 n \ T) sdiff_subset hk
    (fun _ he => hT.not_subset_sdiff he)
  rw [card_sdiff_of_subset hT.1, Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [← ht]
  simpa using lower_of_complement (a := 1) (b := k * s) (c := s + 1) hc (by omega)
    (by simpa using h)

/-- **Odd case of Theorem 3.6 of arXiv:2407.19693.** For `d = 2k + 1` the transversal
number is at least `n(1 - 2/(s+2)) - 2ks` and at most `n - ⌊n/(s+1)⌋`. -/
theorem oddFacets_bounds (n s : ℕ) {k : ℕ} (hk : 0 < k) :
    (n : ℝ) * (1 - 2 / (s + 2 : ℝ)) - 2 * (k : ℝ) * s ≤
      transversalNumber (Icc 1 n) (oddFacets n k s) ∧
    transversalNumber (Icc 1 n) (oddFacets n k s) ≤ n - n / (s + 1) := by
  refine ⟨?_, (isTransversal_oddFacets n s hk).number_le.trans
    (card_periodicTransversal n s).le⟩
  obtain ⟨T, hT, ht⟩ := exists_min_transversal (uniform_oddFacets n k s) (by omega)
  have hc : #T ≤ n := by simpa [Nat.card_Icc] using card_le_card hT.1
  have h := card_mul_le_of_no_oddFacets (S := Icc 1 n \ T) sdiff_subset hk
    (fun _ he => hT.not_subset_sdiff he)
  rw [card_sdiff_of_subset hT.1, Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [← ht]
  simpa using lower_of_complement hc (by omega) h

end TopComb.FacetTransversals

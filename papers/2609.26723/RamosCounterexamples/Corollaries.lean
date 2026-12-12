module

public import RamosCounterexamples.Polynomial
public import TopComb.PhaseRetrieval.Numbers
public import TopComb.PhaseRetrieval.General

/-!
# Consequences for phase retrieval

The upper bounds of Section 5 of arXiv:2609.26723: the even one from Lemma 4.1, the odd one from
the Balan–Casazza–Edidin bound `p₊(r) ≤ 2r − 1` (`TopComb.PhaseRetrieval.pPlus_le_two_mul_sub_one`).
The lower bounds of Corollary 5.1, which rest on the sharp equipartition values of Blagojević,
Frick, Haase and Ziegler, are in `RamosCounterexamples.SharpCounts`.
-/

@[expose] public section

namespace RamosCounterexamples

open TopComb.PhaseRetrieval

/-- `p₊(r) ≤ 2r − 2` for even `r ≥ 4` (arXiv:2609.26723, Section 5), from Lemma 4.1. -/
theorem pPlus_even_le (n : ℕ) (hn : 2 ≤ n) : pPlus (2 * n) ≤ 4 * n - 2 :=
  pPlus_le (prpsd_even n hn)

/-- The upper bound `p₊(2^k+2) ≤ 2^{k+1}+2` of Corollary 5.1 of arXiv:2609.26723. -/
theorem corollary_5_1_even_upper (k : ℕ) (hk : 1 ≤ k) :
    pPlus (2 ^ k + 2) ≤ 2 ^ (k + 1) + 2 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (k - 1) := by rw [pow_succ]; omega
  have hpositive : 0 < 2 ^ (k - 1) := by positivity
  have hn : 2 ≤ 2 ^ (k - 1) + 1 := by omega
  have hdim : 2 * (2 ^ (k - 1) + 1) = 2 ^ k + 2 := by omega
  have hcount : 4 * (2 ^ (k - 1) + 1) - 2 = 2 ^ (k + 1) + 2 := by
    rw [pow_succ]
    omega
  simpa only [hdim, hcount] using pPlus_even_le (2 ^ (k - 1) + 1) hn

/-- `p₊(4) ≤ 6` (arXiv:2609.26723, Section 5). -/
theorem pPlus_four_le_six : pPlus 4 ≤ 6 := by
  simpa using pPlus_even_le 2 (by decide)

/-- Corollary 5.1 of arXiv:2609.26723: the minimum `p₊(2^k+2)` is attained by positive
definite measurements. -/
theorem corollary_5_1_even_posDef (k : ℕ) :
    ∃ A : Fin (pPlus (2 ^ k + 2)) →
      Matrix (Fin (2 ^ k + 2)) (Fin (2 ^ k + 2)) ℝ,
      (∀ i, (A i).PosDef) ∧ DoesPR A :=
  (prpsd_pPlus (2 ^ k + 2)).exists_posDef

/-- The upper bound `p₊(2^k+1) ≤ 2^{k+1}+1` of Corollary 5.1 of arXiv:2609.26723, from
`2r − 1` rank-one measurements in general position (Balan–Casazza–Edidin). It holds for every
`k ≥ 0`. -/
theorem corollary_5_1_odd_upper (k : ℕ) : pPlus (2 ^ k + 1) ≤ 2 ^ (k + 1) + 1 := by
  have h := pPlus_le_two_mul_sub_one (2 ^ k + 1)
  rwa [show 2 * (2 ^ k + 1) - 1 = 2 ^ (k + 1) + 1 by rw [pow_succ]; omega] at h

/-- Corollary 5.1 of arXiv:2609.26723: the minimum `p₊(2^k+1)` is attained by positive
definite measurements. -/
theorem corollary_5_1_odd_posDef (k : ℕ) :
    ∃ A : Fin (pPlus (2 ^ k + 1)) →
      Matrix (Fin (2 ^ k + 1)) (Fin (2 ^ k + 1)) ℝ,
      (∀ i, (A i).PosDef) ∧ DoesPR A :=
  (prpsd_pPlus (2 ^ k + 1)).exists_posDef

end RamosCounterexamples

module

public import TopComb.Necklace.Splitting
public import TopComb.HobbyRice.Cuts

/-!
# Signed continuous increments

The two-class case of Theorem 2.2 of arXiv:1806.02484 in signed form. Squared sphere coordinates
parametrize cut lengths, and the corresponding signs define a continuous odd test map
(`incrTestMap` in `TopComb.HobbyRice.Cuts`).
-/

@[expose] public section

noncomputable section

open Set Metric Topology
open scoped BigOperators Classical

namespace TopComb.Necklace

open HobbyRice (cuts cuts_zero cuts_last cuts_monotone sign sign_eq_one_or_neg_one)

/-- The two-class case of Theorem 2.2 of arXiv:1806.02484, expressed with signed increments. -/
theorem exists_signed_increment_partition (m : ℕ) (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ∃ t : Fin (m + 2) → ℝ, IsCutSeq t ∧
      ∃ ε : Fin (m + 1) → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ k, ∑ j, ε j * (f k (t j.succ) - f k (t j.castSucc)) = 0 := by
  obtain ⟨x, hx⟩ := exists_sum_sign_mul_increment_eq_zero f hf
  exact ⟨cuts x, ⟨cuts_monotone x, cuts_zero x, cuts_last x⟩, sign x, sign_eq_one_or_neg_one x, hx⟩

/-- The two-class case of Theorem 2.2 of arXiv:1806.02484. -/
theorem splits_two : Splits 2 := by
  intro m f hf
  have hm : (2 - 1) * m = m := by omega
  rw [hm]
  obtain ⟨t, ht, ε, hε, hsum⟩ := exists_signed_increment_partition m f hf
  let T : Fin (m + 1) → Fin 2 := fun j ↦ if ε j = 1 then 0 else 1
  refine ⟨t, ht, T, ?_⟩
  have heq (k : Fin m) : classIncr (f k) t T 0 = classIncr (f k) t T 1 := by
    have h : classIncr (f k) t T 0 - classIncr (f k) t T 1 =
        ∑ j, ε j * (f k (t j.succ) - f k (t j.castSucc)) := by
      unfold classIncr
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases hε j with h | h <;> norm_num [T, h]
    linarith [hsum k]
  intro k i i'
  fin_cases i <;> fin_cases i'
  · rfl
  · exact heq k
  · exact (heq k).symm
  · rfl

end TopComb.Necklace

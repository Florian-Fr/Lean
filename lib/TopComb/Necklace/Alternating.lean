module

public import TopComb.Necklace.Increments

/-!
# Alternating continuous increments

Sign compression and alternating increment partitions, as used in Corollary 2.3 of
arXiv:1806.02484. Adjacent intervals with equal signs are merged, and terminal repetitions
preserve the number of available cuts.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped Classical

namespace TopComb.Necklace

/-- The alternating sum of a function's increments along a cut sequence. -/
def alternatingSum {n : ℕ} (t : Fin (n + 2) → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) * (g (t j.succ) - g (t j.castSucc))

theorem alternatingSum_cons {n : ℕ} (a : ℝ) (t : Fin (n + 2) → ℝ) (g : ℝ → ℝ) :
    alternatingSum (Fin.cons a t) g = g (t 0) - g a - alternatingSum t g := by
  unfold alternatingSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    one_mul, Fin.castSucc_succ, Fin.val_succ, pow_succ]
  simp_rw [mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  ring

theorem alternatingSum_replaceFirst {n : ℕ} (a : ℝ) (t : Fin (n + 2) → ℝ)
    (g : ℝ → ℝ) :
    alternatingSum (Fin.cons a (fun j : Fin (n + 1) ↦ t j.succ)) g =
      alternatingSum t g + g (t 0) - g a := by
  unfold alternatingSum
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    one_mul, Fin.castSucc_succ]
  ring

theorem alternatingSum_snoc {n : ℕ} (t : Fin (n + 2) → ℝ) (g : ℝ → ℝ) :
    alternatingSum (Fin.snoc t (t (Fin.last (n + 1)))) g = alternatingSum t g := by
  unfold alternatingSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last,
    Fin.val_castSucc, sub_self, mul_zero, add_zero]

theorem monotone_cons {n : ℕ} {a : ℝ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (ha : a ≤ t 0) : Monotone (Fin.cons a t) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using ha
  · simpa only [Fin.castSucc_succ, Fin.cons_succ] using ht (Fin.castSucc_le_succ j)

theorem monotone_replaceFirst {n : ℕ} {a : ℝ} {t : Fin (n + 2) → ℝ}
    (ht : Monotone t) (ha : a ≤ t 0) :
    Monotone (Fin.cons a (fun j : Fin (n + 1) ↦ t j.succ)) := by
  apply monotone_cons
  · intro i j hij
    exact ht (Fin.succ_le_succ_iff.mpr hij)
  · exact ha.trans (ht (Fin.zero_le _))

theorem monotone_snoc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t) :
    Monotone (Fin.snoc t (t (Fin.last n))) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using ht (Fin.castSucc_le_succ j)

/-- Merge consecutive intervals having the same sign, before padding the cut list. -/
theorem exists_compressed_signed {n : ℕ} (t : Fin (n + 2) → ℝ) (ht : Monotone t)
    (ε : Fin (n + 1) → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∃ k ≤ n, ∃ u : Fin (k + 2) → ℝ, Monotone u ∧ u 0 = t 0 ∧
      u (Fin.last (k + 1)) = t (Fin.last (n + 1)) ∧
      ∀ g : ℝ → ℝ,
        (∑ j, ε j * (g (t j.succ) - g (t j.castSucc))) = ε 0 * alternatingSum u g := by
  induction n with
  | zero =>
      refine ⟨0, le_rfl, t, ht, rfl, rfl, ?_⟩
      intro g
      simp [alternatingSum]
  | succ n ih =>
      obtain ⟨k, hk, u, hu, hu₀, hu₁, heq⟩ :=
        ih (fun j ↦ t j.succ) (fun _ _ hij ↦ ht (Fin.succ_le_succ_iff.mpr hij))
          (fun j ↦ ε j.succ) (fun j ↦ hε j.succ)
      have ha : t 0 ≤ u 0 := by rw [hu₀]; exact ht (Fin.zero_le _)
      have hsum (g : ℝ → ℝ) :
          (∑ j, ε j * (g (t j.succ) - g (t j.castSucc))) =
            ε 0 * (g (u 0) - g (t 0)) + ε (Fin.succ 0) * alternatingSum u g := by
        rw [Fin.sum_univ_succ]
        rw [← heq]
        simp only [Fin.castSucc_zero, Fin.castSucc_succ, hu₀]
      by_cases hsign : ε 0 = ε (Fin.succ 0)
      · let v : Fin (k + 2) → ℝ := Fin.cons (t 0) (fun j : Fin (k + 1) ↦ u j.succ)
        refine ⟨k, by omega, v, monotone_replaceFirst hu ha, rfl, ?_, ?_⟩
        · simpa [v, Fin.succ_last] using hu₁
        · intro g
          rw [hsum, hsign]
          dsimp [v]
          rw [alternatingSum_replaceFirst]
          ring
      · have hneg : ε (Fin.succ 0) = -ε 0 := by
          rcases hε 0 with h₀ | h₀ <;> rcases hε (Fin.succ 0) with h₁ | h₁ <;>
            simp_all
        let v : Fin (k + 3) → ℝ := Fin.cons (t 0) u
        refine ⟨k + 1, by omega, v, monotone_cons hu ha, rfl, ?_, ?_⟩
        · simpa [v] using hu₁
        · intro g
          rw [hsum, hneg]
          dsimp [v]
          rw [alternatingSum_cons]
          ring

/-- Padding by terminal repetitions preserves every alternating increment sum. -/
theorem exists_pad_alternating {k n : ℕ} (hkn : k ≤ n) (t : Fin (k + 2) → ℝ)
    (ht : Monotone t) :
    ∃ u : Fin (n + 2) → ℝ, Monotone u ∧ u 0 = t 0 ∧
      u (Fin.last (n + 1)) = t (Fin.last (k + 1)) ∧
      ∀ g : ℝ → ℝ, alternatingSum u g = alternatingSum t g := by
  induction n, hkn using Nat.le_induction with
  | base => exact ⟨t, ht, rfl, rfl, fun _ ↦ rfl⟩
  | succ n _ ih =>
      obtain ⟨u, hu, hu₀, hu₁, heq⟩ := ih
      refine ⟨Fin.snoc u (u (Fin.last (n + 1))), monotone_snoc hu, ?_, ?_, ?_⟩
      · simpa using hu₀
      · simpa using hu₁
      · intro g
        exact (alternatingSum_snoc u g).trans (heq g)

/-- Sign compression used in Corollary 2.3 of arXiv:1806.02484: the signed increment sum
equals the initial sign times an alternating sum, for every real-valued function. -/
theorem exists_alternating_of_signed {n : ℕ} (t : Fin (n + 2) → ℝ)
    (ht : IsCutSeq t) (ε : Fin (n + 1) → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∃ t' : Fin (n + 2) → ℝ, IsCutSeq t' ∧ ∀ g : ℝ → ℝ,
      (∑ j, ε j * (g (t j.succ) - g (t j.castSucc))) =
        ε 0 * ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) *
          (g (t' j.succ) - g (t' j.castSucc)) := by
  obtain ⟨k, hk, u, hu, hu₀, hu₁, heq⟩ := exists_compressed_signed t ht.1 ε hε
  obtain ⟨v, hv, hv₀, hv₁, hpad⟩ := exists_pad_alternating hk u hu
  refine ⟨v, ⟨hv, hv₀.trans (hu₀.trans ht.2.1), hv₁.trans (hu₁.trans ht.2.2)⟩, ?_⟩
  intro g
  rw [heq, ← hpad]
  rfl

/-- The alternating form of the two-class splitting used in Corollary 2.3 of
arXiv:1806.02484, for any finite family of continuous functions. -/
theorem exists_alternating_increment_partition (m : ℕ) (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ∃ t : Fin (m + 2) → ℝ, IsCutSeq t ∧
      ∀ k, ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) *
        (f k (t j.succ) - f k (t j.castSucc)) = 0 := by
  obtain ⟨t, ht, ε, hε, hsum⟩ := exists_signed_increment_partition m f hf
  obtain ⟨u, hu, heq⟩ := exists_alternating_of_signed t ht ε hε
  refine ⟨u, hu, ?_⟩
  intro k
  have h := heq (f k)
  rw [hsum k] at h
  have hne : ε 0 ≠ 0 := by rcases hε 0 with h | h <;> norm_num [h]
  exact (mul_eq_zero.mp h.symm).resolve_left hne

end TopComb.Necklace

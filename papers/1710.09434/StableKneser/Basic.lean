import TopComb.Kneser.AlmostBounds
import TopComb.Tverberg.HellMatching

/-!
# Tverberg and Kneser statements

Theorems 2.1, 2.2, 3.1, and 3.4, Lemma 3.2, the matching case of Theorem 3.3, and the
proposition expressing Conjecture 3.9 of arXiv:1710.09434.
-/

noncomputable section

open TopComb Finset

namespace StableKneser

/-- Theorem 2.1 of arXiv:1710.09434, with `N + 1` ground vertices. -/
theorem theorem_2_1 {r d N : ℕ} (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1) ≤ N) (K : Cx N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space)
    (hno : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) :
    N / (r - 1) - d ≤ familyChromatic r (K.minNonfaces (Cx.full N)) :=
  le_familyChromatic_of_noCoincidence hpp hN K f hf hno

/-- Theorem 2.2 of arXiv:1710.09434 (Alon–Frankl–Lovász). -/
theorem theorem_2_2 {r n k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r (kSets n k) = (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_kSets hr hk hn

/-- Theorem 3.1 of arXiv:1710.09434: the generalized Sarkaria implication. -/
theorem theorem_3_1 {r d c N : ℕ} (_hr : 2 ≤ r) {K L : Cx N}
    (hKL : K.faces ⊆ L.faces) (hL : TverbergCx r (d + c) L)
    (hc : KGColorable r c K L)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  exists_tverberg_of_kgColorable hKL hL hc f hf

/-- Lemma 3.2 of arXiv:1710.09434: arbitrarily long sequences whose Tverberg partitions of
the critical size are exactly the colorful partitions. -/
theorem lemma_3_2 {r d : ℕ} (hr : 2 ≤ r) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ ∃ p : Fin N → Fin d → ℝ,
      ∀ c : Fin ((r - 1) * (d + 1) + 1) → Fin r,
        Occurs c p ↔ Colorful r d c := by
  let N := max M ((r - 1) * (d + 1) + 1)
  exact ⟨N, le_max_left _ _, stretchedPts d N,
    fun c => occurs_stretchedPts_iff (by omega) (le_max_right _ _) c⟩

/-- The explicit stretched-sequence form of Lemma 3.2 of arXiv:1710.09434. -/
theorem lemma_3_2_stretched {r d N : ℕ} (hr : 2 ≤ r)
    (hN : (r - 1) * (d + 1) + 1 ≤ N)
    (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) :
    Occurs c (stretchedPts d N) ↔ Colorful r d c :=
  occurs_stretchedPts_iff (by omega) hN c

/-- The matching case of Theorem 3.3 of arXiv:1710.09434 (Hell), for every prime power
`r ≥ 3`. -/
theorem theorem_3_3_matching {r d : ℕ} (hpp : IsPrimePow r) (hr : 3 ≤ r)
    (_hd : 1 ≤ d) (M : Set (Finset (Fin ((r - 1) * (d + 1) + 1))))
    (hM : ∀ e ∈ M, e.card = 2) (hdisj : M.PairwiseDisjoint id) :
    TverbergCx r d ((Cx.full ((r - 1) * (d + 1))).avoid M) :=
  tverbergCx_avoidMatching hpp hr le_rfl M hM hdisj

/-- Theorem 3.4 of arXiv:1710.09434 (Blagojević–Matschke–Ziegler). -/
theorem theorem_3_4 {r d : ℕ} (hr : r.Prime) (_hd : 1 ≤ d)
    {ι : Type*} [DecidableEq ι] (col : Fin ((r - 1) * (d + 1) + 1) → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1)
    (f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((r - 1) * (d + 1)))) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)),
      (∀ i, (σ i).Nonempty ∧ Set.InjOn col (σ i : Set _)) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  optimal_colored_tverberg_simplex hr le_rfl col hcol f hf

/-- Conjecture 3.9 of arXiv:1710.09434, as a proposition only. -/
def Conjecture_3_9 : Prop :=
  ∀ r n k : ℕ, 2 ≤ r → 1 ≤ k → r * k ≤ n →
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable r σ} =
      (n - r * (k - 1) + r - 2) / (r - 1)

end StableKneser

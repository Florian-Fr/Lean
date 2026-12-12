module

public import TopComb.Kneser.Hypergraph

/-!
# Kneser graphs and hypergraphs

Theorem 3.2 of arXiv:1607.01003, in its coloring and graph formulations, and the
prime-power Kneser-hypergraph bound obtained from Corollary 4.7 and general position, restated
from the library (`TopComb.not_familyColorable_kneserHypergraph`,
`TopComb.le_familyChromatic_kneserHypergraph`).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {r n N d : ℕ}

/-- The Kneser-hypergraph lower bound from Corollary 4.7 of arXiv:1607.01003 and
a general-position map of the `(n - 2)`-skeleton. -/
theorem kneserHypergraph_lower_bound (hpp : IsPrimePow r) (hn : 2 ≤ n)
    (hd : r * (n - 2) < (r - 1) * d) (hN : (r - 1) * (d + 1) ≤ N) :
    ¬ FamilyColorable r (N / (r - 1) - d - 1)
      {σ : Finset (Fin (N + 1)) | #σ = n} :=
  not_familyColorable_kneserHypergraph hpp hn hd hN

/-- The numerical Kneser-hypergraph bound from Corollary 4.7 of arXiv:1607.01003. -/
theorem kneserHypergraph_chromatic_lower_bound (hpp : IsPrimePow r) (hn : 2 ≤ n)
    (hd : r * (n - 2) < (r - 1) * d) (hN : (r - 1) * (d + 1) ≤ N) :
    N / (r - 1) - d ≤ familyChromatic r {σ : Finset (Fin (N + 1)) | #σ = n} :=
  le_familyChromatic_kneserHypergraph hpp hn hd hN

/-- Theorem 3.2 of arXiv:1607.01003: every `(k + 1)`-coloring of the `n`-subsets
of a `(2n + k)`-element set has two disjoint sets of the same color. -/
theorem theorem_3_2 (n k : ℕ) (c : Finset (Fin (2 * n + k)) → Fin (k + 1)) :
    ∃ A B : Finset (Fin (2 * n + k)),
      #A = n ∧ #B = n ∧ Disjoint A B ∧ c A = c B := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, ∅, by simp⟩
  by_cases hn1 : n = 1
  · subst n
    by_contra h
    have hinj : Function.Injective (fun i : Fin (2 * 1 + k) => c {i}) := by
      intro i j heq
      by_contra hne
      exact h ⟨{i}, {j}, by simp, by simp, by simpa using hne, heq⟩
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have hn2 : 2 ≤ n := by omega
  have hnot := kneserHypergraph_lower_bound (r := 2) (n := n)
    (N := 2 * n + k - 1) (d := 2 * n - 3) Nat.prime_two.isPrimePow hn2
    (by omega) (by omega)
  have hverts : 2 * n + k - 1 + 1 = 2 * n + k := by omega
  have hcols : (2 * n + k - 1) / (2 - 1) - (2 * n - 3) - 1 = k + 1 := by omega
  rw [hverts, hcols] at hnot
  by_contra h
  apply hnot
  refine ⟨fun A => (c A).val, fun A _ => (c A).isLt, ?_⟩
  intro σ hσ hdj
  refine ⟨0, 1, fun heq => ?_⟩
  exact h ⟨σ 0, σ 1, hσ 0, hσ 1, hdj 0 1 (by decide), Fin.ext heq⟩

/-- The family-hypergraph formulation of Theorem 3.2 of arXiv:1607.01003. -/
theorem theorem_3_2_family (n k : ℕ) :
    ¬ FamilyColorable 2 (k + 1) {A : Finset (Fin (2 * n + k)) | #A = n} := by
  classical
  rintro ⟨c, hc, hp⟩
  let c' (A : Finset (Fin (2 * n + k))) : Fin (k + 1) :=
    if hA : #A = n then ⟨c A, hc A hA⟩ else 0
  obtain ⟨A, B, hA, hB, hd, heq⟩ := theorem_3_2 n k c'
  have hcol : c A = c B := by
    have := congrArg Fin.val heq
    simpa only [c', dite_eq_left hA, dite_eq_left hB] using this
  have hmem : ∀ i : Fin 2, (![A, B] i) ∈ {A | #A = n} := by
    intro i
    fin_cases i <;> simp_all
  have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (![A, B] i) (![A, B] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]
  obtain ⟨i, j, hij⟩ := hp ![A, B] hmem hdisj
  fin_cases i <;> fin_cases j <;> simp_all

/-- The Kneser-graph formulation of Theorem 3.2 of arXiv:1607.01003. -/
theorem theorem_3_2_graph {n k : ℕ} (hn : 1 ≤ n) :
    ¬ (kneserGraph {A : Finset (Fin (2 * n + k)) | #A = n}).Colorable (k + 1) := by
  have hne : ∅ ∉ {A : Finset (Fin (2 * n + k)) | #A = n} := by simp; omega
  exact fun h => theorem_3_2_family n k ((familyColorable_two_iff hne).mpr h)

/-- The chromatic-number form of Theorem 3.2 of arXiv:1607.01003. -/
theorem theorem_3_2_chromatic {n k : ℕ} (hn : 1 ≤ n) :
    (k + 2 : ℕ∞) ≤ (kneserGraph {A : Finset (Fin (2 * n + k)) | #A = n}).chromaticNumber := by
  apply SimpleGraph.le_chromaticNumber_iff_colorable.mpr
  intro m hm
  have hkm : k + 2 ≤ m := by
    by_contra h
    exact theorem_3_2_graph hn (SimpleGraph.Colorable.mono (by omega) hm)
  exact_mod_cast hkm

end IntersectionPatterns

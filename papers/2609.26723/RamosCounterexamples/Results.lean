module

public import RamosCounterexamples.Threshold
public import RamosCounterexamples.CommonNormals
public import RamosCounterexamples.Polynomial

/-!
# Gaussian counterexamples to two-hyperplane equipartitions

The results of arXiv:2609.26723 on equipartitions: Theorem 1.1 applies the Gaussian transfer of
Lemma 3.2 to the positive definite forms of Lemma 4.1. Bounds on `Δ(m,2)` are stated through the
universal equipartition property `EquipartProp`.
-/

@[expose] public section

noncomputable section

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval ProbabilityTheory Matrix

/-- Proposition 2.1 of arXiv:2609.26723, including the equivalent spanning condition. -/
theorem proposition_2_1 {m r : ℕ}
    {A : Fin m → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ i, (A i).IsSymm) :
    (DoesPR A ↔ Nonsingular A) ∧
      (Nonsingular A ↔ ∀ u ≠ 0,
        Submodule.span ℝ (Set.range fun i => A i *ᵥ u) = ⊤) :=
  ⟨doesPR_iff_nonsingular hA, nonsingular_iff_span hA⟩

/-- Proposition 3.1 of arXiv:2609.26723: the compressed covariance forms do phase retrieval
exactly when the Gaussian family has no common equipartition. -/
theorem proposition_3_1 {m d : ℕ}
    (c : Fin m → E d) (S : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ i, (S i).PosDef) (i₀ : Fin m) :
    CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) ↔
      ¬ DoesPR (fun i => compressedMatrix (normalSpace c i₀) (S i)) :=
  commonEquipartition_iff_not_doesPR_compressed c S hS i₀

/-- Lemma 3.2 of arXiv:2609.26723: phase retrieval by `m` positive semidefinite forms on `ℝ^r`
gives `m` nondegenerate Gaussian measures on `ℝ^{m+r-1}` without a common equipartition. -/
theorem lemma_3_2 {m r : ℕ} (h : PRPSD m r) (hm : 1 ≤ m) :
    ∃ (c : Fin m → E (m + r - 1))
      (S : Fin m → Matrix (Fin (m + r - 1)) (Fin (m + r - 1)) ℝ),
      (∀ i, (S i).PosDef) ∧
        ¬ CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) :=
  gaussian_counterexample_of_prpsd h hm

/-- Theorem 3.3 of arXiv:2609.26723: the least dimension in which all `m` nondegenerate
Gaussians have a common equipartition is `m + rho m`. -/
theorem theorem_3_3 {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {d | GaussEquipartProp m d} (m + rho m) :=
  gaussEquipartProp_isLeast hm

/-- Equation (4) of arXiv:2609.26723: if `p₊(r) ≤ m`, then `Δ(m,2) ≥ m + r`. -/
theorem equation_4 {m r : ℕ} (hm : 1 ≤ m) (h : pPlus r ≤ m) :
    ∀ d ≤ m + r - 1, ¬ EquipartProp m d := by
  intro d hd
  exact not_equipartProp_of_pPlus_le hm h hd

/-- Equation (5) of arXiv:2609.26723: if `Δ(m,2) ≤ m + r − 1`, then `p₊(r) ≥ m + 1`. -/
theorem equation_5 {m r : ℕ} (hm : 1 ≤ m)
    (h : ∃ d ≤ m + r - 1, EquipartProp m d) : m + 1 ≤ pPlus r :=
  pPlus_lower_of_equipartProp hm h

/-- Lemma 4.1 of arXiv:2609.26723: `4n−2` positive definite nonsingular measurements on
`ℝ^{2n}` for every `n ≥ 2`. -/
theorem lemma_4_1 {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Fin (4 * n - 2) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      (∀ i, (A i).PosDef) ∧ Nonsingular A :=
  exists_posDef_nonsingular_even n hn

/-- Theorem 1.1 of arXiv:2609.26723: there are `4n−2` nondegenerate Gaussian probability
measures on `ℝ^{6n−3}` with no common equipartition by two affine hyperplanes. -/
theorem theorem_1_1 {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c : Fin (4 * n - 2) → E (6 * n - 3))
      (S : Fin (4 * n - 2) → Matrix (Fin (6 * n - 3)) (Fin (6 * n - 3)) ℝ),
      (∀ i, (S i).PosDef) ∧
        ¬ CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) := by
  have hdim : (4 * n - 2) + 2 * n - 1 = 6 * n - 3 := by omega
  rw [← hdim]
  exact gaussian_counterexample_of_prpsd (prpsd_even n hn) (by omega : 1 ≤ 4 * n - 2)

/-- Theorem 1.1 of arXiv:2609.26723, the bound `Δ(4n−2,2) ≥ 6n−2`: the equipartition
property fails in every dimension `d ≤ 6n−3`. -/
theorem theorem_1_1_delta {n : ℕ} (hn : 2 ≤ n) :
    ∀ d ≤ 6 * n - 3, ¬ EquipartProp (4 * n - 2) d := by
  intro d hd
  exact not_equipartProp_of_prpsd (prpsd_even n hn) (by omega) (by omega)

/-- The lower bound of Corollary 1.2 of arXiv:2609.26723, `Δ(2^s−2,2) ≥ 3·2^{s−1}−2`. -/
theorem corollary_1_2_lower {s : ℕ} (hs : 3 ≤ s) :
    ∀ d < 3 * 2 ^ (s - 1) - 2, ¬ EquipartProp (2 ^ s - 2) d := by
  have hn : 2 ≤ 2 ^ (s - 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ s - 2)
  have hp : 2 ^ s = 4 * 2 ^ (s - 2) := by
    calc
      2 ^ s = 2 ^ ((s - 2) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (s - 2) := by rw [pow_add]; ring
  have hp' : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    calc
      2 ^ (s - 1) = 2 ^ ((s - 2) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (s - 2) := by rw [pow_succ]; omega
  intro d hd
  have hdim : d ≤ 6 * 2 ^ (s - 2) - 3 := by omega
  simpa only [← hp] using theorem_1_1_delta hn d hdim

/-- The first instance of Theorem 1.1 of arXiv:2609.26723: six nondegenerate Gaussians in
dimension nine. -/
theorem six_gaussian_counterexample :
    ∃ (c : Fin 6 → E 9) (S : Fin 6 → Matrix (Fin 9) (Fin 9) ℝ),
      (∀ i, (S i).PosDef) ∧
        ¬ CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) := by
  simpa using theorem_1_1 (n := 2) (by decide)

/-- `Δ(6,2) ≥ 10` (arXiv:2609.26723): a dimension with the equipartition property for six
masses is at least ten. -/
theorem six_measure_threshold_lower {d : ℕ} (h : EquipartProp 6 d) : 10 ≤ d := by
  by_contra hd
  have hnot : ¬ EquipartProp 6 d := by
    simpa using theorem_1_1_delta (n := 2) (by decide) d (by omega)
  exact hnot h

end RamosCounterexamples

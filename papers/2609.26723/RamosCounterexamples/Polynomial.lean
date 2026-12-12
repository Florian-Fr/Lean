module

public import TopComb.PhaseRetrieval.Basic
public import RamosCounterexamples.PolynomialCore

/-!
# Positive definite phase retrieval in even dimensions

This file proves Lemma 4.1 of arXiv:2609.26723. The construction in
`PolynomialCore` is transported along a real basis of complex coefficient vectors,
then its output indices are identified with `Fin (4 * n - 2)`.

The perturbation uses `(4n+1)D + T` for each retained coefficient form `T`.
This larger coefficient permits a coarse convolution estimate and has the same
positive definiteness and nonsingularity properties as the paper's `D + T/4`.
-/

@[expose] public section

noncomputable section

open Matrix LinearMap

namespace RamosCounterexamples

open TopComb.PhaseRetrieval

namespace PolynomialConstruction

theorem finrank_coefficients (n : ℕ) :
    Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, Nat.mul_comm]

/-- A real basis of the complex coefficient space, indexed by its real dimension. -/
def coefficientBasis (n : ℕ) : Module.Basis (Fin (2 * n)) ℝ (Fin n → ℂ) :=
  Module.finBasisOfFinrankEq ℝ (Fin n → ℂ) (finrank_coefficients n)

/-- Matrices for the explicit positive definite coefficient forms. -/
def positiveMatrix (n : ℕ) (i : Output n) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (positiveForm i).toMatrix (coefficientBasis n)

theorem positiveMatrix_isSymm (n : ℕ) (i : Output n) : (positiveMatrix n i).IsSymm := by
  apply (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm (coefficientBasis n)).mpr
  exact ⟨positiveForm_symm i⟩

theorem positiveMatrix_posDef {n : ℕ} (hn : 2 ≤ n) (i : Output n) :
    (positiveMatrix n i).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (positiveMatrix_isSymm n i), ?_⟩
  intro u hu
  simp only [star_trivial]
  rw [positiveMatrix, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  apply positiveForm_pos hn i
  simpa only [map_zero] using (coefficientBasis n).equivFun.symm.injective.ne hu

theorem positiveMatrix_nonsingular {n : ℕ} (hn : 2 ≤ n) :
    Nonsingular (positiveMatrix n) := by
  intro u v h
  have huv := positiveForm_nonsingular hn
    ((coefficientBasis n).equivFun.symm u) ((coefficientBasis n).equivFun.symm v) (by
      intro i
      rw [← LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact h i)
  rcases huv with hu | hv
  · left
    apply (coefficientBasis n).equivFun.symm.injective
    simpa only [map_zero] using hu
  · right
    apply (coefficientBasis n).equivFun.symm.injective
    simpa only [map_zero] using hv

theorem card_output {n : ℕ} (hn : 2 ≤ n) : Fintype.card (Output n) = 4 * n - 2 := by
  simp only [Output, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

end PolynomialConstruction

/-- Lemma 4.1: `4n−2` positive definite real symmetric measurements are nonsingular
on the real vector space of dimension `2n`, for every `n ≥ 2`. -/
theorem exists_posDef_nonsingular_even (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Fin (4 * n - 2) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      (∀ i, (A i).PosDef) ∧ Nonsingular A := by
  let e : PolynomialConstruction.Output n ≃ Fin (4 * n - 2) :=
    Fintype.equivFinOfCardEq (PolynomialConstruction.card_output hn)
  refine ⟨fun i => PolynomialConstruction.positiveMatrix n (e.symm i), ?_, ?_⟩
  · intro i
    exact PolynomialConstruction.positiveMatrix_posDef hn _
  · intro u v h
    apply PolynomialConstruction.positiveMatrix_nonsingular hn u v
    intro i
    simpa using h (e i)

/-- The associated quadratic measurements recover every vector up to sign. -/
theorem exists_posDef_phaseRetrieval_even (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Fin (4 * n - 2) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      (∀ i, (A i).PosDef) ∧ DoesPR A := by
  obtain ⟨A, hA, hns⟩ := exists_posDef_nonsingular_even n hn
  exact ⟨A, hA, hns.doesPR (fun i => (hA i).isHermitian.isSymm)⟩

/-- The even-dimensional measurement bound, expressed using the existence predicate. -/
theorem prpsd_even (n : ℕ) (hn : 2 ≤ n) : PRPSD (4 * n - 2) (2 * n) :=
  prpsd_iff_exists_posDef.mpr (exists_posDef_phaseRetrieval_even n hn)

end RamosCounterexamples

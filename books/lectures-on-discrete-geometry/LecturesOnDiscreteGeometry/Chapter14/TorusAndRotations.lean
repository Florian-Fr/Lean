module

public import TopComb.MeasureConcentration.RotationGroup
public import TopComb.MeasureConcentration.Torus

/-!
# Chapter 14: Concentration on the torus and on the group of rotations

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2, p. 335.
-/

public section

open MeasureTheory Metric ProbabilityTheory TauCeti TauCeti.Probability TopComb

open scoped NNReal

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- The measure of a neighbourhood from the measure of the points that are farther away. -/
private theorem one_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Set Ω} (d : Ω → Ω → ℝ) {t b : ℝ} (h : P.real {x | ∀ a ∈ A, t < d x a} ≤ b) :
    1 - P.real {x | ∃ a ∈ A, d x a ≤ t} ≤ b := by
  have h1 : {x | ∃ a ∈ A, d x a ≤ t} ∪ {x | ∀ a ∈ A, t < d x a} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : ∀ a ∈ A, t < d x a
    · exact .inr hx
    · push Not at hx
      exact .inl hx
  have h2 := measureReal_union_le (μ := P) {x | ∃ a ∈ A, d x a ≤ t} {x | ∀ a ∈ A, t < d x a}
  rw [h1, probReal_univ] at h2
  linarith

/-- **Concentration of measure on the torus** (p. 335). The `n`-dimensional torus is the product of
`n` circles of radius `1` in `ℝ^(2n)`, with the uniform probability measure and the Euclidean
distance. If `A` is a measurable subset with `P[A] ≥ 1/2`, then
`1 - P[A_t] ≤ e^(-t² / (4π))` for all `t ≥ 0`, whatever `n` is. -/
theorem page_335_torus {A : Set (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (Measure.pi fun _ : Fin n =>
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real A) {t : ℝ} (ht : 0 ≤ t) :
    1 - (Measure.pi fun _ : Fin n => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        {x | ∃ a ∈ A, √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - a i‖ ^ 2) ≤ t} ≤
      Real.exp (-t ^ 2 / (4 * Real.pi)) :=
  one_sub_le (Measure.pi fun _ : Fin n => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
    (A := A) (fun x a => √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - a i‖ ^ 2))
    (measureReal_torus_le hA hA2 ht)

/-- **Lipschitz functions on the torus** (p. 335). A function on the `n`-dimensional torus with the
Lipschitz constant `L` for the Euclidean distance of `ℝ^(2n)` is sub-Gaussian around its mean with
the constant `2 π L²`: `E e^(s (f - E f)) ≤ e^(π L² s²)` for all real `s`. -/
theorem page_335_torus_lipschitz {f : (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → ℝ}
    {L : ℝ≥0} (hf : ∀ x y, |f x - f y| ≤
      L * √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - y i‖ ^ 2)) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi fun _ : Fin n =>
        uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      (2 * NNReal.pi * L ^ 2)
      (Measure.pi fun _ : Fin n => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
  hasSubgaussianMGF_torus hf

/-- **Concentration of measure on the group of rotations** (p. 335). The group `SO(n)` carries the
Haar probability measure and the Hilbert–Schmidt distance, the Euclidean distance of the `n²`
entries. If `A` is a measurable subset with `P[A] ≥ 1/2`, then
`1 - P[A_t] ≤ e^(-t² (n - 2) / 32)` for all `t ≥ 0`. -/
theorem page_335_rotations {A : Set (Matrix.specialOrthogonalGroup (Fin n) ℝ)}
    (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).real A) {t : ℝ}
    (ht : 0 ≤ t) :
    1 - (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).real {x | ∃ a ∈ A,
        √(∑ i, ∑ j, ((x : Matrix (Fin n) (Fin n) ℝ) i j -
          (a : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2) ≤ t} ≤
      Real.exp (-t ^ 2 * ((n : ℝ) - 2) / 32) := by
  refine one_sub_le (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)) (A := A)
    (fun x a => √(∑ i, ∑ j, ((x : Matrix (Fin n) (Fin n) ℝ) i j -
      (a : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2))
    ((measureReal_specialOrthogonal_le hA hA2 ht).trans_eq (congrArg _ ?_))
  rw [Fintype.card_fin]
  ring

/-- **Concentration on the group of rotations for the operator norm** (p. 335). The bound of
`page_335_rotations` holds as well when the distance of two rotations is the operator norm of their
difference. -/
theorem page_335_rotations_opNorm {A : Set (Matrix.specialOrthogonalGroup (Fin n) ℝ)}
    (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).real A) {t : ℝ}
    (ht : 0 ≤ t) :
    1 - (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).real {x | ∃ a ∈ A,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((x : Matrix (Fin n) (Fin n) ℝ) -
          (a : Matrix (Fin n) (Fin n) ℝ))‖ ≤ t} ≤
      Real.exp (-t ^ 2 * ((n : ℝ) - 2) / 32) := by
  refine one_sub_le (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)) (A := A)
    (fun x a => ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((x : Matrix (Fin n) (Fin n) ℝ) - (a : Matrix (Fin n) (Fin n) ℝ))‖)
    ((measureReal_specialOrthogonal_opNorm_le hA hA2 ht).trans_eq (congrArg _ ?_))
  rw [Fintype.card_fin]
  ring

/-- **Lipschitz functions on the group of rotations** (p. 335). Let `n ≥ 3`. A function on `SO(n)`
with the Lipschitz constant `L` for the Hilbert–Schmidt distance is sub-Gaussian around its mean
with the constant `4 L² / (n - 2)`: `E e^(s (f - E f)) ≤ e^(2 L² s² / (n - 2))` for all real `s`. -/
theorem page_335_rotations_lipschitz (hn : 3 ≤ n)
    {f : Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ} {L : ℝ≥0}
    (hf : ∀ x y : Matrix.specialOrthogonalGroup (Fin n) ℝ, |f x - f y| ≤
      L * √(∑ i, ∑ j, ((x : Matrix (Fin n) (Fin n) ℝ) i j -
        (y : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2)) :
    HasSubgaussianMGF
      (fun g => f g - ∫ x, f x ∂haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ))
      (4 * L ^ 2 / ((n - 2 : ℕ) : ℝ≥0))
      (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)) := by
  have h := hasSubgaussianMGF_specialOrthogonal (by rwa [Fintype.card_fin]) hf
  rwa [Fintype.card_fin] at h

end LecturesOnDiscreteGeometry

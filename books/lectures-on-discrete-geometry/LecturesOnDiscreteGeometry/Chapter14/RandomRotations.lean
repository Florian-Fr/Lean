module

public import LecturesOnDiscreteGeometry.Chapter14.Medians
public import TopComb.AlmostSphericalSections.RandomFrames
public import TopComb.AlmostSphericalSections.SphereSections
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Chapter 14: Random rotations and Lipschitz functions on subspaces

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.3, pp. 339–340.

An element `g` of `O(n)` or `SO(n)` acts on `ℝⁿ` by the multiplication of its matrix with vectors.
The uniform choice of a rotation refers to the Haar probability measure `TauCeti.haarProb` of the
group.
-/

public section

open MeasureTheory Metric Module TauCeti TauCeti.Probability TopComb

open scoped ENNReal

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **Random rotations** (p. 339). Let `u` be a fixed point of the sphere `S^(n-1)`. If `ρ` is a
random element of `SO(n)`, `n ≥ 2`, or of `O(n)`, then `ρ u` is uniformly distributed on the
sphere. -/
theorem page_339_random_rotation (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (2 ≤ n → (haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).map
        (fun g => isometrySphereMap (specialOrthogonalAction n g) u) =
          uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ∧
      (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map
        (fun g => isometrySphereMap (Matrix.UnitaryGroup.toLinearIsometryEquiv g) u) =
          uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨fun hn => map_specialOrthogonalGroup_apply hn u, map_orthogonalGroup_apply u⟩

/-- **The choice of a random rotation step by step** (p. 339). For an orthogonal matrix `g` let
`a₁, …, a_n` be its columns `frameVector g i`. A probability measure on `O(n)` is the Haar measure
if and only if each vector `a_{k+1}`, given `a₁, …, a_k`, is uniformly distributed on the unit
sphere of the orthogonal complement of `a₁, …, a_k`. The second property is expressed by integrals
of measurable functions `F` of `(a₁, …, a_k)` and `a_{k+1}`. -/
theorem page_339_stepwise (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [IsProbabilityMeasure μ] :
    (∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n),
      frameVector g i = WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).col i)) ∧
    (μ = haarProb (Matrix.orthogonalGroup (Fin n) ℝ) ↔
      ∀ (k : ℕ) (hk : k < n)
        (F : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞), Measurable F →
        ∫⁻ g, F (fun i => frameVector g (i.castLE hk.le), frameVector g ⟨k, hk⟩) ∂μ =
          ∫⁻ g, ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range fun i : Fin k =>
              frameVector g (i.castLE hk.le)))ᗮ) 1,
            F (fun i => frameVector g (i.castLE hk.le), (v : EuclideanSpace ℝ (Fin n)))
              ∂uniformSphereMeasure _ ∂μ) :=
  ⟨fun g i => Matrix.UnitaryGroup.toLinearIsometryEquiv_single g i, isStepwiseUniform_iff.symm⟩

/-- **The choice of a random element of `SO(n)`** (p. 339). For a random rotation `g ∈ SO(n)` with
the columns `a₁, …, a_n` and for `k ≤ n - 2` the vector `a_{k+1}`, given `a₁, …, a_k`, is uniformly
distributed on the unit sphere of the orthogonal complement of `a₁, …, a_k`. The last vector `a_n`
is determined by the others. -/
theorem page_339_stepwise_special (k : ℕ) (hk : k + 2 ≤ n)
    {F : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hF : Measurable F) :
    let a : Matrix.specialOrthogonalGroup (Fin n) ℝ → Fin n → EuclideanSpace ℝ (Fin n) :=
      fun g i => specialOrthogonalAction n g (EuclideanSpace.single i 1)
    ∫⁻ g, F (fun i => a g (i.castLE (by omega)), a g ⟨k, by omega⟩)
        ∂haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ) =
      ∫⁻ g, ∫⁻ v : sphere (0 : (Submodule.span ℝ (Set.range fun i : Fin k =>
          a g (i.castLE (by omega))))ᗮ) 1,
        F (fun i => a g (i.castLE (by omega)), (v : EuclideanSpace ℝ (Fin n)))
          ∂uniformSphereMeasure _ ∂haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  intro a
  refine lintegral_specialOrthogonalGroup_step
    (a := fun i : Fin k => EuclideanSpace.single (i.castLE (by omega)) 1)
    (u := EuclideanSpace.single ⟨k, by omega⟩ 1) ?_ (by simp) (fun i => ?_) hF
  · have h1 := (Submodule.span ℝ (Set.range fun i : Fin k =>
      (EuclideanSpace.single (i.castLE (by omega)) 1 :
        EuclideanSpace ℝ (Fin n)))).finrank_add_finrank_orthogonal
    have h2 := finrank_range_le_card (R := ℝ) fun i : Fin k =>
      (EuclideanSpace.single (i.castLE (by omega)) 1 : EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin] at h1
    rw [Fintype.card_fin, Set.finrank] at h2
    omega
  · have h : i.castLE (by omega : k ≤ n) ≠ ⟨k, by omega⟩ := fun h =>
      i.2.ne (congrArg Fin.val h)
    simp [EuclideanSpace.inner_single_left, h]

/-- The two inequalities of Lemma 14.3.1 in the form in which they are used. -/
private theorem half_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) :
    1 / 2 ≤ P.real {x | f x ≤ med P f} ∧ 1 / 2 ≤ P.real {x | med P f ≤ f x} := by
  obtain ⟨h1, h2⟩ := lemma_14_3_1 P hf
  have h3 := measureReal_compl (μ := P) (measurableSet_lt hf (measurable_const (a := med P f)))
  have h4 := measureReal_compl (μ := P) (measurableSet_lt (measurable_const (a := med P f)) hf)
  rw [probReal_univ] at h3 h4
  have h5 : {x | f x < med P f}ᶜ = {x | med P f ≤ f x} := by ext x; simp
  have h6 : {x | med P f < f x}ᶜ = {x | f x ≤ med P f} := by ext x; simp
  rw [h5] at h3
  rw [h6] at h4
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 14.3.4** (p. 339). Let `f` be a function on `S^(n-1)`, `n ≥ 1`, with the Lipschitz
constant `1`, and let `0 < δ ≤ 1`. There is a linear subspace `L` of dimension at least
`δ² n / (16 log (20 / δ)) - 1` such that `|f - med(f)| ≤ δ` on `S^(n-1) ∩ L`. -/
theorem proposition_14_3_4 (hn : 1 ≤ n) {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : LipschitzWith 1 f) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      δ ^ 2 * n / (16 * Real.log (20 / δ)) - 1 ≤ finrank ℝ L ∧
        ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u : EuclideanSpace ℝ (Fin n)) ∈ L →
          |f u - med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f| ≤ δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := half_le (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    hf.continuous.measurable
  have h3 := exists_submodule_abs_sub_le hf h1 h2 hδ hδ1
  rwa [finrank_euclideanSpace_fin] at h3

end LecturesOnDiscreteGeometry

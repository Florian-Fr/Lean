module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Basic.Sign.Basic

/-!
# Two-hyperplane equipartitions

The four open regions are indexed by the two nonzero signs. Measures are
probability measures; no abstract Gaussian or equipartition predicate is assumed.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`): the equipartitions of
its Section 1.
-/

@[expose] public section

noncomputable section

namespace TopComb.MassPartition

open MeasureTheory ProbabilityTheory

/-- `E d` is Euclidean space `ℝ^d`; the notation is scoped to `TopComb.MassPartition`. -/
scoped notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The four open regions determined by the equations `⟪u,x⟫ = a` and `⟪v,x⟫ = b`
all have probability one quarter. Nonzero normals follow from this condition. -/
def IsEquipartition {d : ℕ} (μ : Measure (E d))
    (u : E d) (a : ℝ) (v : E d) (b : ℝ) : Prop :=
  ∀ s t : SignType, s ≠ 0 → t ≠ 0 →
    μ {x | 0 < (s : ℝ) * (inner ℝ u x - a) ∧
      0 < (t : ℝ) * (inner ℝ v x - b)} = 1 / 4

/-- A single pair of affine hyperplanes equipartitions every measure in a family. -/
def CommonEquipartition {m d : ℕ} (μ : Fin m → Measure (E d)) : Prop :=
  ∃ u a v b, ∀ i, IsEquipartition (μ i) u a v b

/-- Every family of `m` absolutely continuous probability measures in dimension `d`
has a common two-hyperplane equipartition. -/
def EquipartProp (m d : ℕ) : Prop :=
  ∀ μ : Fin m → Measure (E d),
    (∀ i, IsProbabilityMeasure (μ i) ∧ μ i ≪ volume) → CommonEquipartition μ

/-- The corresponding universal property restricted to nondegenerate Gaussians. -/
def GaussEquipartProp (m d : ℕ) : Prop :=
  ∀ c : Fin m → E d, ∀ S : Fin m → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (S i).PosDef) →
      CommonEquipartition (fun i => multivariateGaussian (c i) (S i))

end TopComb.MassPartition

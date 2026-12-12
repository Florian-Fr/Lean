module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

noncomputable section
namespace Youden
open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The joint law of independent standard Gaussian points. -/
def gaussPts (n d : ℕ) : Measure (Fin n → Pt d) := Measure.pi fun _ => stdGaussian (Pt d)

/-- The joint law of the one-dimensional Gaussian observations. -/
def gaussSamples (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- Indices of observations strictly above the sample mean. -/
def above {n : ℕ} (z : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => (∑ j, z j) / n < z i

def youden (n k : ℕ) : ℝ≥0∞ := gaussSamples n {z | (above z).card = k}

def IsRadonPartition {n d : ℕ} (x : Fin n → Pt d) (A : Finset (Fin n)) : Prop :=
  (convexHull ℝ (x '' (A : Set (Fin n))) ∩ convexHull ℝ (x '' (Aᶜ : Finset (Fin n)))).Nonempty

def smallSideEq (d k : ℕ) : Set (Fin (d+2) → Pt d) :=
  {x | ∃ A, IsRadonPartition x A ∧ min A.card (d+2-A.card) = k}

def ConvexPosition {n d : ℕ} (x : Fin n → Pt d) : Prop :=
  ∀ i, x i ∉ convexHull ℝ (x '' {j | j ≠ i})

end Youden

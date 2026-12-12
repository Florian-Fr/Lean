module

public import Youden.Defs
public import TauCeti.Probability.Distributions.Dirichlet.Basic

/-! # The uniform simplex in the one-positive Gaussian cone -/

@[expose] public section

noncomputable section
namespace Youden

open MeasureTheory TauCeti.Probability

/-- The uniform law on the simplex with `d+1` barycentric coordinates. -/
def simplexProb (d : ℕ) : Measure (Pt (d+1)) :=
  dirichletMeasure (fun _ : Fin (d+1) => 1)

instance (d : ℕ) : IsProbabilityMeasure (simplexProb d) :=
  isProbabilityMeasure_dirichletMeasure (fun _ => zero_lt_one)

/-- Sum of the squared barycentric coordinates. -/
def simplexSquareSum {n : ℕ} (x : Pt n) : ℝ := ∑ i, x i ^ 2

theorem simplexSquareSum_nonneg {n : ℕ} (x : Pt n) : 0 ≤ simplexSquareSum x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The shape factor after radial integration in the positive orthant. -/
def simplexExpectation (d : ℕ) : ℝ :=
  ∫ x, (1 + simplexSquareSum x) ^ (-((d : ℝ) + 1) / 2) ∂simplexProb d

/-- The shape factor with an arbitrary nonnegative scaling of the squared
simplex length. This allows the cutoff parameter to remain fixed as the
number of coordinates grows. -/
def simplexKernelExpectation (c : ℝ) (d : ℕ) : ℝ :=
  ∫ x, (1 + c * simplexSquareSum x) ^ (-((d : ℝ) + 1) / 2) ∂simplexProb d

@[simp] theorem simplexKernelExpectation_one (d : ℕ) : simplexKernelExpectation 1 d = simplexExpectation d := by
  simp only [simplexKernelExpectation, simplexExpectation, one_mul]

end Youden

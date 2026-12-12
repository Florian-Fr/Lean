module

public import Youden.OrthogonalSampling
public import Youden.Compression

/-! # Coupled Gaussian families in complementary dimensions -/

@[expose] public section

noncomputable section
namespace Youden
open MeasureTheory

/-- Two families comprising `p` and `q` independent standard Gaussian vectors in dimension
`p+q` can be sampled jointly so that they span orthogonal complementary subspaces almost surely.
The statement includes an empty family and the zero-dimensional ambient space. -/
theorem exists_orthogonal_gaussian_coupling (p q : ℕ) :
    ∃ π : Measure ((Fin p → Pt (p+q)) × (Fin q → Pt (p+q))), IsProbabilityMeasure π ∧
      π.map Prod.fst = gaussPts p (p+q) ∧ π.map Prod.snd = gaussPts q (p+q) ∧
      ∀ᵐ z ∂π, (∀ i j, inner ℝ (z.1 i) (z.2 j) = 0) ∧
        LinearIndependent ℝ z.1 ∧ LinearIndependent ℝ z.2 := by
  obtain ⟨L, R, hL, hR, hLR⟩ := exists_measurable_compressions p q
  exact orthogonal_coupling_of_compressions p q L R hL hR hLR

end Youden

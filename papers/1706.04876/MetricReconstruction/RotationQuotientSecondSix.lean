module

public import MetricReconstruction.RotationQuotientSecondStable
public import MetricReconstruction.RotationQuotientSecondSplit

import MetricReconstruction.RotationQuotientSecondVanishingCriterion

public section

/-!
# Second homology of the six-sphere simplex rotation quotient

The general central extension splitting theorem applies to the binary alternating group
on eight letters and gives the integral second homology computation.
-/

noncomputable section

namespace MetricReconstruction

open AlgebraicTopology CategoryTheory CategoryTheory.Limits CliffordAlgebra RegularFrame TauCeti

/-- Every central extension of the six-sphere binary simplex group with a kernel of
exponent dividing two splits. -/
theorem exists_section_spinSimplexSix_of_central_kernel_pow_two {E : Type} [Group E]
    (p : E →* SpinSimplexGroup 6) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E) (h₂ : ∀ x ∈ p.ker, x ^ 2 = 1) :
    ∃ s : SpinSimplexGroup 6 →* E, p.comp s = MonoidHom.id _ :=
  exists_section_spinSimplex_of_central_kernel_pow_two 6 (by decide) p hp hc h₂

/-- The second integral homology of the six-sphere simplex rotation quotient vanishes. -/
theorem isZero_rotationQuotientSixSecondHomology :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 6))).homology 2) :=
  isZero_rotationQuotientSixSecondHomology_of_split_central_extensions
    exists_section_spinSimplexSix_of_central_kernel_pow_two

end MetricReconstruction

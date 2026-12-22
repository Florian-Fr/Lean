module

public import TopComb.Cohomology.RotationQuotient

/-!
# Chapter III, Section 4: cohomology of the rotation quotient

Lemma (4.6) of T. tom Dieck, *Transformation Groups*, p. 198, for the finite cyclic groups
and the circle. Cohomology is singular cohomology with constant coefficients.
-/

@[expose] public section

noncomputable section

open TopComb

namespace TomDieck

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k) {X : Type} [TopologicalSpace X]

/-- **Lemma (4.6)** for `G = ℤ/m`. If `Hⁱ(X) = 0` for `i > n`, then
`Hⁱ((X × SV)/G) = 0` for `i > n + 1`, where `SV` is the unit circle. -/
theorem lemma_III_4_6_cyclic (m : ℕ) [NeZero m] [MulAction (Multiplicative (ZMod m)) X]
    [ContinuousConstSMul (Multiplicative (ZMod m)) X] (n : ℕ)
    (h : ∀ i, n < i → Subsingleton ((TopCat.of X).singularCohomology (ModuleCat.of k k) k M i))
    (i : ℕ) (hi : n + 1 < i) :
    Subsingleton ((TopCat.of (RotationCircle.Orbit m X)).singularCohomology
      (ModuleCat.of k k) k M i) :=
  RotationCircle.vanishing_orbit m X (ModuleCat.of k k) M n h i hi

/-- **Lemma (4.6)** for `G = S¹`. The upper cohomological bound of `X` also holds on
`(X × S¹)/S¹`. -/
theorem lemma_III_4_6_circle [MulAction Circle X] [ContinuousSMul Circle X] (n : ℕ)
    (h : ∀ i, n < i → Subsingleton ((TopCat.of X).singularCohomology (ModuleCat.of k k) k M i))
    (i : ℕ) (hi : n < i) :
    Subsingleton ((TopCat.of (Quotient (MulAction.orbitRel Circle (X × Circle)))).singularCohomology
      (ModuleCat.of k k) k M i) := by
  have := h i hi
  exact ModuleCat.subsingleton_of_isZero ((ModuleCat.isZero_of_subsingleton
    ((TopCat.of X).singularCohomology (ModuleCat.of k k) k M i)).of_iso
      ((diagonalOrbitHomeomorph Circle X).symm.toHomotopyEquiv.singularCohomologyIso
        (ModuleCat.of k k) k M i))

end TomDieck

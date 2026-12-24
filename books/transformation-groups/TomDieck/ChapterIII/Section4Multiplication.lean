module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RotationPairs

/-!
# Chapter III, Section 4. The bound (4.6) for pairs of spaces

Lemma (4.6) of T. tom Dieck, *Transformation Groups*, III, p. 198, is formulated for spaces. The
statements below are its form for a pair `(X, A)` of a `G`-space and an invariant subset, for
singular cohomology with coefficients in a module `M`. Here `SV` is the unit circle of a complex
one-dimensional representation: for `G = ℤ/m` a generator acts by rotation, and `G = S¹` acts by
translation.
-/

@[expose] public section

noncomputable section

open TopComb TauCeti

namespace TomDieck

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k) {X : Type} [TopologicalSpace X]

/-- **Lemma (4.6)** (p. 198) for `G = ℤ/m` and a pair `(X, A)`: if `Hⁱ(X, A; M) = 0` for `i > n`,
then `Hⁱ((X × SV)/G, (A × SV)/G; M) = 0` for `i > n + 1`. -/
theorem lemma_III_4_6_pair_cyclic (m : ℕ) [NeZero m] [MulAction (Multiplicative (ZMod m)) X]
    [ContinuousConstSMul (Multiplicative (ZMod m)) X]
    (A : SubMulAction (Multiplicative (ZMod m)) X) (n : ℕ)
    (h : ∀ i, n < i → Subsingleton ((TopPair.ofSubset (X := TopCat.of X)
      (A : Set X)).singularCohomology (ModuleCat.of k k) k M i))
    (i : ℕ) (hi : n + 1 < i) :
    Subsingleton ((TopPair.ofSubset (X := TopCat.of (RotationCircle.Orbit m X))
      (orbitPart (RotationCircle m) A)).singularCohomology (ModuleCat.of k k) k M i) :=
  RotationCircle.vanishing_orbit_pair M X m A n h i hi

/-- **Lemma (4.6)** (p. 198) for `G = S¹` and a pair `(X, A)`: if `Hⁱ(X, A; M) = 0` for `i > n`,
then `Hⁱ((X × S¹)/S¹, (A × S¹)/S¹; M) = 0` for `i > n`. -/
theorem lemma_III_4_6_pair_circle [MulAction Circle X] [ContinuousSMul Circle X]
    (A : SubMulAction Circle X) (n : ℕ)
    (h : ∀ i, n < i → Subsingleton ((TopPair.ofSubset (X := TopCat.of X)
      (A : Set X)).singularCohomology (ModuleCat.of k k) k M i))
    (i : ℕ) (hi : n < i) :
    Subsingleton ((TopPair.ofSubset (X := TopCat.of (Quotient (MulAction.orbitRel Circle
      (X × Circle)))) (orbitPart Circle A)).singularCohomology (ModuleCat.of k k) k M i) :=
  vanishing_circle_orbit_pair M X A i (h i hi)

end TomDieck

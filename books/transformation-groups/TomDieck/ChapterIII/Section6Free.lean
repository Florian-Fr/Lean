module

public import TopComb.TransformationGroups.OrbitSpaceContractible.TrivialCoefficients

/-!
# Chapter III, Section 6: equivariant cohomology of relatively free pairs

tom Dieck, *Transformation Groups*, displays III (6.8) and (6.9), p. 220. For a finite group `G`, a
field `K` and a `K[G]`-module `M` let `𝔥*_G(X, A; M)` be the equivariant cellular cohomology of
II (3.3) (`TopComb.RelGCWComplex.cellularCohomology`). For `M = K[G]` it is `H*(X, A)`, and for the
trivial module `M = K` it is `H*(X/G, A/G)`.

**Setting.** `(X, A)` is a relative `G`-complex `(C, D)` in a Hausdorff `G`-space `X`; the orbit
pair is the pair of the images of `C` and `D` in the orbit space. The right-hand sides are relative
singular cohomology with coefficients in `K`. The book assumes that `G` acts freely on `X ∖ A`; this
is not needed for the two isomorphisms.
-/

@[expose] public section

noncomputable section

open TopComb MulAction Set

namespace TomDieck

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (L : RelGCWComplex G C D) (K : Type) [Field K]

/-- **Display (6.8)** (p. 220): `𝔥ⁿ_G(X, A; K[G]) ≅ Hⁿ(X, A)` for the group ring `K[G]`. -/
def display_III_6_8 (n : ℕ) :
    L.cellularCohomology K (Rep.leftRegular K G) n ≃ₗ[K]
      (TopPair.ofInclusion (X := TopCat.of X) L.base_subset).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) n :=
  L.cellularCohomologyLeftRegularEquiv K n

/-- **Display (6.9)** (p. 220): `𝔥ⁿ_G(X, A; K) ≅ Hⁿ(X/G, A/G)` for the trivial module `K`. -/
def display_III_6_9 (n : ℕ) :
    L.cellularCohomology K (Rep.trivial K G K) n ≃ₗ[K]
      (TopPair.ofInclusion (X := TopCat.of (orbitRel.Quotient G X))
        (image_mono (f := Quotient.mk (orbitRel G X)) L.base_subset)).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) n :=
  have : T2Space (orbitRel.Quotient G X) := Cech.t2Space_orbitRel_quotient_of_finite
  L.cellularCohomologyTrivialEquiv K n

end TomDieck

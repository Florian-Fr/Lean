module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The cohomology in degree zero of a path-connected space

For a path-connected space `X`, a commutative ring `k` and a `k`-module `M` the Kronecker map and
the augmentation `H₀(X; k) ≅ k` give `H⁰(X; M) ≅ M` (`TopComb.cohomologyZeroEquiv`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

universe w

namespace TopComb

/-- **`H⁰(X; M) ≅ M` for a path-connected space `X`** and every coefficient module `M`: a class is
sent to its value on the class of a point. -/
def cohomologyZeroEquiv {k : Type w} [CommRing k] (X : TopCat.{w}) [PathConnectedSpace X]
    (M : ModuleCat.{w} k) : X.singularCohomology (ModuleCat.of k k) k M 0 ≃ₗ[k] M :=
  (LinearEquiv.ofBijective (X.singularKronecker (R := ModuleCat.of k k) (M := M) k 0)
    (X.singularKronecker_bijective_of_projective_homology_lt M 0
      fun _ h ↦ absurd h (Nat.not_lt_zero _))) ≪≫ₗ
    Linear.homCongr k (asIso (X.singularHomology₀ε (ModuleCat.of k k))) (Iso.refl M) ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf k k M

end TopComb

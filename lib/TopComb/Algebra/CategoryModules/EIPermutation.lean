module

public import TopComb.Algebra.CategoryModules.EIRestrictionResidual

/-!
# Equivariant matrices between permutation modules

An equivariant matrix has finitely supported columns. Simultaneous translation
of the input and output indices preserves every coefficient.
-/

@[expose] public section

universe u

namespace TopComb.PermutationLift

/-- Equivariance in the canonical bases of two permutation modules. -/
def Equivariant (G : Type u) [Group G] {A X Y : Type u} [CommRing A]
    [MulAction G X] [MulAction G Y] (U : X → Y →₀ A) : Prop :=
  ∀ (g : G) x y, U (g • x) (g • y) = U x y

end TopComb.PermutationLift

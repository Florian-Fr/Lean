module

public import TopComb.EulerCharacteristic.FiniteComplexes
public import TopComb.EulerCharacteristic.SingularComparison

@[expose] public section

/-!
# Products with a space with trivial action in `U'(G)`

For a compact `G`-ENR `X` and a compact Euclidean neighbourhood retract `A` with trivial action,
`u'(X × A) = χ(A) u'(X)` (`EulerClassGroup.of_prod_trivial`). In particular `u'(X × A) = -u'(X)` if
`χ(A) = -1` (T. tom Dieck, *Transformation Groups*, Chapter IV, p. 230). The spaces are in the
lowest universe, since the proof uses the comparison with singular cohomology.
-/

noncomputable section

open Set Topology

namespace TopComb

open Cech

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- `χ((X × A)^K/NK) = χ(X^K/NK) χ(A)` for a compact Euclidean neighbourhood retract `A` with
trivial action. -/
theorem fixedOrbitEulerChar_prod_trivial (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X A : Type} [TopologicalSpace X] [TopologicalSpace A] [MulAction G X] [MulAction G A]
    (h : IsGENR G X) [CompactSpace X] (hA : IsENR A) [CompactSpace A]
    (htriv : ∀ (g : G) (a : A), g • a = a) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K (X × A) = fixedOrbitEulerChar K X * eulerChar A ∅ := by
  have := h.continuousSMul
  obtain ⟨h₁, _⟩ := h.isENR_fixedOrbitSpace hG hK
  exact (eulerChar_eq_of_homeomorph (fixedOrbitSpaceProdHomeomorph K htriv)
    (B := ∅) preimage_empty).trans (h₁.eulerChar_prod hA)

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Products with trivial `G`-spaces in `U'(G)`**: `u'(X × A) = χ(A) u'(X)` for a compact
Euclidean neighbourhood retract `A` with trivial action. -/
theorem EulerClassGroup.of_prod_trivial (X : CompactGENR G) {A : Type} [TopologicalSpace A]
    [CompactSpace A] (hA : IsENR A) :
    of (X.prod hG.out (CompactGENR.trivial hG.out A hA)) = eulerChar A ∅ • of X := by
  let _ : MulAction G A :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine ext_eulerHom fun K hK => ?_
  rw [map_zsmul, smul_eq_mul, mul_comm]
  exact fixedOrbitEulerChar_prod_trivial hG.out X.isGENR hA (fun _ _ => rfl) hK

end TopComb

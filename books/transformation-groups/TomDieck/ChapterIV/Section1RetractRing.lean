module

public import TopComb.EulerCharacteristicBundles.RetractRing
public import Mathlib.Algebra.Ring.Ext

/-!
# Chapter IV, Section 1: the ring `U'(G)` of compact `G`-ENRs

T. tom Dieck, *Transformation Groups*, IV (1.13) and (1.14), p. 231, for a compact Lie group `G` and
arbitrary compact `G`-ENRs as representatives.

* `U'(G)` is `TopComb.EulerClassGroup G`, with the class `u'(X) = EulerClassGroup.of X` of a compact
  `G`-ENR `X : TopComb.CompactGENR G`; `X.prod _ Y` is the cartesian product.
* The ring structure of `U'(G)` is the instance `CommRing (EulerClassGroup G)`. By
  `complexes_surjective` the group `U''(G)` of classes of finite `G`-complexes is identified with
  `U'(G)`, and `proposition_IV_1_13_complexes` identifies the products.
-/

@[expose] public section

open TopComb TopologicalSpace

namespace TomDieck

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Proposition (1.13)** (p. 231), the compatibility with the equivalence relation: for arbitrary
compact `G`-ENRs, if `u'(X) = u'(X')` and `u'(Y) = u'(Y')`, then `u'(X × Y) = u'(X' × Y')`. -/
theorem proposition_IV_1_13_welldefined {X X' Y Y' : CompactGENR G}
    (h : EulerClassGroup.of X = EulerClassGroup.of X')
    (h' : EulerClassGroup.of Y = EulerClassGroup.of Y') :
    EulerClassGroup.of (X.prod hG.out Y) = EulerClassGroup.of (X'.prod hG.out Y') :=
  EulerClassGroup.of_prod_congr_of h h'

/-- **Proposition (1.13)** (p. 231). The cartesian product of representatives induces a
multiplication on `U'(G)` which makes it a commutative ring: there is exactly one commutative ring
structure on `U'(G)` with `u'(X) + u'(Y) = u'(X ⊔ Y)` and `u'(X) u'(Y) = u'(X × Y)` for all
compact `G`-ENRs `X`, `Y`. Its unit is the class of a point. -/
theorem proposition_IV_1_13_ring :
    (∃! R : CommRing (EulerClassGroup G), ∀ X Y : CompactGENR G,
      R.add (EulerClassGroup.of X) (EulerClassGroup.of Y) =
        EulerClassGroup.of (X.sum hG.out Y) ∧
      R.mul (EulerClassGroup.of X) (EulerClassGroup.of Y) =
        EulerClassGroup.of (X.prod hG.out Y)) ∧
    (∀ X Y : CompactGENR G, EulerClassGroup.of X * EulerClassGroup.of Y =
      EulerClassGroup.of (X.prod hG.out Y)) ∧
    (1 : EulerClassGroup G) = EulerClassGroup.of EulerClassGroup.point := by
  refine ⟨⟨inferInstance, fun X Y => ⟨EulerClassGroup.of_add_of X Y, rfl⟩, fun R hR => ?_⟩,
    EulerClassGroup.of_mul_of, rfl⟩
  refine CommRing.ext (funext₂ fun x y => ?_) (funext₂ fun x y => ?_)
  · obtain ⟨X, rfl⟩ := EulerClassGroup.of_surjective x
    obtain ⟨Y, rfl⟩ := EulerClassGroup.of_surjective y
    exact (hR X Y).1.trans (EulerClassGroup.of_add_of X Y).symm
  · obtain ⟨X, rfl⟩ := EulerClassGroup.of_surjective x
    obtain ⟨Y, rfl⟩ := EulerClassGroup.of_surjective y
    exact (hR X Y).2

/-- **Proposition (1.13)** (p. 231), the multiplication on `U''(G)`: for finite `G`-complexes the
product of the classes is the class of the product, and the multiplication of `U'(G)` is the
biadditive map determined by the finite `G`-complexes. -/
theorem proposition_IV_1_13_complexes [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G] :
    (∀ X Y : FiniteGComplex G, EulerClassGroup.ofComplex X * EulerClassGroup.ofComplex Y =
      EulerClassGroup.of ((CompactGENR.ofFiniteGComplex hG.out X).prod hG.out
        (.ofFiniteGComplex hG.out Y))) ∧
    ∀ x y : EulerClassGroup G, EulerClassGroup.mulHom G x y = x * y :=
  ⟨fun _ _ => rfl, EulerClassGroup.mulHom_eq_mul⟩

/-- **Proposition (1.13)** (p. 231), the isomorphism of rings `ι`, for finite groups `G`, where
`U(G)` has the ring structure of (1.10): `ι : U'(G) → U(G)` with `ι(u''(Y)) = u(Y⁺)` for finite
`G`-complexes `Y` is an isomorphism of rings. -/
theorem proposition_IV_1_13_iota {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    ∃ ι : EulerClassGroup G ≃+* UniversalAdditiveGroup G, ∀ Y : FiniteGComplex G,
      ι (EulerClassGroup.ofComplex Y) = UniversalAdditiveGroup.of G Y.plus :=
  ⟨{ EulerClassGroup.universalEquiv G with
      map_mul' := fun x y => by
        rw [← EulerClassGroup.mulHom_eq_mul]
        exact EulerClassGroup.universalEquiv_mulHom x y },
    EulerClassGroup.universalEquiv_ofComplex⟩

/-- **Proposition (1.14)** (p. 231). Suppose `NH/H` is not finite. Then `[G/H]` is a nilpotent
element of the ring `U'(G)`. -/
theorem proposition_IV_1_14_nilpotent {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hinf : ¬ Finite (NormalizerQuotient H)) :
    IsNilpotent (EulerClassGroup.of (.orbit hG.out H hH)) :=
  EulerClassGroup.isNilpotent_orbit hH (not_finite_iff_infinite.1 hinf)

/-- **Proposition (1.14)** (p. 231), with a common exponent: there is a number `N`, depending only
on `G`, with `[G/H]ᵏ = 0` for all `k > N` and all closed subgroups `H` with `NH/H` not finite. -/
theorem proposition_IV_1_14_exponent :
    ∃ N : ℕ, ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)), ¬ Finite (NormalizerQuotient H) →
      ∀ k, N < k → EulerClassGroup.of (.orbit hG.out H hH) ^ k = 0 := by
  obtain ⟨N, hN⟩ := EulerClassGroup.exists_forall_orbit_pow_eq_zero (G := G)
  exact ⟨N, fun H hH h k hk => hN H hH (not_finite_iff_infinite.1 h) k hk⟩

end TomDieck

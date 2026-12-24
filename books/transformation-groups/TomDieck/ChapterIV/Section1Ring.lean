module

public import TopComb.AdditiveInvariant.GComplex.SmashRing

/-!
# Chapter IV, Sections 1 and 2: the ring `U(G)` and the Burnside ring (finite groups)

T. tom Dieck, *Transformation Groups*, IV (1.10), (1.11), pp. 229–230, and (2.3), (2.4), p. 241, for
a finite group `G`.

* The smash product `X ∧ Y = (X × Y)/(X ∨ Y)` of pointed finite `G`-complexes is
  `TopComb.PointedFiniteGComplex.smash`; `X × Y` has the product cells, with the diagonal action.
* The ring structure on `U(G) = TopComb.UniversalAdditiveGroup G` is the instance
  `CommRing (UniversalAdditiveGroup G)` of `TopComb/AdditiveInvariant/GComplex/SmashRing.lean`.
* `A(G)` is the Burnside ring `TopComb.BurnsideRing G` of finite `G`-sets, with the marks
  `φ_H = BurnsideRing.mark H`, which are jointly injective; `X^H` is
  `TopComb.fixedSubMulAction H X`. In the book `A(G)` consists of the classes of spaces `X` under
  the equality of all `χ(X^H)`, and `φ_H[X] = χ(X^H)`; by the remark after (2.2) this agrees for
  finite `G` with the ring of finite `G`-sets.
-/

@[expose] public section

open TopComb

namespace TomDieck

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- **IV(1.10), Proposition** (pp. 229–230) for finite `G`: `(X, Y) ↦ X ∧ Y` induces a product on
`U(G)` which makes `U(G)` a commutative ring with unit. One has `u(X) u(Y) = u(X ∧ Y)`, the unit is
the class of `S⁰ = (G/G)⁺`, and the product is the only biadditive map with the first property. -/
theorem proposition_IV_1_10 :
    (∀ X Y : PointedFiniteGComplex G,
      UniversalAdditiveGroup.of G X * UniversalAdditiveGroup.of G Y =
        UniversalAdditiveGroup.of G (X.smash Y)) ∧
    (1 : UniversalAdditiveGroup G) = UniversalAdditiveGroup.of G
      (FiniteGComplex.orbit (⊤ : Subgroup G) (isClosed_discrete _)).plus ∧
    ∀ μ : UniversalAdditiveGroup G →+ UniversalAdditiveGroup G →+ UniversalAdditiveGroup G,
      (∀ X Y : PointedFiniteGComplex G, μ (UniversalAdditiveGroup.of G X)
        (UniversalAdditiveGroup.of G Y) = UniversalAdditiveGroup.of G (X.smash Y)) →
      ∀ x y, μ x y = x * y :=
  ⟨UniversalAdditiveGroup.of_mul_of, UniversalAdditiveGroup.one_eq, UniversalAdditiveGroup.eq_mul⟩

/-- **IV(1.11), Remark** (p. 230): the maps `χ_H` are in general not ring homomorphisms. For a
nontrivial finite group, `H = 1` and `x = u(G/1⁺)` one has `χ_1(x x) ≠ χ_1(x) χ_1(x)`. -/
theorem remark_IV_1_11 [Nontrivial G] :
    ∃ x : UniversalAdditiveGroup G,
      orbitEulerHom (isClosed_discrete ((⊥ : Subgroup G) : Set G)) (x * x) ≠
        orbitEulerHom (isClosed_discrete ((⊥ : Subgroup G) : Set G)) x *
          orbitEulerHom (isClosed_discrete ((⊥ : Subgroup G) : Set G)) x := by
  obtain ⟨h1, h2⟩ := UniversalAdditiveGroup.orbitEulerHom_bot_sq (G := G)
  refine ⟨UniversalAdditiveGroup.of G
    (FiniteGComplex.orbit (⊥ : Subgroup G) (isClosed_discrete _)).plus, ?_⟩
  rw [h2, h1, one_mul]
  exact_mod_cast (Finite.one_lt_card (α := G)).ne'

/-- **IV(2.3)** (p. 241) for finite `G`: the canonical map `ν : U(G) → A(G)` is a surjective ring
homomorphism. It is the identity on representatives, `u(X⁺) ↦ [X]`: one has
`φ_H(ν(u(X⁺))) = χ(X^H)` for all subgroups `H` and all finite `G`-complexes `X`, and
`ν(u(G/H⁺)) = [G/H]`. For a pointed complex `X`, `φ_H(ν(u(X))) = χ(X^H) - 1`. -/
theorem display_IV_2_3 :
    ∃ ν : UniversalAdditiveGroup G →+* BurnsideRing G, Function.Surjective ν ∧
      (∀ (H : Subgroup G) (X : FiniteGComplex G),
        ∃ _ : TauCeti.FiniteCWType (fixedSubMulAction H X.space),
          BurnsideRing.mark H (ν (UniversalAdditiveGroup.of G X.plus)) =
            TauCeti.eulerChar (fixedSubMulAction H X.space)) ∧
      (∀ H : Subgroup G, ν (UniversalAdditiveGroup.of G
        (FiniteGComplex.orbit H (isClosed_discrete _)).plus) = BurnsideRing.classOf (G ⧸ H)) ∧
      ∀ (H : Subgroup G) (X : PointedFiniteGComplex G),
        ∃ _ : TauCeti.FiniteCWType (fixedSubMulAction H X.space),
          BurnsideRing.mark H (ν (UniversalAdditiveGroup.of G X)) =
            TauCeti.eulerChar (fixedSubMulAction H X.space) - 1 := by
  refine ⟨(UniversalAdditiveGroup.burnsideRingEquiv G).toRingHom,
    (UniversalAdditiveGroup.burnsideRingEquiv G).surjective, fun H X ↦ ?_,
    UniversalAdditiveGroup.burnsideEquiv_orbit, fun H X ↦ ?_⟩
  · obtain ⟨h, hX⟩ := X.finiteCWType_fixed_and_eulerChar H
    refine ⟨h, ?_⟩
    rw [hX, ← X.cellSum_plus, ← UniversalAdditiveGroup.burnsideEquiv_of]
    rfl
  · have h := UniversalAdditiveGroup.finiteCWType_fixed H X
    exact ⟨h, UniversalAdditiveGroup.mark_burnsideEquiv_of H X⟩

/-- **IV(2.4), Proposition** (p. 241) for finite `G`: the homomorphism `ν` of (2.3) is an
isomorphism. It is determined by `φ_H(ν(u(X⁺))) = χ(X^H)`. -/
theorem proposition_IV_2_4 (ν : UniversalAdditiveGroup G →+* BurnsideRing G)
    (hν : ∀ (H : Subgroup G) (X : FiniteGComplex G)
      [TauCeti.FiniteCWType (fixedSubMulAction H X.space)],
        BurnsideRing.mark H (ν (UniversalAdditiveGroup.of G X.plus)) =
          TauCeti.eulerChar (fixedSubMulAction H X.space)) :
    Function.Bijective ν := by
  have h : ν.toAddMonoidHom = (UniversalAdditiveGroup.burnsideEquiv G).toAddMonoidHom := by
    refine UniversalAdditiveGroup.hom_ext_orbit fun K hK ↦ BurnsideRing.ext_mark fun H ↦ ?_
    let X := FiniteGComplex.orbit K hK
    obtain ⟨_, hX⟩ := X.finiteCWType_fixed_and_eulerChar H
    refine (hν H X).trans ?_
    rw [hX, ← X.cellSum_plus, ← UniversalAdditiveGroup.burnsideEquiv_of]
    rfl
  have h' : ⇑ν = UniversalAdditiveGroup.burnsideEquiv G := congrArg DFunLike.coe h
  exact h' ▸ (UniversalAdditiveGroup.burnsideEquiv G).bijective

end TomDieck

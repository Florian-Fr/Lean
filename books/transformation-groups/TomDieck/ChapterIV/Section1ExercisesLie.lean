module

public import TomDieck.ChapterIV.Section1ExercisesMore
public import TopComb.AdditiveInvariant.PointedClassesLie.FixedInduced
public import TopComb.AdditiveInvariant.PointedClassesLie.SmashProducts

/-!
# Chapter IV, Section 1: Exercises 7 and 8 for the category `𝔄_G`, compact Lie groups

T. tom Dieck, *Transformation Groups*, IV (1.34), the product of Exercise 7 and Exercise 8,
pp. 239-240, for the category `𝔄_G` of a compact Lie group `G`. The statements for finite groups are
in `Section1ExercisesMore`, the general statements in `Section1Exercises`.

* `𝔄_G` is `TopComb.PointedGSpace.IsFiniteTypeGComplex`: the pointed `G`-complexes `X` which are
  finite-dimensional, have finitely many orbit types apart from the base point, and for which all
  groups `H_n(X^H; ℤ)`, `H` a closed subgroup of `G`, are finitely generated.
* `𝔄_G(H)` is `TopComb.PointedGSpace.ofType IsFiniteTypeGComplex (H)`, the class of the objects of
  `𝔄_G` all of whose points outside the base point have the orbit type `(H)`.
* `ρ_H(X) = GX^H/GX^{>H}` is `(TopComb.PointedGSpace.orbitPart (H)).obj X`.
* `X ∧ Y` is `TopComb.PointedGSpace.deltaSmash X Y`, the smash product in the category of
  delta-generated spaces, as in the statements for finite groups. For a group of positive dimension
  the product of two orbits has no given cell structure, so `X ∧ Y` has none either. It has the
  pointed `G`-homotopy type of an object of `𝔄_G`, and `k(X ∧ Y)` is the class of this object.
* A compact Lie group is a compact topological group with
  `TopologicalGroup.IsFiniteDimRealLieGroup G`; finite discrete groups are included.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Limits MulAction TopComb TopComb.PointedGSpace DirectSum

namespace TomDieck

universe w

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-! ### Exercise 7: the product -/

/-- **IV(1.34), Exercise 7** (p. 239), the product for `𝔄_G`, `G` a compact Lie group: `𝔄_G`
contains `S⁰`, for `X` and `Y` in `𝔄_G` there is an object `Z` of `𝔄_G` of the pointed `G`-homotopy
type of `X ∧ Y`, and `(k(X), k(Y)) ↦ k(Z)` is a well-defined product on `K(𝔄_G)`, independent of
the choice of `Z`, which turns `K(𝔄_G)` into a commutative ring with unit `k(S⁰)`. -/
theorem exercise_IV_1_34_7_finite_type_ring_lie :
    ∃ (h₀ : IsFiniteTypeGComplex (sphereZero.{0} G))
      (_ : ∀ {X Y : PointedGSpace.{0} G}, IsFiniteTypeGComplex X → IsFiniteTypeGComplex Y →
        ∃ Z, IsFiniteTypeGComplex Z ∧ HomotopyEquivalent Z (deltaSmash X Y))
      (R : CommRing (ConeGroup (IsFiniteTypeGComplex (G := G)))),
      R.toAddCommGroup = inferInstanceAs (AddCommGroup (ConeGroup _)) ∧
      R.one = (ConeGroup.univ _).k ⟨_, h₀⟩ ∧
      ∀ X Y Z : ObjectProperty.FullSubcategory (IsFiniteTypeGComplex (G := G)),
        HomotopyEquivalent Z.obj (deltaSmash X.obj Y.obj) →
          R.mul ((ConeGroup.univ _).k X) ((ConeGroup.univ _).k Y) = (ConeGroup.univ _).k Z :=
  ⟨isFiniteTypeGComplex_sphereZero_of_topologicalGroup G,
    fun hX hY => (hX.isFiniteTypeGSpace_deltaSmash hG hY).2.imp fun _ h => ⟨h.1, h.2.symm⟩,
    ConeGroup.finiteTypeCommRing hG, rfl, ConeGroup.finiteTypeCommRing_one hG,
    ConeGroup.finiteTypeCommRing_mul hG⟩

/-! ### Exercise 8 -/

open scoped Classical in
/-- **IV(1.34), Exercise 8** (p. 240) for `𝔄_G`, `G` a compact Lie group: `ρ_H : X ↦ GX^H/GX^{>H}`
maps `𝔄_G` to `𝔄_G(H)`, and `(⨁ K(𝔄_G(H)), k)` with `k(X) = (k_H(ρ_H(X)) | (H))`, the sum over the
conjugacy classes of closed subgroups, is a universal additive invariant for `𝔄_G`. -/
theorem exercise_IV_1_34_8_finite_type_lie :
    ∃ (h : ∀ (c : ClosedOrbitType G) {X : PointedGSpace.{0} G}, IsFiniteTypeGComplex X →
        ofType (IsFiniteTypeGComplex (G := G)) c.1 ((orbitPart c.1).obj X))
      (K : MappingConeInvariant (IsFiniteTypeGComplex (G := G))
        (⨁ c : ClosedOrbitType G, ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) c.1))),
      (∀ (X : ObjectProperty.FullSubcategory (IsFiniteTypeGComplex (G := G)))
          (c : ClosedOrbitType G),
        K.k X c = (ConeGroup.univ _).k ⟨(orbitPart c.1).obj X.obj, h c X.property⟩) ∧
      ∀ {A : Type w} [AddCommGroup A]
        (J : MappingConeInvariant (IsFiniteTypeGComplex (G := G)) A),
        ∃! φ : (⨁ c : ClosedOrbitType G,
          ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) c.1)) →+ A, ∀ X, φ (K.k X) = J.k X :=
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hC := isOrbitTypeClass_isFiniteTypeGComplex_lie hG
  ⟨fun c _ hX => hC.orbitPart c hX, MappingConeInvariant.total hC,
    MappingConeInvariant.total_k_apply hC, fun J => J.existsUnique_total hC⟩

open scoped Classical in
/-- **IV(1.34), Exercise 8** (p. 240) for `𝔄_G`, `G` a compact Lie group: the inclusions
`𝔄_G(H) ⊆ 𝔄_G` induce an isomorphism `⨁ K(𝔄_G(H)) ≅ K(𝔄_G)`, the sum over the conjugacy classes of
closed subgroups. -/
theorem exercise_IV_1_34_8_finite_type_sum_lie :
    ∃ e : (⨁ c : ClosedOrbitType G, ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) c.1)) ≃+
        ConeGroup (IsFiniteTypeGComplex (G := G)),
      ∀ (c : ClosedOrbitType G)
        (X : (ofType (IsFiniteTypeGComplex (G := G)) c.1).FullSubcategory),
        e (DirectSum.of (fun c : ClosedOrbitType G =>
          ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) c.1)) c ((ConeGroup.univ _).k X)) =
            (ConeGroup.univ _).k ⟨X.obj, X.property.1⟩ :=
  have := hG.isTopologicalGroup
  have := hG.t2Space
  ⟨ConeGroup.orbitTypeEquiv (isOrbitTypeClass_isFiniteTypeGComplex_lie hG), fun c X =>
    (DirectSum.toAddMonoid_of _ c _).trans (ConeGroup.inclusion_univ (fun _ h => h.1) X)⟩

/-- **IV(1.34), Exercise 8** (p. 240) for `𝔄_G`, `G` a compact Lie group and `H` a closed subgroup:
`X ↦ X^H` maps `𝔄_G(H)` to `𝔄_{NH/H}(1)` and induces an isomorphism
`K(𝔄_G(H)) ≅ K(𝔄_{NH/H}(1))`. -/
theorem exercise_IV_1_34_8_finite_type_fixed_points_lie {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    ∃ (h : ∀ {X : PointedGSpace.{0} G}, ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H) X →
        ofType (IsFiniteTypeGComplex (G := NormalizerQuotient H)) (OrbitType.mk ⊥)
          ((fixedFunctor H).obj X))
      (e : ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)) ≃+
        ConeGroup (ofType (IsFiniteTypeGComplex (G := NormalizerQuotient H)) (OrbitType.mk ⊥))),
      ∀ X : (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)).FullSubcategory,
        e ((ConeGroup.univ _).k X) = (ConeGroup.univ _).k ⟨_, h X.property⟩ :=
  have := hG.isTopologicalGroup
  ⟨fun hX => ⟨hX.1.fixed_lie hG hH, orbitTypeOf_fixed hH hX.2⟩,
    ConeGroup.finiteTypeFixedPointsEquivLie hG hH,
    ConeGroup.finiteTypeFixedPointsEquivLie_univ hG hH⟩

end TomDieck

module

public import TomDieck.ChapterIV.Section1Exercises
public import TopComb.AdditiveInvariant.PointedClasses.DeltaHomology
public import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeOrbits
public import TopComb.AdditiveInvariant.PointedClasses.SuspensionClass
public import TopComb.AdditiveInvariant.ProjectiveClasses.ProjectiveRealization

/-!
# Chapter IV, Section 1: the category `𝔄_G` of Exercises 7 and 8, and the remark on p. 240

T. tom Dieck, *Transformation Groups*, IV (1.34), pp. 239–240. The general statements of Exercises 7
and 8 are in `Section1Exercises`; this file has the statements for the category `𝔄_G` which the book
names on p. 240.

* `𝔄_G` is `TopComb.PointedGSpace.IsFiniteTypeGComplex`: the pointed `G`-complexes `X` which are
  finite-dimensional, have finitely many orbit types apart from the base point, and for which all
  groups `H_n(X^H; ℤ)`, `H` a closed subgroup of `G`, are finitely generated.
* The mapping cone of a map which is not cellular need not be a complex. Therefore
  `TopComb.PointedGSpace.IsFiniteTypeGSpace` is the class of the pointed `G`-spaces with the pointed
  `G`-homotopy type of an object of `𝔄_G`. The two classes have the same universal additive
  invariant.
* The smash product `X ∧ Y` is `TopComb.PointedGSpace.deltaSmash X Y`, a quotient of the product in
  the category of delta-generated spaces. With this topology `X ∧ Y` is a `G`-complex for all
  `G`-complexes `X` and `Y`.
* `𝔄_G(H)` is `TopComb.PointedGSpace.ofType IsFiniteTypeGComplex (H)`, and `𝔄_G(1)` is
  `TopComb.IsFreeFiniteTypeGComplex`.
* `K₀(ℤ[G])` is `TopComb.ProjectiveClassGroup ℤ[G]`, the Grothendieck group of the finitely
  generated projective left `ℤ[G]`-modules.

The group `G` is a locally compact topological group in the first part of Exercise 7, a finite group
for the product, for Exercise 8 with the category `𝔄_G`, and for the remark.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Limits MulAction MonoidAlgebra TauCeti TopComb
  TopComb.PointedGSpace DirectSum

namespace TomDieck

universe u w

/-! ### Exercise 7 for `𝔄_G` -/

section FiniteType

variable (G : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- **IV(1.34), Exercise 7** (p. 240): `𝔄_G` is a suitable category. The class of the spaces of the
homotopy type of objects of `𝔄_G` contains the point and the mapping cones of its maps. For a map
`f` between objects of `𝔄_G` there is a homotopic map whose mapping cone is an object of `𝔄_G`. -/
theorem exercise_IV_1_34_7_finite_type [IsTopologicalGroup G] :
    IsConeClass (IsFiniteTypeGSpace (G := G)) ∧
    ∀ {X Y : PointedGSpace.{0} G}, IsFiniteTypeGComplex X → IsFiniteTypeGComplex Y →
      ∀ f : X ⟶ Y, ∃ f' : X ⟶ Y, Homotopic f f' ∧ IsFiniteTypeGComplex (cone f') ∧
        HomotopyEquivalent (cone f) (cone f') :=
  ⟨isConeClass_isFiniteTypeGSpace, fun hX hY f => hX.exists_cone hY f⟩

omit [LocallyCompactSpace G] in
/-- **IV(1.34), Exercise 7** (p. 239) for `𝔄_G`: there is a universal additive invariant
`(K(𝔄_G), k)`, and the inclusion of `𝔄_G` in the class of the spaces of the homotopy type of its
objects induces an isomorphism of the universal groups. -/
theorem exercise_IV_1_34_7_finite_type_universal :
    (∀ {A : Type w} [AddCommGroup A] (K : MappingConeInvariant (IsFiniteTypeGComplex (G := G)) A),
      ∃! φ : ConeGroup (IsFiniteTypeGComplex (G := G)) →+ A,
        ∀ X, φ ((ConeGroup.univ _).k X) = K.k X) ∧
    ∃ e : ConeGroup (IsFiniteTypeGComplex (G := G)) ≃+ ConeGroup (IsFiniteTypeGSpace (G := G)),
      ∀ X : ObjectProperty.FullSubcategory (IsFiniteTypeGComplex (G := G)),
        e ((ConeGroup.univ _).k X) =
          (ConeGroup.univ _).k ⟨X.obj, X.property.isFiniteTypeGSpace⟩ :=
  ⟨fun K => ConeGroup.existsUnique_lift K, ConeGroup.finiteTypeEquiv,
    ConeGroup.finiteTypeEquiv_univ⟩

/-- **IV(1.34), Exercise 7** (p. 240) for `𝔄_G` and the full subcategory `𝔄₁` of the objects `X`
with simply connected fixed point sets: `K(𝔄₁) → K(𝔄_G)` is an isomorphism, and a universal additive
invariant for `𝔄₁` extends to a universal additive invariant for `𝔄_G`. -/
theorem exercise_IV_1_34_7_finite_type_simply_connected :
    (∃ e : ConeGroup (simplyConnectedPart (IsFiniteTypeGComplex (G := G))) ≃+
        ConeGroup (IsFiniteTypeGComplex (G := G)),
      ∀ X : (simplyConnectedPart (IsFiniteTypeGComplex (G := G))).FullSubcategory,
        e ((ConeGroup.univ _).k X) = (ConeGroup.univ _).k ⟨X.obj, X.property.1⟩) ∧
    ∀ {A : Type u} [AddCommGroup A]
      (K : MappingConeInvariant (simplyConnectedPart (IsFiniteTypeGComplex (G := G))) A),
      (∀ {B : Type w} [AddCommGroup B]
        (J : MappingConeInvariant (simplyConnectedPart (IsFiniteTypeGComplex (G := G))) B),
          ∃! φ : A →+ B, ∀ X, φ (K.k X) = J.k X) →
      ∃ K' : MappingConeInvariant (IsFiniteTypeGComplex (G := G)) A,
        (∀ X : (simplyConnectedPart (IsFiniteTypeGComplex (G := G))).FullSubcategory,
          K'.k ⟨X.obj, X.property.1⟩ = K.k X) ∧
        ∀ {B : Type w} [AddCommGroup B]
          (J : MappingConeInvariant (IsFiniteTypeGComplex (G := G)) B),
          ∃! φ : A →+ B, ∀ X, φ (K'.k X) = J.k X :=
  ⟨⟨ConeGroup.simplyConnectedSuspEquiv isSuspensionClass_isFiniteTypeGComplex,
      ConeGroup.simplyConnectedSuspEquiv_univ _⟩,
    fun K hK => ⟨K.extendSusp isSuspensionClass_isFiniteTypeGComplex,
      K.extendSusp_k isSuspensionClass_isFiniteTypeGComplex,
      K.isUniversal_extendSusp isSuspensionClass_isFiniteTypeGComplex hK⟩⟩

omit [LocallyCompactSpace G] in
/-- **IV(1.34), Exercise 7** (p. 239), the product for `𝔄_G`, `G` a finite group: `𝔄_G` contains
`S⁰` and is closed under `∧`, and `(k(X), k(Y)) ↦ k(X ∧ Y)` is a well-defined product on `K(𝔄_G)`
which turns `K(𝔄_G)` into a commutative ring with unit `k(S⁰)`. -/
theorem exercise_IV_1_34_7_finite_type_ring [DiscreteTopology G] [Finite G] :
    ∃ (h₀ : IsFiniteTypeGComplex (sphereZero.{0} G))
      (h₁ : ∀ {X Y : PointedGSpace.{0} G}, IsFiniteTypeGComplex X → IsFiniteTypeGComplex Y →
        IsFiniteTypeGComplex (deltaSmash X Y))
      (R : CommRing (ConeGroup (IsFiniteTypeGComplex (G := G)))),
      R.toAddCommGroup = inferInstanceAs (AddCommGroup (ConeGroup _)) ∧
      R.one = (ConeGroup.univ _).k ⟨_, h₀⟩ ∧
      ∀ X Y : ObjectProperty.FullSubcategory (IsFiniteTypeGComplex (G := G)),
        R.mul ((ConeGroup.univ _).k X) ((ConeGroup.univ _).k Y) =
          (ConeGroup.univ _).k ⟨_, h₁ X.property Y.property⟩ :=
  have h := isDeltaSmashClass_isFiniteTypeGComplex (G := G)
  ⟨h.sphereZero, h.smash, ConeGroup.deltaCommRing h, rfl, rfl, ConeGroup.univ_deltaMul_univ h⟩

end FiniteType

/-! ### Exercise 8 for `𝔄_G` -/

section OrbitTypes

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

open scoped Classical in
/-- **IV(1.34), Exercise 8** (p. 240) for `𝔄_G`, `G` a finite group: `ρ_H : X ↦ GX^H/GX^{>H}` maps
`𝔄_G` to `𝔄_G(H)`, and `(⨁ K(𝔄_G(H)), k)` with `k(X) = (k_H(ρ_H(X)) | (H))` is a universal additive
invariant for `𝔄_G`. -/
theorem exercise_IV_1_34_8_finite_type :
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
  have hC := isOrbitTypeClass_isFiniteTypeGComplex (G := G)
  ⟨fun c _ hX => hC.orbitPart c hX, MappingConeInvariant.total hC,
    MappingConeInvariant.total_k_apply hC, fun J => J.existsUnique_total hC⟩

open scoped Classical in
/-- **IV(1.34), Exercise 8** (p. 240) for `𝔄_G`, `G` a finite group: the inclusions
`𝔄_G(H) ⊆ 𝔄_G` induce an isomorphism `⨁ K(𝔄_G(H)) ≅ K(𝔄_G)`. -/
theorem exercise_IV_1_34_8_finite_type_sum :
    ∃ e : (⨁ c : ClosedOrbitType G, ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) c.1)) ≃+
        ConeGroup (IsFiniteTypeGComplex (G := G)),
      ∀ (c : ClosedOrbitType G)
        (X : (ofType (IsFiniteTypeGComplex (G := G)) c.1).FullSubcategory),
        e (DirectSum.of (fun c : ClosedOrbitType G =>
          ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) c.1)) c ((ConeGroup.univ _).k X)) =
            (ConeGroup.univ _).k ⟨X.obj, X.property.1⟩ :=
  ⟨ConeGroup.orbitTypeEquiv isOrbitTypeClass_isFiniteTypeGComplex, fun c X =>
    (DirectSum.toAddMonoid_of _ c _).trans (ConeGroup.inclusion_univ (fun _ h => h.1) X)⟩

/-- **IV(1.34), Exercise 8** (p. 240) for `𝔄_G`, `G` a finite group: `X ↦ X^H` maps `𝔄_G(H)` to
`𝔄_{NH/H}(1)` and induces an isomorphism `K(𝔄_G(H)) ≅ K(𝔄_{NH/H}(1))`. -/
theorem exercise_IV_1_34_8_finite_type_fixed_points (H : Subgroup G) :
    ∃ (h : ∀ {X : PointedGSpace.{0} G}, ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H) X →
        IsFreeFiniteTypeGComplex (G := NormalizerQuotient H) ((fixedFunctor H).obj X))
      (e : ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)) ≃+
        ConeGroup (IsFreeFiniteTypeGComplex (G := NormalizerQuotient H))),
      ∀ X : (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)).FullSubcategory,
        e ((ConeGroup.univ _).k X) = (ConeGroup.univ _).k ⟨_, h X.property⟩ :=
  ⟨fun hX => ⟨hX.1.fixed H, orbitTypeOf_fixed (isClosed_discrete _) hX.2⟩,
    ConeGroup.finiteTypeFixedPointsEquiv H, ConeGroup.finiteTypeFixedPointsEquiv_univ H⟩

end OrbitTypes

/-- **IV(1.34), Exercise 8** (p. 240) for the pointed finite `G`-complexes, `G` a compact group and
`H` a closed subgroup, if the normalizers have finitely many orbits on the fixed point sets
`(G/K)^L` (which holds for compact Lie groups): if `X` is a finite `G`-complex, then `X^H` is a
finite `NH/H`-complex; if `Y` is a finite `NH/H`-complex, then `G⁺ ∧_{NH} Y` is a finite
`G`-complex; and `X ↦ X^H` induces an isomorphism of the universal groups for the complexes with
orbits of type `G/H` and for the complexes with free orbits. -/
theorem exercise_IV_1_34_8_finite_fixed_points {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    ∃ h : ∀ {X : PointedGSpace.{u} G}, isFiniteGComplex G X →
        isFiniteGComplex (NormalizerQuotient H) ((fixedFunctor H).obj X),
      (∀ {Y : PointedGSpace.{u} (NormalizerQuotient H)}, isFiniteGComplex (NormalizerQuotient H) Y →
        isFiniteGComplex G ((inducedFunctor H).obj Y)) ∧
      ∃ e : ConeGroup (ofType (isFiniteGComplex G) (OrbitType.mk H)) ≃+
          ConeGroup (ofType (isFiniteGComplex (NormalizerQuotient H)) (OrbitType.mk ⊥)),
        ∀ X : (ofType (isFiniteGComplex G) (OrbitType.mk H)).FullSubcategory,
          e ((ConeGroup.univ _).k X) = (ConeGroup.univ _).k
            ⟨_, h X.property.1, orbitTypeOf_fixed hH X.property.2⟩ :=
  ⟨fun hX => isFiniteGComplex_fixed hH hX, fun hY => isFiniteGComplex_induced hH hY,
    ConeGroup.finiteFixedPointsEquiv hH, ConeGroup.finiteFixedPointsEquiv_univ hH⟩

/-! ### The remark on `K₀(ℤ[G])` -/

section Remark

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- **The remark after IV(1.34)** (p. 240), for a finite group `G`: there is a surjective
homomorphism `K(𝔄_G(1)) → K₀(ℤ[G])` with the following values. If a bounded complex `P` of finitely
generated projective `ℤ[G]`-modules has a quasi-isomorphism to the singular chains `S(X, *; ℤ)`,
then the value on `k(X)` is `∑ (-1)ⁿ [Pₙ]`. If the reduced homology of `X` is concentrated in degree
`n` and isomorphic to the finitely generated projective module `P`, then the value is
`(-1)ⁿ [P]`. -/
theorem remark_IV_1_34 :
    ∃ φ : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) →+ ProjectiveClassGroup ℤ[G],
      Function.Surjective φ ∧
      (∀ (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj]
        {P : CochainComplex (finiteProjectiveModules ℤ[G]).FullSubcategory ℤ} {s : Finset ℤ}
        (f : forgetProjective.obj P ⟶ (groupRingComplex G).obj
          (pairActionComplex (GTopPair.spaceAction (⟨X.obj, ptSub X.obj⟩ : GTopPair G)) ℤ)),
        (∀ n ∉ s, IsZero (P.X n)) → QuasiIso f →
          φ ((ConeGroup.univ _).k X) = SplitK0.eulerChar.{0} P s) ∧
      ∀ (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj] (n : ℕ)
        (P : (finiteProjectiveModules ℤ[G]).FullSubcategory),
        (∀ q ≠ n, Subsingleton (reducedHomology X.obj q)) →
        (reducedHomology X.obj n ≃ₗ[ℤ[G]] P.obj) →
          φ ((ConeGroup.univ _).k X) = (-1) ^ n • (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G]) :=
  ⟨ConeGroup.toProjectiveClassGroup, ConeGroup.surjective_toProjectiveClassGroup,
    fun X _ _ _ f hs hf => (ConeGroup.toProjectiveClassGroup_univ X).trans
      (projectiveClass_eq_eulerChar X hs f hf),
    fun X _ n P h e => (ConeGroup.toProjectiveClassGroup_univ X).trans
      (projectiveClass_eq_of_concentrated X n h P e)⟩

/-- **The remark after IV(1.34)** (p. 240), the realization: every finitely generated projective
`ℤ[G]`-module, `G` a finite group, is the only non-zero reduced homology group, in degree `2`, of an
object of `𝔄_G(1)`. -/
theorem remark_IV_1_34_realization (P : Type) [AddCommGroup P] [Module ℤ[G] P]
    [Module.Finite ℤ[G] P] [Module.Projective ℤ[G] P] :
    ∃ (X : PointedGSpace.{0} G) (_ : ContinuousSMul G X), IsFreeFiniteTypeGComplex X ∧
      (∀ q ≠ 2, Subsingleton (reducedHomology X q)) ∧
        Nonempty (reducedHomology X 2 ≃ₗ[ℤ[G]] P) :=
  exists_isFreeFiniteTypeGComplex_of_projective P

end Remark

end TomDieck

module

public import TopComb.Algebra.CategoryModules.Induction
public import TopComb.Algebra.CategoryModules.GroupInduction
public import TopComb.Algebra.CategoryModules.Splitting
public import TopComb.TransformationGroups.OrbitCategories
public import TauCeti.AlgebraicTopology.LocalCoefficient
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Chapter I, Section 11.A: algebra in functor categories

Statements of Section 11.A of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 77–81),
for a commutative ring `R` and small categories `Γ`, `Λ` (in one universe with `R`). A left
`RΓ`-module is a functor `Γ ⥤ ModuleCat R`, a right `RΓ`-module a functor `Γᵒᵖ ⥤ ModuleCat R`;
submodules, kernels, cokernels and exactness are objectwise, and the category is abelian
(`abelian_rightModules`).

* (11.5) `Hom_Γ(M, N)` is the `R`-module `M ⟶ N` of natural transformations.
* (11.6) `M ⊗_Γ N` is `TopComb.CatTensor M N`; an `RΓ`-`RΛ`-bimodule is a functor
  `Γ ⥤ (Λᵒᵖ ⥤ ModuleCat R)` (the book's `[Γ × Λᵒᵖ, R-Mod] = [Γ, [Λᵒᵖ, R-Mod]]`), and
  `A ⊗_Γ B`, `Hom_Λ(B, C)` are `TopComb.CatTensor.bimodule A B`, `TopComb.CatTensor.homModule B C`.
* (11.8), (11.9) `Res_F` and `Ind_F` are `TopComb.restrictionFunctor R F` and
  `TopComb.inductionFunctor R F`.
* (11.10) For a group `G` the one-object category is `AsSmall (SingleObj G)`, with objects
  lifted to the universe of the morphisms. The left action associated to a right module is
  `g • m = m g⁻¹`.
* (11.12) The free module on a `Γ`-set `B = (B_x)` is `TopComb.freeModule R B`, with basis
  elements `TopComb.basisElem x b`; `R Hom(?, y)` is `TopComb.freeYoneda R y`.

Section 11.B (pp. 81–83): an EI-category is `TopComb.IsEICategory Γ`. For an object `x`, the
full subcategory `Γ_x` on `x` is `TopComb.PointCat x` (its morphisms are the automorphisms of `x`
in an EI-category), and a right `R[x]`-module, `R[x] = R Aut(x)`, is a right `RΓ_x`-module, a
functor `Γ_xᵒᵖ ⥤ R-Mod`; `R[x]` itself is `TopComb.groupRingModule R x = R Hom_{Γ_x}(?, x)`. The
splitting functor `S_x M = M(x)/M(x)_s` (p. 82) is `TopComb.splitting R x`, with the singular part
`TopComb.singularPart M x`, and the extension functor `E_x A = A ⊗_{R[x]} R Hom(?, x)` is
induction along the inclusion `Γ_x → Γ` (as on p. 83): `inductionFunctor R (pointInclusion x)`.
-/

@[expose] public section

open CategoryTheory Opposite Limits TopComb

universe u

namespace TomDieck

/-- The right `RΓ`-modules form an abelian category: kernels, cokernels and exactness are
objectwise (tom Dieck, *Transformation Groups*, p. 79). -/
theorem abelian_rightModules (R : Type u) [CommRing R] (Γ : Type u) [SmallCategory Γ] :
    Nonempty (Abelian (Γᵒᵖ ⥤ ModuleCat.{u} R)) :=
  ⟨inferInstance⟩

/-- **Example I.(11.1)** (p. 78). For a group `G`, regarded as a category with one object, a
functor `G → R-Mod` is the same as a left module over the group ring `R G`: the functor category
is equivalent to the category of `R G`-modules. -/
theorem example_I_11_1 (R G : Type u) [CommRing R] [Group G] :
    Nonempty ((SingleObj G ⥤ ModuleCat.{u} R) ≌ ModuleCat.{u} (MonoidAlgebra R G)) :=
  ⟨(Action.functorCategoryEquivalence (ModuleCat.{u} R) G).symm.trans
    ((Rep.repIsoAction R G).symm.trans Rep.equivalenceModuleMonoidAlgebra)⟩

/-- **Example I.(11.2)** (p. 78), the anti-isomorphism. For a closed subgroup `H` of a compact
group `G` (the book: a finite group), `n ↦ (g H ↦ g n H)` is an anti-isomorphism from
`N H / H` onto the group `Aut(G/H)` of `G`-automorphisms of `G/H`. -/
theorem example_I_11_2 {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ e : (Subgroup.normalizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G)))ᵐᵒᵖ ≃*
      equivariantHomeomorphSubgroup G (G ⧸ H),
      ∀ (n : Subgroup.normalizer (H : Set G)) (g : G),
        (e (MulOpposite.op (n : Subgroup.normalizer (H : Set G) ⧸
          H.subgroupOf (Subgroup.normalizer (H : Set G)))) : G ⧸ H ≃ₜ G ⧸ H) (g : G ⧸ H) =
          ((g * n : G) : G ⧸ H) :=
  ⟨(MulEquiv.inv' _).symm.trans (normalizerQuotientMulEquiv hH),
    fun n g => by
      change (normalizerHom H n⁻¹ : G ⧸ H ≃ₜ G ⧸ H) (g : G ⧸ H) = _
      rw [normalizerHom_apply]
      simp⟩

/-- **Example I.(11.3)** (p. 78), the description of a right `R Or(G)`-module through the
objects `G = G/e` and `G/G`, for a discrete group `G` (the book: `G = ℤ/p`). The right
translations `r_g : G → G`, `u ↦ u g`, make `M(G)` a left `R G`-module, `g m = M(r_g)(m)`, and
the projection `p : G → G/G` induces an `R`-linear map `M(G/G) → M(G)` with image in the fixed
module `M(G)^G`. -/
theorem example_I_11_3 (R : Type u) [CommRing R] (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] (M : (OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    let e : OrbitCat G := ⟨⊥, isClosed_discrete _⟩
    let o : OrbitCat G := ⟨⊤, isClosed_discrete _⟩
    let r : G → (e ⟶ e) := fun g => OrbitCat.ofMap
      (homogeneousMap ⊥ ⊥ g⁻¹ fun h hh => by simp_all)
    let p : e ⟶ o := OrbitCat.ofMap (homogeneousMap ⊥ ⊤ 1 fun _ _ => Subgroup.mem_top _)
    (∀ m, M.map (r 1).op m = m) ∧
      (∀ (g h : G) (m : M.obj (op e)), M.map (r h).op (M.map (r g).op m) = M.map (r (h * g)).op m) ∧
      ∀ (g : G) (m : M.obj (op o)), M.map (r g).op (M.map p.op m) = M.map p.op m := by
  intro e o r p
  have hr1 : r 1 = 𝟙 e := OrbitCat.hom_ext fun q => by
    induction q using QuotientGroup.induction_on with
    | H u =>
      simp [r, OrbitCat.toMap, OrbitCat.ofMap]
      rfl
  have hrr : ∀ g h : G, r h ≫ r g = r (h * g) := fun g h => OrbitCat.hom_ext fun q => by
    induction q using QuotientGroup.induction_on with
    | H u =>
      change ((u * h⁻¹⁻¹ * g⁻¹⁻¹ : G) : G ⧸ (⊥ : Subgroup G)) = ((u * (h * g)⁻¹⁻¹ : G) : G ⧸ _)
      simp [mul_assoc]
  have hrp : ∀ g : G, r g ≫ p = p := fun g => OrbitCat.hom_ext fun q => by
    induction q using QuotientGroup.induction_on with
    | H u => exact QuotientGroup.eq.2 (Subgroup.mem_top _)
  refine ⟨fun m => by rw [hr1, op_id, M.map_id]; rfl, fun g h m => ?_, fun g m => ?_⟩
  · rw [← hrr g h, op_comp, M.map_comp]
    rfl
  · rw [← ConcreteCategory.comp_apply, ← M.map_comp, ← op_comp, hrp]

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

/-- **Example I.(11.4)** (p. 78). A left `R π₁(X)`-module, a functor from the fundamental
groupoid of `X` to `R`-modules, is a local coefficient system (TauCeti's
`LocalCoefficientSystem`, defined as such a functor). -/
theorem example_I_11_4 (R : Type u) [Ring R] (X : TopCat.{u}) :
    TauCeti.LocalCoefficientSystem.{u, u, u} R X = (FundamentalGroupoid X ⥤ ModuleCat.{u} R) :=
  rfl

/-- **Definition I.(11.5)** (p. 79). `Hom_Γ(M, N)` is the `R`-module of natural transformations
`M → N`, with `(r φ)_x = r φ_x`. -/
theorem definition_I_11_5 (M N : Γᵒᵖ ⥤ ModuleCat.{u} R) (r : R) (φ : M ⟶ N) (x : Γᵒᵖ) :
    (r • φ).app x = r • φ.app x :=
  rfl

/-- **Definition I.(11.6)** (p. 79), the universal property: for a right `RΓ`-module `M` and a
left `RΓ`-module `N`, the linear maps `M ⊗_Γ N → P` correspond to the balanced families of
bilinear maps `β_x : M(x) × N(x) → P`, `β_x(m f, n) = β_y(m, f n)`, through
`β_x(m, n) = φ(m ⊗ n)`. -/
theorem definition_I_11_6 (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Γ ⥤ ModuleCat.{u} R) (P : Type u)
    [AddCommGroup P] [Module R P] :
    ∃ e : CatTensor.Balanced M N P ≃ (CatTensor M N →ₗ[R] P),
      ∀ β x m n, e β (CatTensor.mk M N x m n) = β.toFun x m n :=
  ⟨CatTensor.liftEquiv, CatTensor.lift_mk⟩

/-- **Display I.(11.7)** (p. 79). For a right `RΓ`-module `A`, an `RΓ`-`RΛ`-bimodule `B` and a
right `RΛ`-module `C` there is an isomorphism of `R`-modules
`Hom_Λ(A ⊗_Γ B, C) ≅ Hom_Γ(A, Hom_Λ(B, C))`, `Φ ↦ (a ↦ (b ↦ Φ(a ⊗ b)))`. -/
theorem display_I_11_7 {Λ : Type u} [SmallCategory Λ] (A : Γᵒᵖ ⥤ ModuleCat.{u} R)
    (B : Γ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R) (C : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    ∃ e : (CatTensor.bimodule A B ⟶ C) ≃ₗ[R] (A ⟶ CatTensor.homModule B C),
      ∀ Φ x a y b, ((e Φ).app (op x) a).app y b =
        Φ.app y (CatTensor.bimoduleMk A B y x a b) :=
  ⟨CatTensor.homEquiv A B C, fun _ _ _ _ _ => rfl⟩

variable {Λ : Type u} [SmallCategory Λ]

/-- **Definition I.(11.8)** (p. 80). Restriction along `F : Γ → Λ` sends a right `RΛ`-module
`N` to `N ∘ F`. -/
theorem definition_I_11_8 (F : Γ ⥤ Λ) (N : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    (restrictionFunctor R F).obj N = F.op ⋙ N :=
  rfl

/-- **Definition I.(11.9)** (p. 80). Induction along `F : Γ → Λ` sends a right `RΓ`-module `M`
to `M ⊗_Γ R(Λ(?, F(?)))`, where the bimodule `R(Λ(?, F(?)))` has value `R Hom(y, F x)` at
`(x, y)`. -/
theorem definition_I_11_9 (F : Γ ⥤ Λ) (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (inductionFunctor R F).obj M = CatTensor.bimodule M (indBimodule R F) ∧
      ∀ (x : Γ) (y : Λᵒᵖ),
        ((indBimodule R F).obj x).obj y = ModuleCat.of R ((y.unop ⟶ F.obj x) →₀ R) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- **Example I.(11.10)** (p. 80). For a group homomorphism `φ : G → H`, the induction
`Ind_φ M = M ⊗_{R G} R H` of right modules agrees naturally with the induced representation.
Under the conversion to left actions, `m ⊗ h` goes to the class of `h ⊗ m` in Mathlib's
coinvariants model `(R[H] ⊗_R M)_G`. -/
theorem example_I_11_10 (R : Type u) [CommRing R] {G H : Type u} [Group G] [Group H]
    (φ : G →* H) :
    ∃ e : inductionFunctor R (groupCategoryMap φ) ⋙ (rightModuleRep R H).functor ≅
        (rightModuleRep R G).functor ⋙ Rep.indFunctor R φ,
      ∀ (M : (AsSmall.{0} (SingleObj G))ᵒᵖ ⥤ ModuleCat.{u} R)
        (m : M.obj (op (groupPoint G))) (h : H),
        (e.hom.app M).hom (groupInductionTensor φ M m h) =
          Representation.IndV.mk φ ((rightModuleRep R G).functor.obj M).ρ h m :=
  ⟨groupInductionIso R φ, groupInductionIso_tensor φ⟩

/-- **Proposition I.(11.11)** (p. 80). Let `F : Γ → Λ`.
* (i) `Ind_F` and `Res_F` are compatible with direct sums: they preserve all colimits;
* (ii) for `F' : Λ → Θ`, `Res_{F' F} = Res_F Res_{F'}` and `Ind_{F' F} ≅ Ind_{F'} Ind_F`;
* (iii) `Ind_F` is left adjoint to `Res_F`: `Hom_Λ(Ind_F M, N) ≅ Hom_Γ(M, Res_F N)` naturally. -/
theorem proposition_I_11_11 (F : Γ ⥤ Λ) :
    (PreservesColimitsOfSize.{u, u} (inductionFunctor R F) ∧
      PreservesColimitsOfSize.{u, u} (restrictionFunctor R F)) ∧
    (∀ (Θ : Type u) [SmallCategory Θ] (F' : Λ ⥤ Θ),
      restrictionFunctor R (F ⋙ F') = restrictionFunctor R F' ⋙ restrictionFunctor R F ∧
        Nonempty (inductionFunctor R (F ⋙ F') ≅ inductionFunctor R F ⋙ inductionFunctor R F')) ∧
    Nonempty (inductionFunctor R F ⊣ restrictionFunctor R F) :=
  ⟨⟨inductionFunctor_preservesColimits F, restrictionFunctor_preservesColimits F⟩,
    fun _ _ F' => ⟨restrictionFunctor_comp F F', ⟨indCompIso F F'⟩⟩, ⟨indAdjunction F⟩⟩

/-- **Definition I.(11.12)** (pp. 80–81), the statements in it. The module
`⊕_{b ∈ B} R Hom(?, t(b))` is free with basis the `Γ`-set `B`: every `Γ`-map from `B` to an
`RΓ`-module `N` extends uniquely to an `RΓ`-homomorphism; and `R Hom(?, y)` is free with basis
element `id_y`. -/
theorem definition_I_11_12 (B : Γ → Type u) (N : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (∀ c : ∀ x, B x → N.obj (op x), ∃! φ : freeModule R B ⟶ N,
      ∀ x b, φ.app (op x) (basisElem x b) = c x b) ∧
    ∀ (y : Γ) (n : N.obj (op y)), ∃! φ : freeYoneda R y ⟶ N,
      φ.app (op y) (Finsupp.single (𝟙 y) 1) = n := by
  refine ⟨fun c => ⟨freeModuleDesc N c, freeModuleDesc_basisElem N c, fun φ hφ =>
    (freeModuleHomEquiv N).injective (funext fun x => funext fun b => ?_)⟩, fun y n =>
    ⟨(freeYonedaHomEquiv N y).symm n, (freeYonedaHomEquiv N y).apply_symm_apply n, fun φ hφ =>
      (freeYonedaHomEquiv N y).injective (by rw [LinearEquiv.apply_symm_apply]; exact hφ)⟩⟩
  exact (hφ x b).trans (freeModuleDesc_basisElem N c x b).symm

/-- **Definition I.(11.13)** (p. 81), the statement in it: free `RΓ`-modules are projective. -/
theorem definition_I_11_13 (B : Γ → Type u) :
    Projective (freeModule R B) ∧ ∀ y : Γ, Projective (freeYoneda R y) :=
  ⟨projective_freeModule B, projective_freeYoneda⟩

variable (R) in
/-- **Display I.(11.14)** (p. 82). In an EI-category, `S_x R Hom(?, y) = 0` if `y` is not
isomorphic to `x`, and `S_x R Hom(?, y) ≅ R[x]` as right `R[x]`-modules if `y ≅ x`. -/
theorem display_I_11_14 [IsEICategory Γ] (x y : Γ) :
    (IsEmpty (x ≅ y) → ∀ a, Subsingleton (((splitting R x).obj (freeYoneda R y)).obj a)) ∧
      (Nonempty (x ≅ y) → Nonempty ((splitting R x).obj (freeYoneda R y) ≅ groupRingModule R x)) :=
  ⟨fun h a => splitting_freeYoneda_isZero h a, fun ⟨e⟩ => ⟨splittingFreeYonedaIso R e⟩⟩

variable (R) in
/-- **Display I.(11.15)** (p. 82). `E_x R[x] = R[x] ⊗_{R[x]} R Hom(?, x) ≅ R Hom(?, x)`. -/
theorem display_I_11_15 (x : Γ) :
    Nonempty ((inductionFunctor R (pointInclusion x)).obj (groupRingModule R x) ≅
      freeYoneda R x) :=
  ⟨extensionGroupRingIso R x⟩

variable (R) in
/-- **Proposition I.(11.16)(i)**, first part (p. 82). In an EI-category, `S_y E_x = 0` if `x`
and `y` are not isomorphic: `S_y E_x A = 0` for every right `R[x]`-module `A`. -/
theorem proposition_I_11_16_i [IsEICategory Γ] {x y : Γ} (hxy : IsEmpty (y ≅ x))
    (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) (a : (PointCat y)ᵒᵖ) :
    Subsingleton (((splitting R y).obj ((inductionFunctor R (pointInclusion x)).obj A)).obj a) :=
  splitting_extension_subsingleton hxy A a

end TomDieck

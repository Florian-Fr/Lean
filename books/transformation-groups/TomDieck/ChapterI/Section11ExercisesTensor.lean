module

public import TomDieck.ChapterI.Section11
public import TomDieck.ChapterI.Section11Exercises
public import TopComb.Algebra.CategoryModuleProducts.KPairingSplitting

/-!
# Chapter I, Section 11: exercises on tensor products

Exercises 1, 2 and 7 of (11.44) of Chapter I of T. tom Dieck, *Transformation Groups* (p. 92). For
right modules `M` over `RΓ` and `N` over `RΛ` the module `M ⊗_R N` over `R(Γ × Λ)` has the value
`M(x) ⊗_R N(y)` at `(x, y)`.

* `exercise_I_11_44_1_sum`, `exercise_I_11_44_1_tensor`, `exercise_I_11_44_1_distributive`,
  `exercise_I_11_44_1_adjunction`: formal properties of `⊕`, `⊗_R` and `⊗_Γ`;
* `exercise_I_11_44_2_tensor`: tensor products of finitely generated, free and projective modules;
* `exercise_I_11_44_7`, `exercise_I_11_44_7_splitting`: the pairings of the `K`-groups with the
  first factor `K₀(RΓ, free)`.
-/

public section

noncomputable section

open TopComb CategoryTheory Opposite Limits
open scoped TensorProduct

universe u

namespace TomDieck

variable {R : Type u} [CommRing R] {Γ Λ Θ : Type u} [SmallCategory Γ] [SmallCategory Λ]
  [SmallCategory Θ]

/-- **Exercise I.(11.44) 1** (p. 92), definition. The value of `M ⊗_R N` at `(x, y)` is
`M(x) ⊗_R N(y)`, and arrows act by `(f, g)(m ⊗ n) = f m ⊗ g n`. -/
theorem exercise_I_11_44_1 (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    (∀ (x : Γ) (y : Λ), (EIExternal.tensor M N).obj (op (x, y)) =
      ModuleCat.of R (M.obj (op x) ⊗[R] N.obj (op y))) ∧
    ∀ {x x' : Γ} {y y' : Λ} (f : x ⟶ x') (g : y ⟶ y') (m : M.obj (op x')) (n : N.obj (op y')),
      (EIExternal.tensor M N).map (CategoryTheory.Prod.mkHom f g).op (m ⊗ₜ[R] n) =
        M.map f.op m ⊗ₜ[R] N.map g.op n :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **Exercise I.(11.44) 1** (p. 92), direct sums. There are isomorphisms
`(M ⊕ N) ⊕ P ≅ M ⊕ (N ⊕ P)` and `M ⊕ N ≅ N ⊕ M` of `RΓ`-modules, which are natural in all
variables. -/
theorem exercise_I_11_44_1_sum :
    (∃ a : ∀ M N P : Γᵒᵖ ⥤ ModuleCat.{u} R, (M ⊞ N) ⊞ P ≅ M ⊞ (N ⊞ P),
      ∀ {M N P M' N' P' : Γᵒᵖ ⥤ ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P'),
        biprod.map (biprod.map f g) h ≫ (a M' N' P').hom =
          (a M N P).hom ≫ biprod.map f (biprod.map g h)) ∧
    ∃ c : ∀ M N : Γᵒᵖ ⥤ ModuleCat.{u} R, M ⊞ N ≅ N ⊞ M,
      ∀ {M N M' N' : Γᵒᵖ ⥤ ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N'),
        biprod.map f g ≫ (c M' N').hom = (c M N).hom ≫ biprod.map g f :=
  ⟨⟨biprod.associator, biprod.associator_natural⟩, ⟨biprod.braiding, biprod.braid_natural⟩⟩

variable (R Γ Λ Θ) in
/-- **Exercise I.(11.44) 1** (p. 92), tensor products over `R`. The tensor product is associative
and commutative up to natural isomorphism: `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)`, `(m ⊗ n) ⊗ p ↦ m ⊗ (n ⊗ p)`,
and `M ⊗ N ≅ N ⊗ M`, `m ⊗ n ↦ n ⊗ m`. Here modules over `Γ × (Λ × Θ)` and over `Λ × Γ` are regarded
as modules over `(Γ × Λ) × Θ` and over `Γ × Λ`, by restriction along the isomorphisms of
categories. -/
theorem exercise_I_11_44_1_tensor :
    (∃ a : (EIExternal.tensorFunctor R Γ Λ).prod (𝟭 _) ⋙ EIExternal.tensorFunctor R (Γ × Λ) Θ ≅
        CategoryTheory.prod.associator _ _ _ ⋙ (𝟭 _).prod (EIExternal.tensorFunctor R Λ Θ) ⋙
          EIExternal.tensorFunctor R Γ (Λ × Θ) ⋙
            restrictionFunctor R (CategoryTheory.prod.associator Γ Λ Θ),
      ∀ (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R) (P : Θᵒᵖ ⥤ ModuleCat.{u} R)
        (x : Γ) (y : Λ) (z : Θ) (m : M.obj (op x)) (n : N.obj (op y)) (p : P.obj (op z)),
        (a.hom.app ((M, N), P)).app (op ((x, y), z)) ((m ⊗ₜ[R] n) ⊗ₜ[R] p) =
          m ⊗ₜ[R] (n ⊗ₜ[R] p)) ∧
    ∃ c : EIExternal.tensorFunctor R Γ Λ ≅ CategoryTheory.Prod.swap _ _ ⋙
        EIExternal.tensorFunctor R Λ Γ ⋙ restrictionFunctor R (CategoryTheory.Prod.swap Γ Λ),
      ∀ (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R) (x : Γ) (y : Λ)
        (m : M.obj (op x)) (n : N.obj (op y)),
        (c.hom.app (M, N)).app (op (x, y)) (m ⊗ₜ[R] n) = n ⊗ₜ[R] m :=
  ⟨⟨EIExternal.tensorAssocIso R Γ Λ Θ, EIExternal.tensorAssocIso_hom_tmul⟩,
    ⟨EIExternal.tensorCommIso R Γ Λ, EIExternal.tensorCommIso_hom_tmul⟩⟩

/-- **Exercise I.(11.44) 1** (p. 92), distributivity. The tensor products `⊗_R` and `⊗_Γ` are
distributive over direct sums in both variables: the maps `(M ⊕ N) ⊗ P → (M ⊗ P) ⊕ (N ⊗ P)` and
`P ⊗ (M ⊕ N) → (P ⊗ M) ⊕ (P ⊗ N)` with the components given by the projections of `M ⊕ N` are
isomorphisms. -/
theorem exercise_I_11_44_1_distributive :
    (∀ (M N : Γᵒᵖ ⥤ ModuleCat.{u} R) (P : Λᵒᵖ ⥤ ModuleCat.{u} R),
      IsIso (biprod.lift (EIExternal.map (biprod.fst : M ⊞ N ⟶ M) (𝟙 P))
        (EIExternal.map (biprod.snd : M ⊞ N ⟶ N) (𝟙 P)) :
          EIExternal.tensor (M ⊞ N) P ⟶ EIExternal.tensor M P ⊞ EIExternal.tensor N P)) ∧
    (∀ (P : Γᵒᵖ ⥤ ModuleCat.{u} R) (M N : Λᵒᵖ ⥤ ModuleCat.{u} R),
      IsIso (biprod.lift (EIExternal.map (𝟙 P) (biprod.fst : M ⊞ N ⟶ M))
        (EIExternal.map (𝟙 P) (biprod.snd : M ⊞ N ⟶ N)) :
          EIExternal.tensor P (M ⊞ N) ⟶ EIExternal.tensor P M ⊞ EIExternal.tensor P N)) ∧
    (∀ (M N : Γᵒᵖ ⥤ ModuleCat.{u} R) (P : Γ ⥤ ModuleCat.{u} R),
      IsIso (biprod.lift (ModuleCat.ofHom (CatTensor.mapLeft (N := P) (biprod.fst : M ⊞ N ⟶ M)))
        (ModuleCat.ofHom (CatTensor.mapLeft (N := P) (biprod.snd : M ⊞ N ⟶ N))))) ∧
    ∀ (P : Γᵒᵖ ⥤ ModuleCat.{u} R) (M N : Γ ⥤ ModuleCat.{u} R),
      IsIso (biprod.lift (ModuleCat.ofHom (CatTensor.mapRight (M := P) (biprod.fst : M ⊞ N ⟶ M)))
        (ModuleCat.ofHom (CatTensor.mapRight (M := P) (biprod.snd : M ⊞ N ⟶ N)))) :=
  ⟨EIExternal.isIso_tensor_biprod_left, EIExternal.isIso_tensor_biprod_right,
    CatTensor.isIso_biprod_left, CatTensor.isIso_biprod_right⟩

/-- **Exercise I.(11.44) 1** (p. 92), last part. The exercise asks for a verification of the display
which is printed as "(1.7)"; we read this as the adjunction (11.7),
`Hom_Λ(A ⊗_Γ B, C) ≅ Hom_Γ(A, Hom_Λ(B, C))`, `Φ ↦ (a ↦ (b ↦ Φ(a ⊗ b)))`. -/
theorem exercise_I_11_44_1_adjunction (A : Γᵒᵖ ⥤ ModuleCat.{u} R)
    (B : Γ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R) (C : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    ∃ e : (CatTensor.bimodule A B ⟶ C) ≃ₗ[R] (A ⟶ CatTensor.homModule B C),
      ∀ Φ x a y b, ((e Φ).app (op x) a).app y b =
        Φ.app y (CatTensor.bimoduleMk A B y x a b) :=
  display_I_11_7 A B C

/-- **Exercise I.(11.44) 2** (p. 92), third part, for tensor products over `R`. If the `RΓ`-module
`M` and the `RΛ`-module `N` are finitely generated, free or projective, then so is the
`R(Γ × Λ)`-module `M ⊗_R N`. -/
theorem exercise_I_11_44_2_tensor (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    (IsFinitelyGeneratedCategoryModule M → IsFinitelyGeneratedCategoryModule N →
      IsFinitelyGeneratedCategoryModule (EIExternal.tensor M N)) ∧
    (IsFreeCategoryModule M → IsFreeCategoryModule N →
      IsFreeCategoryModule (EIExternal.tensor M N)) ∧
    (Projective M → Projective N → Projective (EIExternal.tensor M N)) :=
  ⟨fun h k => h.tensor k, fun h k => h.tensor k, EIExternal.projective_tensor⟩

variable (R Γ Λ) in
/-- **Exercise I.(11.44) 7** (p. 92), for the triples `(K₀(free), L, L)`. For each of the groups `L`
of (11.23)–(11.28), that is, for `K₀`, `K₀(free)`, `K̃₀`, `K̃₁` and `W̃h`, the tensor product over
`R` induces a pairing `K₀(RΓ, free) ⊗ L(RΛ) → L(R(Γ × Λ))`. It maps `[M] ⊗ [N, b]`, for an
automorphism `b` of `N`, to `[M ⊗_R N, 1 ⊗ b]`, and it is the only homomorphism with this
property. As in (11.26) and (11.27), the groups `K₁` and `Wh` of this package are the reduced
groups. -/
theorem exercise_I_11_44_7 (k : EIKKind) :
    ∃! φ : categoryFreeKZero R Γ ⊗[ℤ] EIKGroup k R Λ →+ EIKGroup k R (Γ × Λ),
      ∀ (A : EIKGenerator .free R Γ) (B : EIKGenerator k R Λ),
        φ (EIKGroup.cls A ⊗ₜ[ℤ] EIKGroup.cls B) = EIKGroup.cls (A.tensorLeft B) := by
  refine ⟨TensorProduct.liftAddHom (EIKGroup.tensorPairing k R Γ Λ) fun n a b => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply], fun A B => ?_, fun ψ hψ => ?_⟩
  · exact EIKGroup.tensorPairing_cls A B
  · let ψ' : categoryFreeKZero R Γ →+ EIKGroup k R Λ →+ EIKGroup k R (Γ × Λ) :=
      AddMonoidHom.mk' (fun a => ψ.comp (TensorProduct.mk ℤ _ _ a).toAddMonoidHom) fun a a' =>
        AddMonoidHom.ext fun b =>
          (congrArg ψ (TensorProduct.add_tmul a a' b)).trans (map_add ψ _ _)
    have h : ψ' = EIKGroup.tensorPairing k R Γ Λ := EIKGroup.pairing_ext fun A B =>
      (hψ A B).trans (EIKGroup.tensorPairing_cls A B).symm
    refine AddMonoidHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact DFunLike.congr_fun (DFunLike.congr_fun h a) b
    | add a b ha hb => rw [map_add, map_add, ha, hb]

variable (R) in
/-- **Exercise I.(11.44) 7** (p. 92), compatibility with the splittings. Let `Γ` and `Λ` be
EI-categories, and write `a b` for the value of the pairing of `exercise_I_11_44_7` on `a ⊗ b`. For
objects `x` of `Γ` and `y` of `Λ` the tensor product over `R` gives in the same way a pairing
`K₀(R[x], free) × L(R[y]) → L(R[(x, y)])`.

* By (11.31) the splitting functors map products to products, `S_{(x, y)}(a b) = S_x(a) S_y(b)`.
* By (11.30) the extension functors map products to products, `E_{(x, y)}(a b) = E_x(a) E_y(b)`.
* Let `v` and `w` be representatives of the isomorphism classes of objects of `Γ` and `Λ`. Then the
  pairs `(v i, w j)` are representatives for `Γ × Λ`, and under the splittings of (11.29) the
  component of `a b` at `(i, j)` is the product of the components of `a` at `i` and `b` at `j`. -/
theorem exercise_I_11_44_7_splitting [IsEICategory Γ] [IsEICategory Λ] (k : EIKKind) :
    (∀ (x : Γ) (y : Λ) (a : categoryFreeKZero R Γ) (b : EIKGroup k R Λ),
      EIKGroup.splitAt k R (x, y) (EIKGroup.tensorPairing k R Γ Λ a b) =
        EIKGroup.pointPairing k R x y (EIKGroup.splitAt .free R x a)
          (EIKGroup.splitAt k R y b)) ∧
    (∀ (x : Γ) (y : Λ) (a : categoryFreeKZero R (PointCat x)) (b : EIKGroup k R (PointCat y)),
      EIKGroup.extension k R (x, y) (EIKGroup.pointPairing k R x y a b) =
        EIKGroup.tensorPairing k R Γ Λ (EIKGroup.extension .free R x a)
          (EIKGroup.extension k R y b)) ∧
    ∀ {ι κ : Type u} [DecidableEq ι] [DecidableEq κ] (v : ι → Γ) (w : κ → Λ)
      (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z))
      (hw : ∀ i j, Nonempty (w i ≅ w j) → i = j) (sw : ∀ z : Λ, ∃ i, Nonempty (w i ≅ z)),
      ∃ (hvw : ∀ p q : ι × κ, Nonempty ((v p.1, w p.2) ≅ (v q.1, w q.2)) → p = q)
        (svw : ∀ z : Γ × Λ, ∃ p : ι × κ, Nonempty ((v p.1, w p.2) ≅ z)),
        ∀ (a : categoryFreeKZero R Γ) (b : EIKGroup k R Λ) (p : ι × κ),
          (EIKGroup.extensionEquiv k R (fun p : ι × κ => (v p.1, w p.2)) hvw svw).symm
              (EIKGroup.tensorPairing k R Γ Λ a b) p =
            EIKGroup.pointPairing k R (v p.1) (w p.2)
              ((EIKGroup.extensionEquiv .free R v hv sv).symm a p.1)
              ((EIKGroup.extensionEquiv k R w hw sw).symm b p.2) :=
  ⟨EIKGroup.splitAt_tensorPairing, fun x y a b => (EIKGroup.tensorPairing_extension x y a b).symm,
    EIKGroup.extensionEquiv_symm_tensorPairing⟩

end TomDieck

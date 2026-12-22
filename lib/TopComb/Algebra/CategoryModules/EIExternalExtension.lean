module

public import TopComb.Algebra.CategoryModules.EIExternalGenerators

/-!
# Extension and the external tensor product

Tom Dieck, *Transformation Groups*, I(11.30). The comparison pairs two
extension generators by `[a,f] ⊗ [b,g] ↦ [a ⊗ b,(f,g)]`. It respects each
balancing relation separately. Conversely decomposing a pair of arrows respects
the balancing relation at the product object.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace TopComb.EIExternal

variable {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]
    {x i : Γ} {y j : Λ}
    (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) (B : (PointCat y)ᵒᵖ ⥤ ModuleCat.{u} R)

local notation "pairHom" => CategoryTheory.Prod.mkHom

/-- Extensionality on external products of two point extensions. -/
theorem tensor_gen_ext {V : Type u} [AddCommGroup V] [Module R V]
    {s t : ((extModule A).obj (op i) ⊗[R] (extModule B).obj (op j)) →ₗ[R] V}
    (h : ∀ (f : i ⟶ x) (g : j ⟶ y) a b, s (gen A f a ⊗ₜ[R] gen B g b) =
      t (gen A f a ⊗ₜ[R] gen B g b)) : s = t := by
  apply TensorProduct.ext
  refine gen_ext A fun f a => gen_ext B fun g b => ?_
  exact h f g a b

/-- The elementary product generator. -/
def pairGen (f : i ⟶ x) (g : j ⟶ y) :
    Coeff A →ₗ[R] Coeff B →ₗ[R] (extModule (pointTensor x y A B)).obj (op (i,j)) :=
  (TensorProduct.mk R _ _).compr₂ (gen (pointTensor x y A B) (pairHom f g))

theorem pairGen_left (f : i ⟶ x) (g : j ⟶ y) (s : x ⟶ x) (a : Coeff A) (b : Coeff B) :
    pairGen A B f g (act A s a) b = pairGen A B (f ≫ s) g a b := by
  have h := gen_act (pointTensor x y A B) (pairHom f g) (pairHom s (𝟙 y)) (a ⊗ₜ[R] b)
  change gen (pointTensor x y A B) (pairHom f g) (act A s a ⊗ₜ[R] act B (𝟙 y) b) =
    gen (pointTensor x y A B) (pairHom (f ≫ s) (g ≫ 𝟙 y)) (a ⊗ₜ[R] b) at h
  have he : act B (𝟙 y) b = b := by
    change B.map (𝟙 _) b = b
    rw [B.map_id]
    rfl
  rw [he, Category.comp_id] at h
  exact h

theorem pairGen_right (f : i ⟶ x) (g : j ⟶ y) (s : y ⟶ y) (a : Coeff A) (b : Coeff B) :
    pairGen A B f g a (act B s b) = pairGen A B f (g ≫ s) a b := by
  have h := gen_act (pointTensor x y A B) (pairHom f g) (pairHom (𝟙 x) s) (a ⊗ₜ[R] b)
  change gen (pointTensor x y A B) (pairHom f g) (act A (𝟙 x) a ⊗ₜ[R] act B s b) =
    gen (pointTensor x y A B) (pairHom (f ≫ 𝟙 x) (g ≫ s)) (a ⊗ₜ[R] b) at h
  have he : act A (𝟙 x) a = a := by
    change A.map (𝟙 _) a = a
    rw [A.map_id]
    rfl
  rw [he, Category.comp_id] at h
  exact h

/-- First balance the second coefficient. -/
def pairRight (j : Λ) (f : i ⟶ x) :
    Coeff A →ₗ[R] (extModule B).obj (op j) →ₗ[R]
      (extModule (pointTensor x y A B)).obj (op (i,j)) where
  toFun a := genDesc B (fun g => pairGen A B f g a) fun g s b => pairGen_right A B f g s a b
  map_add' a a' := by
    apply gen_ext B
    intro g b
    simp only [genDesc_gen, LinearMap.add_apply, map_add]
  map_smul' r a := by
    apply gen_ext B
    intro g b
    simp only [genDesc_gen, LinearMap.smul_apply, map_smul, RingHom.id_apply]

theorem pairRight_gen (f : i ⟶ x) (g : j ⟶ y) (a : Coeff A) (b : Coeff B) :
    pairRight A B j f a (gen B g b) = pairGen A B f g a b :=
  genDesc_gen B (fun g => pairGen A B f g a) _ g b

theorem pairRight_balanced (j : Λ) (f : i ⟶ x) (s : x ⟶ x) (a : Coeff A) :
    pairRight A B j f (act A s a) = pairRight A B j (f ≫ s) a := by
  apply gen_ext B
  intro g b
  rw [pairRight_gen, pairRight_gen, pairGen_left]

/-- The map from the tensor product of extensions to the extension at the pair. -/
def combine (i : Γ) (j : Λ) :
    ((extModule A).obj (op i) ⊗[R] (extModule B).obj (op j)) →ₗ[R]
      (extModule (pointTensor x y A B)).obj (op (i,j)) :=
  TensorProduct.lift (genDesc A (pairRight A B j) (pairRight_balanced A B j))

theorem combine_gen (f : i ⟶ x) (g : j ⟶ y) (a : Coeff A) (b : Coeff B) :
    combine A B i j (gen A f a ⊗ₜ[R] gen B g b) =
      gen (pointTensor x y A B) (pairHom f g) (a ⊗ₜ[R] b) := by
  rw [combine, TensorProduct.lift.tmul, genDesc_gen, pairRight_gen]
  rfl

/-- The tensor product of generators, viewed as a linear map on the product
coefficient module. -/
def separateAt (f : (i,j) ⟶ (x,y)) :
    Coeff (pointTensor x y A B) →ₗ[R] ((extModule A).obj (op i) ⊗[R] (extModule B).obj (op j)) :=
  TensorProduct.map (gen A f.1) (gen B f.2)

theorem separateAt_balanced (f : (i,j) ⟶ (x,y)) (s : (x,y) ⟶ (x,y))
    (c : Coeff (pointTensor x y A B)) :
    separateAt A B f (act (pointTensor x y A B) s c) = separateAt A B (f ≫ s) c := by
  have he : (separateAt A B f).comp (act (pointTensor x y A B) s) =
      separateAt A B (f ≫ s) := by
    refine TensorProduct.ext' fun a b => ?_
    exact congrArg₂ (fun u v => u ⊗ₜ[R] v) (gen_act A f.1 s.1 a) (gen_act B f.2 s.2 b)
  exact LinearMap.congr_fun he c

/-- The inverse map separates the two generators. -/
def separate (i : Γ) (j : Λ) :
    (extModule (pointTensor x y A B)).obj (op (i,j)) →ₗ[R]
      ((extModule A).obj (op i) ⊗[R] (extModule B).obj (op j)) :=
  genDesc (pointTensor x y A B) (separateAt A B) (separateAt_balanced A B)

theorem separate_gen (f : (i,j) ⟶ (x,y)) (a : Coeff A) (b : Coeff B) :
    separate A B i j (gen (pointTensor x y A B) f (a ⊗ₜ[R] b)) =
      gen A f.1 a ⊗ₜ[R] gen B f.2 b := by
  exact genDesc_gen (pointTensor x y A B) (separateAt A B) (separateAt_balanced A B) f (a ⊗ₜ[R] b)

/-- The comparison is an isomorphism at each pair of objects. -/
def extensionEquiv (i : Γ) (j : Λ) :
    ((extModule A).obj (op i) ⊗[R] (extModule B).obj (op j)) ≃ₗ[R]
      (extModule (pointTensor x y A B)).obj (op (i,j)) :=
  LinearEquiv.ofLinearMap (combine A B i j) (separate A B i j) (by
    refine gen_ext (pointTensor x y A B) fun f => ?_
    have h : ((combine A B i j).comp (separate A B i j)).comp
        (gen (pointTensor x y A B) f) = gen (pointTensor x y A B) f := by
      refine TensorProduct.ext' fun a b => ?_
      exact (congrArg (combine A B i j) (separate_gen A B f a b)).trans
        (combine_gen A B f.1 f.2 a b)
    exact LinearMap.congr_fun h) (by
    refine tensor_gen_ext A B fun f g a b => ?_
    rw [LinearMap.comp_apply, combine_gen, separate_gen]
    rfl)

/-- **I(11.30).** The external tensor product of point extensions is canonically
isomorphic to extension of the external tensor product of the coefficients. -/
def extensionIso :
    tensor (extModule A) (extModule B) ≅ extModule (pointTensor x y A B) :=
  NatIso.ofComponents (fun z => (extensionEquiv A B z.unop.1 z.unop.2).toModuleIso) (by
    intro z w t
    apply ModuleCat.hom_ext
    refine tensor_gen_ext A B fun f g a b => ?_
    change combine A B w.unop.1 w.unop.2
        ((extModule A).map t.unop.1.op (gen A f a) ⊗ₜ[R]
          (extModule B).map t.unop.2.op (gen B g b)) =
      (extModule (pointTensor x y A B)).map t
        (combine A B z.unop.1 z.unop.2 (gen A f a ⊗ₜ[R] gen B g b))
    rw [map_gen, map_gen, combine_gen, combine_gen]
    exact (map_gen (pointTensor x y A B) t.unop (pairHom f g) (a ⊗ₜ[R] b)).symm)

theorem extensionIso_hom_gen (f : i ⟶ x) (g : j ⟶ y) (a : Coeff A) (b : Coeff B) :
    (extensionIso A B).hom.app (op (i,j)) (gen A f a ⊗ₜ[R] gen B g b) =
      gen (pointTensor x y A B) (pairHom f g) (a ⊗ₜ[R] b) :=
  combine_gen A B f g a b

theorem extensionIso_inv_gen (f : i ⟶ x) (g : j ⟶ y) (a : Coeff A) (b : Coeff B) :
    (extensionIso A B).inv.app (op (i,j))
      (gen (pointTensor x y A B) (pairHom f g) (a ⊗ₜ[R] b)) =
        gen A f a ⊗ₜ[R] gen B g b :=
  separate_gen A B (pairHom f g) a b

end TopComb.EIExternal

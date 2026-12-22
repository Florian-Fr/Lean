module

public import TopComb.Algebra.CategoryModules.EISplitting
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# External tensor products and their singular parts

T. tom Dieck, *Transformation Groups*, I(11.30)–(11.32). The external tensor
product of right modules over two categories is a right module over the product
category. A morphism of the latter fails to be invertible exactly when one of
its two components fails to be invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]

/-- Products preserve the EI property. -/
instance instIsEICategoryProd [IsEICategory Γ] [IsEICategory Λ] : IsEICategory (Γ × Λ) where
  isIso_of_endo := by
    rintro ⟨x,y⟩ f
    exact (isIso_prod_iff Γ Λ).mpr
      ⟨IsEICategory.isIso_of_endo f.1, IsEICategory.isIso_of_endo f.2⟩

namespace EIExternal

variable (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R)

/-- The external tensor product of two right modules over small categories. -/
abbrev tensor : (Γ × Λ)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj z := ModuleCat.of R (M.obj (op z.unop.1) ⊗[R] N.obj (op z.unop.2))
  map f := ModuleCat.ofHom (TensorProduct.map (M.map f.unop.1.op).hom (N.map f.unop.2.op).hom)
  map_id z := by
    apply ModuleCat.hom_ext
    change TensorProduct.map (M.map (𝟙 _)).hom (N.map (𝟙 _)).hom = _
    rw [M.map_id, N.map_id]
    exact TensorProduct.map_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    change TensorProduct.map (M.map (f.unop.1.op ≫ g.unop.1.op)).hom
      (N.map (f.unop.2.op ≫ g.unop.2.op)).hom = _
    rw [M.map_comp, N.map_comp]
    exact TensorProduct.map_comp _ _ _ _

theorem tensor_map_tmul {x x' : Γ} {y y' : Λ} (f : x ⟶ x') (g : y ⟶ y')
    (m : M.obj (op x')) (n : N.obj (op y')) :
    (tensor M N).map (CategoryTheory.Prod.mkHom f g).op (m ⊗ₜ[R] n) =
      M.map f.op m ⊗ₜ[R] N.map g.op n := rfl

/-- The tensor product of natural transformations of right modules. -/
def map {M M' : Γᵒᵖ ⥤ ModuleCat.{u} R} {N N' : Λᵒᵖ ⥤ ModuleCat.{u} R}
    (α : M ⟶ M') (β : N ⟶ N') : tensor M N ⟶ tensor M' N' where
  app z := ModuleCat.ofHom
    (TensorProduct.map (α.app (op z.unop.1)).hom (β.app (op z.unop.2)).hom)
  naturality := by
    intro z z' f
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun m n => ?_
    exact congrArg₂ (fun a b => a ⊗ₜ[R] b)
      (ConcreteCategory.congr_hom (α.naturality f.unop.1.op) m)
      (ConcreteCategory.congr_hom (β.naturality f.unop.2.op) n)

variable (x : Γ) (y : Λ)

/-- Identify the category of endomorphisms of a pair with the product of
the two point categories, by taking components of the arrows. -/
def pointFactors : PointCat (x,y) ⥤ PointCat x × PointCat y where
  obj _ := (pointObj x, pointObj y)
  map f := CategoryTheory.Prod.mkHom (InducedCategory.homMk f.hom.1)
    (InducedCategory.homMk f.hom.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The external tensor product of coefficient modules at a pair of objects. -/
def pointTensor (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R)
    (B : (PointCat y)ᵒᵖ ⥤ ModuleCat.{u} R) : (PointCat (x,y))ᵒᵖ ⥤ ModuleCat.{u} R :=
  (pointFactors x y).op ⋙ tensor A B

/-- Generators of the singular part on the product. The two arrows may both
be non-isomorphisms. -/
def generators : Set (M.obj (op x) ⊗[R] N.obj (op y)) :=
  {t | ∃ (a : Γ) (b : Λ) (f : x ⟶ a) (g : y ⟶ b), (¬ IsIso f ∨ ¬ IsIso g) ∧
    ∃ m n, M.map f.op m ⊗ₜ[R] N.map g.op n = t}

/-- **I(11.32).** It suffices to take pure tensors in the images of the maps
`M(f) ⊗ N(g)` for pairs with at least one non-isomorphism. -/
theorem singularPart_eq_span :
    singularPart (tensor M N) (x,y) = Submodule.span R (generators M N x y) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a,b⟩, f, hf, z, rfl⟩
    have hn : ¬ IsIso f.1 ∨ ¬ IsIso f.2 :=
      not_and_or.mp (fun h => hf ((isIso_prod_iff Γ Λ).mpr h))
    change M.obj (op a) ⊗[R] N.obj (op b) at z
    change TensorProduct.map (M.map f.1.op).hom (N.map f.2.op).hom z ∈
      Submodule.span R (generators M N x y)
    induction z using TensorProduct.inductionOn with
    | tmul m n => exact Submodule.subset_span ⟨a,b,f.1,f.2,hn,m,n,rfl⟩
    | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,f,g,h,m,n,rfl⟩
    apply map_mem_singularPart (tensor M N) (CategoryTheory.Prod.mkHom f g) _ (m ⊗ₜ[R] n)
    intro he
    exact (not_and_or.mpr h) ((isIso_prod_iff Γ Λ).mp he)

/-- A pure tensor singular in the left factor is singular in the product. -/
theorem singular_left (m : M.obj (op x)) (hm : m ∈ singularPart M x) (n : N.obj (op y)) :
    m ⊗ₜ[R] n ∈ singularPart (tensor M N) (x,y) := by
  rw [singularPart_eq_span]
  refine Submodule.span_induction (p := fun m _ => m ⊗ₜ[R] n ∈
    Submodule.span R (generators M N x y)) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a,f,hf,v,rfl⟩
    exact Submodule.subset_span ⟨a,y,f,𝟙 y,.inl hf,v,n,by simp⟩
  · rw [TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [TensorProduct.add_tmul]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ r ha

/-- A pure tensor singular in the right factor is singular in the product. -/
theorem singular_right (m : M.obj (op x)) (n : N.obj (op y)) (hn : n ∈ singularPart N y) :
    m ⊗ₜ[R] n ∈ singularPart (tensor M N) (x,y) := by
  rw [singularPart_eq_span]
  refine Submodule.span_induction (p := fun n _ => m ⊗ₜ[R] n ∈
    Submodule.span R (generators M N x y)) ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨b,g,hg,w,rfl⟩
    exact Submodule.subset_span ⟨x,b,𝟙 x,g,.inr hg,m,w,by simp⟩
  · rw [TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ r ha

end EIExternal

end TopComb

module

public import TopComb.Algebra.CategoryModules.EIExternalSequence

/-!
# Chapter I, Section 11.C. External tensor products

T. tom Dieck, *Transformation Groups*, pp. 87–88. Right modules are presheaves
of modules. The tensor product on the product category is the objectwise tensor
of the two modules pulled back along the projections. Taking the components of
an endomorphism identifies the action at a pair with the two separate actions.
The binary direct sum in I(11.31) is written as a product of modules.
-/

@[expose] public section

open CategoryTheory Opposite TopComb TopComb.EIExternal
open scoped TensorProduct

universe u

namespace TomDieck

variable {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]
  (x : Γ) (y : Λ)

/-- **Display I.(11.30)** (p. 87). Extending each factor and then tensoring is
naturally isomorphic to extending the external tensor product at the pair. -/
theorem display_I_11_30 (R : Type u) [CommRing R] :
    Nonempty ((inductionFunctor R (pointInclusion x)).prod
      (inductionFunctor R (pointInclusion y)) ⋙ tensorFunctor R Γ Λ ≅
      pointTensorFunctor R x y ⋙ inductionFunctor R (pointInclusion (x,y))) :=
  ⟨extensionNatIso R x y⟩

/-- **I.(11.30) on generators.** The two arrows and the two coefficients are paired. -/
theorem display_I_11_30_generators (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R)
    (B : (PointCat y)ᵒᵖ ⥤ ModuleCat.{u} R) {i : Γ} {k : Λ}
    (f : i ⟶ x) (g : k ⟶ y) (a : Coeff A) (b : Coeff B) :
    (extensionIso A B).hom.app (op (i,k)) (gen A f a ⊗ₜ[R] gen B g b) =
      gen (pointTensor x y A B) (CategoryTheory.Prod.mkHom f g) (a ⊗ₜ[R] b) :=
  extensionIso_hom_gen A B f g a b

variable (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R)

/-- **Display I.(11.31)** (p. 87). The map out of the sum of the two tensors
with one singular factor has image equal to the kernel of the tensor of quotient
maps. The latter is surjective. -/
theorem display_I_11_31 :
    Function.Exact (j M N x y) (projection M N x y) ∧ Function.Surjective (projection M N x y) :=
  exact_sequence M N x y

/-- **Display I.(11.32)** (pp. 87–88). The singular part is spanned by images
of pure tensors under the maps `M(f) ⊗ N(g)` with at least one non-isomorphism.
It is precisely the image of `j`. -/
theorem display_I_11_32 :
    singularPart (tensor M N) (x,y) = Submodule.span R (generators M N x y) ∧
      singularPart (tensor M N) (x,y) = LinearMap.range (j M N x y) :=
  ⟨singularPart_eq_span M N x y, singularPart_eq_range M N x y⟩

variable [IsEICategory Γ] [IsEICategory Λ]

/-- **I.(11.31) as a sequence of right modules at the pair.** -/
theorem display_I_11_31_exact :
    (sequence M N x y).Exact ∧ Epi (projectionMap M N x y) :=
  sequence_exact M N x y

/-- **I.(11.31), conclusion** (p. 88). The two splitting functors commute
with the external tensor product, naturally in both modules. -/
theorem display_I_11_31_splitting (R : Type u) [CommRing R] :
    Nonempty ((splitting R x).prod (splitting R y) ⋙ pointTensorFunctor R x y ≅
      tensorFunctor R Γ Λ ⋙ splitting R (x,y)) :=
  ⟨splittingNatIso R x y⟩

/-- **I.(11.31) on representatives.** The tensor of the two classes goes to
the class of the tensor. -/
theorem display_I_11_31_classes (a : (PointCat (x,y))ᵒᵖ)
    (m : M.obj (op x)) (n : N.obj (op y)) :
    (splittingIso M N x y).hom.app a
      (Submodule.Quotient.mk m ⊗ₜ[R] Submodule.Quotient.mk n) =
        Submodule.Quotient.mk (m ⊗ₜ[R] n) :=
  splittingIso_hom_mk M N x y a m n

end TomDieck

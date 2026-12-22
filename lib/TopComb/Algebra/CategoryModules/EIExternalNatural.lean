module

public import TopComb.Algebra.CategoryModules.EIExternalExtension
public import TopComb.Algebra.CategoryModules.EIExternalExact

/-!
# Naturality of the external comparison isomorphisms

Both comparisons of tom Dieck I(11.30), I(11.31) are isomorphisms of functors
in the two coefficient modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace TopComb.EIExternal

variable {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]

/-- External tensor product as a functor in both arguments. -/
def tensorFunctor (R : Type u) [CommRing R] (Γ Λ : Type u) [SmallCategory Γ] [SmallCategory Λ] :
    ((Γᵒᵖ ⥤ ModuleCat.{u} R) × (Λᵒᵖ ⥤ ModuleCat.{u} R)) ⥤
      (Γ × Λ)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj z := tensor z.1 z.2
  map f := map f.1 f.2
  map_id _ := NatTrans.ext (funext fun _ => ModuleCat.hom_ext TensorProduct.map_id)
  map_comp _ _ := NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (TensorProduct.map_comp _ _ _ _))

variable (R) (x : Γ) (y : Λ)

/-- The external product on right modules at two points. -/
def pointTensorFunctor :
    (((PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) × ((PointCat y)ᵒᵖ ⥤ ModuleCat.{u} R)) ⥤
      (PointCat (x,y))ᵒᵖ ⥤ ModuleCat.{u} R :=
  tensorFunctor R (PointCat x) (PointCat y) ⋙ restrictionFunctor R (pointFactors x y)

/-- The extension comparison is natural in the two coefficient modules. -/
def extensionNatIso :
    (inductionFunctor R (pointInclusion x)).prod (inductionFunctor R (pointInclusion y)) ⋙
      tensorFunctor R Γ Λ ≅
    pointTensorFunctor R x y ⋙ inductionFunctor R (pointInclusion (x,y)) :=
  NatIso.ofComponents (fun z => extensionIso z.1 z.2) (by
    rintro ⟨A,B⟩ ⟨A',B'⟩ k
    refine NatTrans.ext (funext fun z => ModuleCat.hom_ext ?_)
    let α : A ⟶ A' := k.1
    let β : B ⟶ B' := k.2
    let γ : pointTensor x y A B ⟶ pointTensor x y A' B' :=
      Functor.whiskerLeft (pointFactors x y).op (map α β)
    refine tensor_gen_ext A B fun f g a b => ?_
    change combine A' B' z.unop.1 z.unop.2
        (((inductionFunctor R (pointInclusion x)).map α).app (op z.unop.1) (gen A f a) ⊗ₜ[R]
          ((inductionFunctor R (pointInclusion y)).map β).app (op z.unop.2) (gen B g b)) =
      ((inductionFunctor R (pointInclusion (x,y))).map γ).app (op (z.unop.1,z.unop.2))
        (combine A B z.unop.1 z.unop.2 (gen A f a ⊗ₜ[R] gen B g b))
    rw [map_coeff_gen, map_coeff_gen, combine_gen, combine_gen]
    exact (map_coeff_gen (pointTensor x y A B) γ (CategoryTheory.Prod.mkHom f g)
      (a ⊗ₜ[R] b)).symm)

variable [IsEICategory Γ] [IsEICategory Λ]

/-- The splitting comparison is natural in both input modules. -/
def splittingNatIso :
    (splitting R x).prod (splitting R y) ⋙ pointTensorFunctor R x y ≅
      tensorFunctor R Γ Λ ⋙ splitting R (x,y) :=
  NatIso.ofComponents (fun z => splittingIso z.1 z.2 x y) (by
    rintro ⟨M,N⟩ ⟨M',N'⟩ k
    refine NatTrans.ext (funext fun z => ModuleCat.hom_ext ?_)
    refine TensorProduct.ext' fun m n => ?_
    obtain ⟨m', rfl⟩ := (singularPart M x).mkQ_surjective m
    obtain ⟨n', rfl⟩ := (singularPart N y).mkQ_surjective n
    rfl)

end TopComb.EIExternal

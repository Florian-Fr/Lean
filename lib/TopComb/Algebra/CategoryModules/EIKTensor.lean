module

public import TopComb.Algebra.CategoryModules.EIKIrreducible
public import TopComb.Algebra.CategoryModules.EISplittingTheorem

/-!
# Splitting a tensor product and restriction of a point extension

For (11.37), the splitting quotient can be taken in the bimodule factor of a category tensor.
This follows directly from the balanced universal property, without flatness assumptions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ]

namespace CatTensor

section Right

variable (A : Γᵒᵖ ⥤ ModuleCat.{u} R) {B D : Γ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R}

/-- Tensoring with a map on the bimodule factor. -/
def bimoduleMapRight (f : B ⟶ D) : bimodule A B ⟶ bimodule A D where
  app y := ModuleCat.ofHom (mapRight (Functor.whiskerRight f ((evaluation _ _).obj y)))
  naturality y z g := by
    apply ModuleCat.hom_ext
    refine bimodule_ext fun i a b => ?_
    change mapRight _ ((bimodule A B).map g (bimoduleMk A B y i a b)) =
      (bimodule A D).map g (mapRight _ (bimoduleMk A B y i a b))
    rw [bimodule_map_mk]
    unfold bimoduleMk
    erw [mapRight_mk, mapRight_mk]
    refine Eq.trans ?_ (bimodule_map_mk A D g i a _).symm
    exact congrArg (bimoduleMk A D z i a) (ConcreteCategory.congr_hom ((f.app i).naturality g) b)

theorem bimoduleMapRight_mk (f : B ⟶ D) (y : Λᵒᵖ) (i : Γ)
    (a : A.obj (op i)) (b : (B.obj i).obj y) :
    (bimoduleMapRight A f).app y (bimoduleMk A B y i a b) =
      bimoduleMk A D y i a ((f.app i).app y b) :=
  mapRight_mk (Functor.whiskerRight f ((evaluation _ _).obj y)) i a b

/-- Tensoring with an isomorphism on the bimodule factor. -/
def bimoduleIsoRight (e : B ≅ D) : bimodule A B ≅ bimodule A D where
  hom := bimoduleMapRight A e.hom
  inv := bimoduleMapRight A e.inv
  hom_inv_id := fromBimodule_ext fun y i a b => by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, bimoduleMapRight_mk,
      bimoduleMapRight_mk]
    exact congrArg (bimoduleMk A B y i a)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom_inv_id_app i) y) b)
  inv_hom_id := fromBimodule_ext fun y i a b => by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, bimoduleMapRight_mk,
      bimoduleMapRight_mk]
    exact congrArg (bimoduleMk A D y i a)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e.inv_hom_id_app i) y) b)

end Right

section Split

variable [IsEICategory Λ] (A : Γᵒᵖ ⥤ ModuleCat.{u} R) (B : Γ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R)
  (x : Λ)

/-- Apply the splitting quotient to every right factor of the tensor. -/
def splitMap :
    (restrictionFunctor R (pointInclusion x)).obj (bimodule A B) ⟶
      bimodule A (B ⋙ splitting R x) :=
  bimoduleMapRight A (Functor.whiskerLeft B (splittingProjection R x))

theorem splitMap_mk (z : (PointCat x)ᵒᵖ) (i : Γ) (a : A.obj (op i))
    (b : (B.obj i).obj (op x)) :
    (splitMap A B x).app z (bimoduleMk A B (op x) i a b) =
      bimoduleMk A (B ⋙ splitting R x) z i a (Submodule.Quotient.mk b) :=
  bimoduleMapRight_mk A (Functor.whiskerLeft B (splittingProjection R x)) z i a b

/-- This projection kills the singular part of the tensor product. -/
theorem splitMap_zero (z : (PointCat x)ᵒᵖ) (y : Λ) (f : x ⟶ y) (hf : ¬ IsIso f) :
    (bimodule A B).map f.op ≫ (splitMap A B x).app z = 0 := by
  apply ModuleCat.hom_ext
  refine bimodule_ext fun i a b => ?_
  change (splitMap A B x).app z ((bimodule A B).map f.op (bimoduleMk A B (op y) i a b)) = 0
  rw [bimodule_map_mk, splitMap_mk]
  have hz : (Submodule.Quotient.mk ((B.obj i).map f.op b) :
      (B.obj i).obj (op x) ⧸ singularPart (B.obj i) x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (map_mem_singularPart _ f hf b)
  erw [hz, map_zero]

/-- The induced map on the splitting quotient. -/
def splitProjection : (splitting R x).obj (bimodule A B) ⟶ bimodule A (B ⋙ splitting R x) :=
  splittingDesc (splitMap A B x) (splitMap_zero A B x)

theorem splitProjection_mk (z : (PointCat x)ᵒᵖ) (i : Γ) (a : A.obj (op i))
    (b : (B.obj i).obj (op x)) :
    (splitProjection A B x).app z (Submodule.Quotient.mk (bimoduleMk A B (op x) i a b)) =
      bimoduleMk A (B ⋙ splitting R x) z i a (Submodule.Quotient.mk b) :=
  splitMap_mk A B x z i a b

/-- Inserting a fixed left factor descends to the splitting quotient on the right. -/
def splitMk (i : Γ) (a : A.obj (op i)) :
    ((B.obj i).obj (op x) ⧸ singularPart (B.obj i) x) →ₗ[R]
      ((bimodule A B).obj (op x) ⧸ singularPart (bimodule A B) x) :=
  (singularPart (B.obj i) x).mapQ (singularPart (bimodule A B) x)
    (bimoduleMk A B (op x) i a)
    (singularPart_le_comap_app (curryApp A B _ (𝟙 (bimodule A B)) i a) x)

/-- The inverse balanced family sends `a ⊗ [b]` to `[a ⊗ b]`. -/
def splitBalanced (z : (PointCat x)ᵒᵖ) :
    Balanced A ((B ⋙ splitting R x) ⋙ (evaluation _ _).obj z)
      ((bimodule A B).obj (op x) ⧸ singularPart (bimodule A B) x) where
  toFun i :=
    { toFun := splitMk A B x i
      map_add' := fun a b => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        change (singularPart (bimodule A B) x).mkQ (bimoduleMk A B (op x) i (a + b) v) =
          (singularPart (bimodule A B) x).mkQ (bimoduleMk A B (op x) i a v) +
          (singularPart (bimodule A B) x).mkQ (bimoduleMk A B (op x) i b v)
        rw [map_add, LinearMap.add_apply]
        rfl
      map_smul' := fun r a => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        change (singularPart (bimodule A B) x).mkQ (bimoduleMk A B (op x) i (r • a) v) =
          r • (singularPart (bimodule A B) x).mkQ (bimoduleMk A B (op x) i a v)
        rw [map_smul, LinearMap.smul_apply]
        rfl }
  balanced {i j} f a b := by
    obtain ⟨n, rfl⟩ := (singularPart (B.obj i) x).mkQ_surjective b
    exact congrArg (singularPart (bimodule A B) x).mkQ
      (bimoduleMk_balanced A B (op x) f a n)

/-- The inverse map at every object of the point category. -/
def splitInverse (z : (PointCat x)ᵒᵖ) :
    (bimodule A (B ⋙ splitting R x)).obj z →ₗ[R]
      ((bimodule A B).obj (op x) ⧸ singularPart (bimodule A B) x) :=
  lift (splitBalanced A B x z)

theorem splitInverse_mk (z : (PointCat x)ᵒᵖ) (i : Γ) (a : A.obj (op i))
    (b : (B.obj i).obj (op x)) :
    splitInverse A B x z (bimoduleMk A (B ⋙ splitting R x) z i a (Submodule.Quotient.mk b)) =
      Submodule.Quotient.mk (bimoduleMk A B (op x) i a b) :=
  lift_mk (splitBalanced A B x z) i a ((singularPart (B.obj i) x).mkQ b)

theorem splitProjection_isIso : IsIso (splitProjection A B x) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro z
  refine ⟨⟨ModuleCat.ofHom (splitInverse A B x z), ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext
    refine Submodule.linearMap_qext _ (bimodule_ext fun i a b => ?_)
    exact (congrArg (splitInverse A B x z) (splitProjection_mk A B x z i a b)).trans
      (splitInverse_mk A B x z i a b)
  · apply ModuleCat.hom_ext
    refine bimodule_ext fun i a b => ?_
    obtain ⟨n, rfl⟩ := (singularPart (B.obj i) x).mkQ_surjective b
    exact (congrArg ((splitProjection A B x).app z) (splitInverse_mk A B x z i a n)).trans
      (splitProjection_mk A B x z i a n)

/-- The splitting quotient commutes with tensoring on the left. -/
def splitIso :
    (splitting R x).obj (bimodule A B) ≅ bimodule A (B ⋙ splitting R x) := by
  have := splitProjection_isIso A B x
  exact asIso (splitProjection A B x)

end Split

end CatTensor

section Restriction

variable [IsEICategory Γ] [IsEICategory Λ] (F : Γ ⥤ Λ) (x : Γ)

/-- **(11.37)** Splitting the restriction of the extension at `y` tensors its coefficient module
with the bimodule of irreducible arrows from `F x` to `y`. -/
def splittingRestrictionExtensionIso (y : Λ) (A : (PointCat y)ᵒᵖ ⥤ ModuleCat.{u} R) :
    (splitting R x).obj ((restrictionFunctor R F).obj
      ((inductionFunctor R (pointInclusion y)).obj A)) ≅
      CatTensor.bimodule A (irreducibleBimodule R F x y) :=
  CatTensor.splitIso A (indBimodule R (pointInclusion y) ⋙ restrictionFunctor R F) x ≪≫
    CatTensor.bimoduleIsoRight A (splittingRestrictionYonedaIso R F x y)

/-- **(11.37)** The splitting of the restriction of a projective of finite type is the sum
of the tensor contributions of its individual point splittings. -/
theorem splitting_restriction {M : Λᵒᵖ ⥤ ModuleCat.{u} R}
    (hM : IsFiniteTypeCategoryModule M) (hP : Projective M) {ι : Type u} (v : ι → Λ)
    (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Λ, ∃ i, Nonempty (v i ≅ z)) :
    Nonempty ((splitting R x).obj ((restrictionFunctor R F).obj M) ≅
      ∐ (fun i => CatTensor.bimodule ((splitting R (v i)).obj M)
        (irreducibleBimodule R F x (v i)))) := by
  obtain ⟨d⟩ := hM.decomposition_all hP v unique covers
  let U := restrictionFunctor R F
  let S := splitting R x
  let H := fun i => pointSummand M (v i)
  refine ⟨S.mapIso (U.mapIso d ≪≫ PreservesCoproduct.iso U H) ≪≫
    PreservesCoproduct.iso S (fun i => U.obj (H i)) ≪≫ ?_⟩
  exact Limits.Sigma.mapIso fun i => splittingRestrictionExtensionIso F x (v i) _

end Restriction

end TopComb

module

public import TopComb.Algebra.CategoryModules.EIRestrictionOrbits
public import TopComb.Algebra.CategoryModules.EIKTensor

/-!
# Restriction on K-groups

T. tom Dieck, *Transformation Groups*, I.11.C, (11.42) and the restriction half of (11.43).
The Whitehead relation follows from the signed permutation calculation in each splitting
coordinate. The matrix entry at `(x,y)` tensors with the irreducible-arrow bimodule.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {F : Γ ⥤ Λ}

instance restriction_additive (F : Γ ⥤ Λ) : (restrictionFunctor R F).Additive where
  map_add := rfl

/-- Restrict the module and its automorphism simultaneously. -/
def EIKGenerator.restrict (h : KAdmissible F) (A : EIKGenerator k R Λ) : EIKGenerator k R Γ where
  obj := (restrictionFunctor R F).obj A.obj
  finite := h.restriction_finitelyGenerated A.finite
  projective := h.restriction_projective A.projective
  free hk := h.restriction_free (A.free hk)
  aut := (restrictionFunctor R F).mapIso A.aut
  trivial hk := by rw [Functor.mapIso_hom, A.trivial hk, (restrictionFunctor R F).map_id]

namespace EIKGroup

variable [IsEICategory Γ] [IsEICategory Λ]

omit [IsEICategory Λ] in
/-- The splitting coordinates detect zero. -/
theorem eq_zero_of_splitAt (a : EIKGroup k R Γ) (h : ∀ x, splitAt k R x a = 0) :
    a = 0 := by
  classical
  let v := (fromSkeleton Γ).obj
  have hv (i j : Skeleton Γ) (e : Nonempty (v i ≅ v j)) : i = j := by
    simpa [v, toSkeleton_fromSkeleton_obj] using toSkeleton_eq_toSkeleton_iff.mpr e
  have sv (x : Γ) : ∃ i, Nonempty (v i ≅ x) :=
    ⟨toSkeleton x, toSkeleton_eq_toSkeleton_iff.mp (toSkeleton_fromSkeleton_obj _)⟩
  apply (extensionEquiv k R v hv sv).symm.injective
  apply DirectSum.ext
  intro i
  rw [extensionEquiv_symm_apply, h, map_zero, DirectSum.zero_apply]

variable (h : KAdmissible F)

/-- Even though restriction of a signed representable automorphism need not be a single
signed representable automorphism, its class vanishes in every Whitehead coordinate. -/
theorem restrict_signed_zero (A : EIKGenerator k R Λ) (hw : k.isWhitehead) (ha : A.signed) :
    cls (A.restrict h) = 0 := by
  apply eq_zero_of_splitAt
  intro x
  unfold splitAt
  rw [map_cls]
  obtain ⟨y, b, e, he⟩ := ha
  let D := (A.restrict h).map (splitting_preservesFreeGenerators R x)
  let T := restrictionFunctor R F ⋙ splitting R x
  let d : T.obj (freeYoneda R y) ≅ irreducibleModule R F x y :=
    (splittingRestrictionYonedaIso R F x y).app (pointObj y)
  let B := (freeYonedaFunctor R Λ).map b.hom
  let P : irreducibleModule R F x y ⟶ irreducibleModule R F x y :=
    (irreducibleBimodule R F x y).map (pointAuto b).hom
  have hn : T.map B ≫ d.hom = d.hom ≫ P :=
    (splittingRestrictionYonedaIso R F x y).hom.naturality (pointAuto b).hom
  let E : T.obj A.obj ≅ irreducibleModule R F x y := T.mapIso e ≪≫ d
  have hp : T.map A.aut.hom ≫ E.hom = E.hom ≫ P ∨
      T.map A.aut.hom ≫ E.hom = -(E.hom ≫ P) := by
    change T.map A.aut.hom ≫ T.map e.hom ≫ d.hom = (T.map e.hom ≫ d.hom) ≫ P ∨
      T.map A.aut.hom ≫ T.map e.hom ≫ d.hom = -((T.map e.hom ≫ d.hom) ≫ P)
    rcases he with he | he
    · left
      rw [← Category.assoc, ← T.map_comp, he, T.map_comp, Category.assoc, hn, Category.assoc]
    · right
      rw [← Category.assoc, ← T.map_comp, he, T.map_neg, T.map_comp, Preadditive.neg_comp,
        Category.assoc, hn, Category.assoc]
  refine cls_signed_post x y h hw D E.symm b ?_
  change E.inv ≫ T.map A.aut.hom = P ≫ E.inv ∨ E.inv ≫ T.map A.aut.hom = -(P ≫ E.inv)
  rcases hp with hp | hp
  · left
    rw [← cancel_mono E.hom, Category.assoc, hp, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · right
    rw [← cancel_mono E.hom, Category.assoc, hp, Preadditive.comp_neg, Iso.inv_hom_id_assoc,
      Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem restriction_relations (r : FreeAbelianGroup (EIKGenerator k R Λ)) (hr : EIKRelation r) :
    FreeAbelianGroup.lift (fun A => cls (A.restrict h)) r = 0 := by
  let U := restrictionFunctor R F
  cases hr with
  | iso A B e he =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    refine cls_iso (A := A.restrict h) (B := B.restrict h) (U.mapIso e) ?_
    exact (U.map_comp _ _).symm.trans ((congrArg U.map he).trans (U.map_comp _ _))
  | zero A hz =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact cls_zero (A := A.restrict h) (U.map_isZero hz)
  | split A B C i p hip hs hi hp =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    refine cls_split (A := A.restrict h) (B := B.restrict h) (C := C.restrict h)
      (i := U.map i) (p := U.map p)
      (hip := (U.map_comp _ _).symm.trans ((congrArg U.map hip).trans (U.map_zero _ _)))
      (hs.map U) ?_ ?_
    · exact (U.map_comp _ _).symm.trans ((congrArg U.map hi).trans (U.map_comp _ _))
    · exact (U.map_comp _ _).symm.trans ((congrArg U.map hp).trans (U.map_comp _ _))
  | reduced A hk hf =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact relation (.reduced (A.restrict h) hk (h.restriction_free hf))
  | compose A hk a =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact cls_compose (A.restrict h) hk (U.mapIso a)
  | signed A hk ha =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact restrict_signed_zero h A hk ha
  | identity A hk he =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact relation (.identity (A.restrict h) hk ((congrArg U.map he).trans (U.map_id _)))

variable (k R) in
/-- **(11.42)** Restriction acts on all seven groups. -/
def restrictionMap : EIKGroup k R Λ →+ EIKGroup k R Γ :=
  lift (fun A => cls (A.restrict h)) (restriction_relations h)

@[simp]
theorem restrictionMap_cls (A : EIKGenerator k R Λ) :
    restrictionMap k R h (cls A) = cls (A.restrict h) :=
  lift_cls _ _ _

end EIKGroup

namespace CatTensor

/-- Naturality in the left tensor factor of the splitting isomorphism. -/
theorem splitIso_natural [IsEICategory Λ] {A A' : Γᵒᵖ ⥤ ModuleCat.{u} R}
    (B : Γ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R) (x : Λ) (f : A ⟶ A') :
    (splitting R x).map (bimoduleMapLeft A B f) ≫ (splitIso A' B x).hom =
      (splitIso A B x).hom ≫ bimoduleMapLeft A (B ⋙ splitting R x) f := by
  ext z : 2
  apply ModuleCat.hom_ext
  refine Submodule.linearMap_qext _ (bimodule_ext fun i a b => ?_)
  change (splitProjection A' B x).app z (Submodule.Quotient.mk
      ((bimoduleMapLeft A B f).app (op x) (bimoduleMk A B (op x) i a b))) =
    (bimoduleMapLeft A (B ⋙ splitting R x) f).app z
      ((splitProjection A B x).app z (Submodule.Quotient.mk (bimoduleMk A B (op x) i a b)))
  erw [bimoduleMapLeft_app_mk, splitProjection_mk, splitProjection_mk, bimoduleMapLeft_app_mk]

/-- A map of right factors commutes with every map of left factors. -/
theorem bimoduleIsoRight_natural {A A' : Γᵒᵖ ⥤ ModuleCat.{u} R}
    {B D : Γ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R} (e : B ≅ D) (f : A ⟶ A') :
    bimoduleMapLeft A B f ≫ (bimoduleIsoRight A' e).hom =
      (bimoduleIsoRight A e).hom ≫ bimoduleMapLeft A D f := by
  apply fromBimodule_ext
  intro z i a b
  change (bimoduleMapRight A' e.hom).app z
      ((bimoduleMapLeft A B f).app z (bimoduleMk A B z i a b)) =
    (bimoduleMapLeft A D f).app z ((bimoduleMapRight A e.hom).app z (bimoduleMk A B z i a b))
  rw [bimoduleMapLeft_app_mk, bimoduleMapRight_mk, bimoduleMapRight_mk, bimoduleMapLeft_app_mk]

end CatTensor

section Matrix

variable [IsEICategory Γ] [IsEICategory Λ]

/-- The computation of (11.37) respects arbitrary changes of the coefficient module. -/
theorem splittingRestrictionExtension_natural (F : Γ ⥤ Λ) (x : Γ) (y : Λ)
    {A A' : (PointCat y)ᵒᵖ ⥤ ModuleCat.{u} R} (f : A ⟶ A') :
    (splitting R x).map ((restrictionFunctor R F).map
      ((inductionFunctor R (pointInclusion y)).map f)) ≫
      (splittingRestrictionExtensionIso F x y A').hom =
    (splittingRestrictionExtensionIso F x y A).hom ≫
      CatTensor.bimoduleMapLeft A (irreducibleBimodule R F x y) f := by
  let B := indBimodule R (pointInclusion y) ⋙ restrictionFunctor R F
  let e := splittingRestrictionYonedaIso R F x y
  change (splitting R x).map (CatTensor.bimoduleMapLeft A B f) ≫
      (CatTensor.splitIso A' B x).hom ≫ (CatTensor.bimoduleIsoRight A' e).hom =
    ((CatTensor.splitIso A B x).hom ≫ (CatTensor.bimoduleIsoRight A e).hom) ≫ _
  have hn := CatTensor.splitIso_natural B x f
  have hm := CatTensor.bimoduleIsoRight_natural e f
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (CatTensor.bimoduleIsoRight A' e).hom) hn).trans
    ((Category.assoc _ _ _).trans ((congrArg ((CatTensor.splitIso A B x).hom ≫ ·) hm).trans
      (Category.assoc _ _ _).symm)))

namespace EIKGroup

variable (h : KAdmissible F)

variable (k R) in
/-- Entry `(x,y)` of the restriction matrix. -/
def restrictionEntry (x : Γ) (y : Λ) :
    EIKGroup k R (PointCat y) →+ EIKGroup k R (PointCat x) :=
  (splitAt k R x).comp ((restrictionMap k R h).comp (extension k R y))

/-- **(11.43)** The entry is induced on generators by tensoring with the irreducible-arrow
bimodule, carrying the automorphism `a` to `a ⊗ 1`. -/
theorem restrictionEntry_tensor (x : Γ) (y : Λ) (A : EIKGenerator k R (PointCat y)) :
    ∃ (B : EIKGenerator k R (PointCat x))
      (e : B.obj ≅ CatTensor.bimodule A.obj (irreducibleBimodule R F x y)),
      restrictionEntry k R h x y (cls A) = cls B ∧
      B.aut.hom ≫ e.hom =
        e.hom ≫ CatTensor.bimoduleMapLeft A.obj (irreducibleBimodule R F x y) A.aut.hom := by
  let D := A.map (induction_preservesFreeGenerators R (pointInclusion y))
  let B := (D.restrict h).map (splitting_preservesFreeGenerators R x)
  refine ⟨B, splittingRestrictionExtensionIso F x y A.obj, ?_,
    splittingRestrictionExtension_natural F x y A.aut.hom⟩
  unfold restrictionEntry splitAt extension
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_cls, restrictionMap_cls, map_cls]

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (v : ι → Γ) (w : κ → Λ)
  (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z))

variable (k R) in
/-- The restriction matrix on the direct sums. Each column has finite support elementwise,
as it is the splitting of a restricted class. -/
def restrictionMatrix : pointSum k R w →+ pointSum k R v :=
  DirectSum.toAddMonoid fun j => (extensionEquiv k R v hv sv).symm.toAddMonoidHom.comp
    ((restrictionMap k R h).comp (extension k R (w j)))

theorem restrictionMatrix_of (i : ι) (j : κ) (a : EIKGroup k R (PointCat (w j))) :
    restrictionMatrix k R h v w hv sv
        (DirectSum.of (fun l => EIKGroup k R (PointCat (w l))) j a) i =
      restrictionEntry k R h (v i) (w j) a := by
  unfold restrictionMatrix
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    extensionEquiv_symm_apply]
  rfl

theorem restrictionMatrix_commutes (a : pointSum k R w) :
    extensionSum k R v (restrictionMatrix k R h v w hv sv a) =
      restrictionMap k R h (extensionSum k R w a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j z =>
    unfold restrictionMatrix
    rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, extensionSum_of]
    exact (extensionEquiv k R v hv sv).apply_symm_apply _
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **(11.43), restriction.** Under the two splittings, the restriction homomorphism is given
by the matrix of tensor functors in (11.37). -/
theorem restrictionMatrix_coordinates
    (hw : ∀ i j, Nonempty (w i ≅ w j) → i = j) (sw : ∀ z : Λ, ∃ j, Nonempty (w j ≅ z))
    (a : EIKGroup k R Λ) :
    (extensionEquiv k R v hv sv).symm (restrictionMap k R h a) =
      restrictionMatrix k R h v w hv sv ((extensionEquiv k R w hw sw).symm a) := by
  apply (extensionEquiv k R v hv sv).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg (restrictionMap k R h)
    ((extensionEquiv k R w hw sw).apply_symm_apply a)).symm.trans
      (restrictionMatrix_commutes h v w hv sv _).symm

end EIKGroup

end Matrix

end TopComb

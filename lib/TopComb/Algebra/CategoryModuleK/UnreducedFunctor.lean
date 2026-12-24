module

public import TopComb.Algebra.CategoryModuleK.Unreduced
public import TopComb.Algebra.CategoryModules.EIKInduction
public import TopComb.Algebra.CategoryModules.EIRestrictionKTheory

/-!
# Splitting, induction and restriction for the unreduced groups `K₁` and `Wh`

Let `K(RΓ)` be one of the groups `K₁(RΓ)` and `Wh(RΓ)` of (11.26) and (11.27) of Chapter I of
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), with the relations printed there. By
`UnreducedKGroup.prodReduced` it is the sum of the reduced group and of `K₀(RΓ, free)`, and the
results on these two groups give the corresponding results for `K(RΓ)`:

* `UnreducedKGroup.map`: functoriality;
* `UnreducedKGroup.extensionEquiv`: the splitting (11.29) over an EI-category;
* `UnreducedKGroup.inductionMap`, `UnreducedKGroup.inductionMap_extension`,
  `UnreducedKGroup.inductionMatrix_coordinates`: induction, (11.33), (11.41) and (11.43);
* `UnreducedKGroup.restrictionMap`, `UnreducedKGroup.restrictionMatrix_coordinates`: restriction
  along admissible functors, (11.42) and (11.43).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {w : UnreducedKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ]

namespace UnreducedKGroup

open EIKGenerator

section ProdMap

variable {Θ : Type u} [SmallCategory Θ]

/-- The homomorphism which corresponds to a homomorphism of the reduced groups and one of the groups
`K₀(free)` under the splitting `prodReduced`. -/
def prodMap (f : EIKGroup w.toKind R Γ →+ EIKGroup w.toKind R Λ)
    (g : categoryFreeKZero R Γ →+ categoryFreeKZero R Λ) :
    UnreducedKGroup w R Γ →+ UnreducedKGroup w R Λ :=
  (prodReduced w R Λ).symm.toAddMonoidHom.comp
    ((f.prodMap g).comp (prodReduced w R Γ).toAddMonoidHom)

variable (f : EIKGroup w.toKind R Γ →+ EIKGroup w.toKind R Λ)
  (g : categoryFreeKZero R Γ →+ categoryFreeKZero R Λ)

theorem toReduced_prodMap (a : UnreducedKGroup w R Γ) :
    toReduced w R Λ (prodMap f g a) = f (toReduced w R Γ a) :=
  congrArg Prod.fst ((prodReduced w R Λ).apply_symm_apply
    (f (toReduced w R Γ a), g (toFree w R Γ a)))

theorem toFree_prodMap (a : UnreducedKGroup w R Γ) :
    toFree w R Λ (prodMap f g a) = g (toFree w R Γ a) :=
  congrArg Prod.snd ((prodReduced w R Λ).apply_symm_apply
    (f (toReduced w R Γ a), g (toFree w R Γ a)))

/-- The value of `prodMap` on the class of an automorphism. -/
theorem prodMap_cls {A : EIKGenerator w.toKind R Γ} {B : EIKGenerator w.toKind R Λ}
    (hf : f (EIKGroup.cls A) = EIKGroup.cls B)
    (hg : g (EIKGroup.cls (A.baseGen w.requiresFree_toKind)) =
      EIKGroup.cls (B.baseGen w.requiresFree_toKind)) :
    prodMap f g (cls A) = cls B :=
  ext_prodReduced (by rw [toReduced_prodMap, toReduced_cls, toReduced_cls, hf])
    (by rw [toFree_prodMap, toFree_cls, toFree_cls, hg])

theorem prodMap_ofFree (a : categoryFreeKZero R Γ) :
    prodMap (w := w) f g (ofFree w R Γ a) = ofFree w R Λ (g a) :=
  ext_prodReduced (by rw [toReduced_prodMap, toReduced_ofFree, toReduced_ofFree, map_zero])
    (by rw [toFree_prodMap, toFree_ofFree, toFree_ofFree])

theorem prodMap_ofReduced (a : EIKGroup w.toKind R Γ) :
    prodMap f g (ofReduced w R Γ a) = ofReduced w R Λ (f a) :=
  ext_prodReduced (by rw [toReduced_prodMap, toReduced_ofReduced, toReduced_ofReduced])
    (by rw [toFree_prodMap, toFree_ofReduced, toFree_ofReduced, map_zero])

end ProdMap

section Map

variable {T : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (Λᵒᵖ ⥤ ModuleCat.{u} R)} [T.Additive]
  (h : PreservesFreeGenerators T) (ht : PreservesRepresentableAutos T)

/-- An additive functor which preserves free, finitely generated modules and maps the automorphisms
of representable modules given by automorphisms of objects to such automorphisms induces a
homomorphism `[f] ↦ [T f]` of the groups `K₁` and `Wh`. -/
def map : UnreducedKGroup w R Γ →+ UnreducedKGroup w R Λ :=
  prodMap (EIKGroup.map h ht) (EIKGroup.map h ht)

@[simp]
theorem map_cls (A : EIKGenerator w.toKind R Γ) : map h ht (cls A) = cls (A.map h) := by
  refine prodMap_cls _ _ (EIKGroup.map_cls h ht A) ((EIKGroup.map_cls h ht _).trans ?_)
  exact EIKGroup.cls_iso (A := (A.baseGen w.requiresFree_toKind).map h)
    (B := (A.map h).baseGen w.requiresFree_toKind) (Iso.refl _)
    ((Category.comp_id _).trans ((T.map_id _).trans (Category.comp_id _).symm))

end Map

/-! ### The splitting over an EI-category -/

section Splitting

variable [IsEICategory Γ]

variable (w R) in
omit [IsEICategory Γ] in
/-- The homomorphism `K(E_x) : K(R[x]) → K(RΓ)`. -/
def extension (x : Γ) : UnreducedKGroup w R (PointCat x) →+ UnreducedKGroup w R Γ :=
  map (induction_preservesFreeGenerators R (pointInclusion x))
    (induction_preservesRepresentableAutos R (pointInclusion x))

variable (w R) in
/-- The homomorphism `K(S_x) : K(RΓ) → K(R[x])`. -/
def splitAt (x : Γ) : UnreducedKGroup w R Γ →+ UnreducedKGroup w R (PointCat x) :=
  map (splitting_preservesFreeGenerators R x) (splitting_preservesRepresentableAutos R x)

@[simp]
theorem splitAt_extension (x : Γ) (a : UnreducedKGroup w R (PointCat x)) :
    splitAt w R x (extension w R x a) = a :=
  ext_prodReduced
    (((toReduced_prodMap _ _ _).trans (congrArg _ (toReduced_prodMap _ _ _))).trans
      (EIKGroup.splitAt_extension x _))
    (((toFree_prodMap _ _ _).trans (congrArg _ (toFree_prodMap _ _ _))).trans
      (EIKGroup.splitAt_extension x _))

theorem splitAt_extension_other {x y : Γ} (h : IsEmpty (y ≅ x))
    (a : UnreducedKGroup w R (PointCat x)) : splitAt w R y (extension w R x a) = 0 :=
  ext_prodReduced
    ((((toReduced_prodMap _ _ _).trans (congrArg _ (toReduced_prodMap _ _ _))).trans
      (EIKGroup.splitAt_extension_other h _)).trans (map_zero _).symm)
    ((((toFree_prodMap _ _ _).trans (congrArg _ (toFree_prodMap _ _ _))).trans
      (EIKGroup.splitAt_extension_other h _)).trans (map_zero _).symm)

variable {ι : Type u} (v : ι → Γ)

variable (w R) in
omit [IsEICategory Γ] in
/-- The direct sum of the groups `K(R[v i])`. -/
abbrev pointSum := DirectSum ι fun i => UnreducedKGroup w R (PointCat (v i))

variable [DecidableEq ι]

variable (w R) in
omit [IsEICategory Γ] in
/-- The sum `K(E)` of the homomorphisms `K(E_x)`. -/
def extensionSum : pointSum w R v →+ UnreducedKGroup w R Γ :=
  DirectSum.toAddMonoid fun i => extension w R (v i)

omit [IsEICategory Γ] in
@[simp]
theorem extensionSum_of (i : ι) (a : UnreducedKGroup w R (PointCat (v i))) :
    extensionSum w R v (DirectSum.of (fun j => UnreducedKGroup w R (PointCat (v j))) i a) =
      extension w R (v i) a :=
  DirectSum.toAddMonoid_of (fun j => extension w R (v j)) i a

theorem splitAt_extensionSum (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (i : ι) (a : pointSum w R v) : splitAt w R (v i) (extensionSum w R v a) = a i := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
  | of j z =>
    rw [extensionSum_of]
    by_cases hij : i = j
    · subst j
      rw [splitAt_extension, DirectSum.of_eq_same]
    · rw [splitAt_extension_other (y := v i) (x := v j)
        ⟨fun e => hij (unique _ _ ⟨e⟩)⟩, DirectSum.of_eq_of_ne _ _ _ hij]
  | add a b ha hb => rw [map_add, map_add, ha, hb, DirectSum.add_apply]

theorem extensionSum_injective (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j) :
    Function.Injective (extensionSum w R v) := fun a b hab => DirectSum.ext fun i => by
  rw [← splitAt_extensionSum v unique i a, ← splitAt_extensionSum v unique i b, hab]

theorem extensionSum_surjective (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) :
    Function.Surjective (extensionSum w R v) := by
  have h1 (p : EIKGroup.pointSum w.toKind R v) :
      ofReduced w R Γ (EIKGroup.extensionSum w.toKind R v p) ∈ (extensionSum w R v).range := by
    induction p using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | of i z =>
      refine ⟨DirectSum.of (fun j => UnreducedKGroup w R (PointCat (v j))) i
        (ofReduced w R _ z), ?_⟩
      rw [extensionSum_of, EIKGroup.extensionSum_of]
      exact prodMap_ofReduced _ _ z
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  have h2 (p : EIKGroup.pointSum .free R v) :
      ofFree w R Γ (EIKGroup.extensionSum .free R v p) ∈ (extensionSum w R v).range := by
    induction p using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | of i z =>
      refine ⟨DirectSum.of (fun j => UnreducedKGroup w R (PointCat (v j))) i
        (ofFree w R _ z), ?_⟩
      rw [extensionSum_of, EIKGroup.extensionSum_of]
      exact prodMap_ofFree _ _ z
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  intro a
  obtain ⟨p, hp⟩ := EIKGroup.extensionSum_surjective v covers (toReduced w R Γ a)
  obtain ⟨q, hq⟩ := EIKGroup.extensionSum_surjective v covers (toFree w R Γ a)
  rw [← ofReduced_add_ofFree a, ← hp, ← hq]
  exact add_mem (h1 p) (h2 q)

variable (w R) in
/-- **(11.29)** The sum of the extension homomorphisms is an isomorphism
`⊕_x K(R[x]) ≅ K(RΓ)` for the groups `K₁` and `Wh` with the relations of (11.26) and (11.27). -/
def extensionEquiv (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) :
    pointSum w R v ≃+ UnreducedKGroup w R Γ :=
  AddEquiv.ofBijective (extensionSum w R v)
    ⟨extensionSum_injective v unique, extensionSum_surjective v covers⟩

/-- **(11.29)** The inverse isomorphism has the coordinates `K(S_x)`. -/
theorem extensionEquiv_symm_apply (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) (a : UnreducedKGroup w R Γ) (i : ι) :
    (extensionEquiv w R v unique covers).symm a i = splitAt w R (v i) a := by
  rw [← splitAt_extensionSum v unique i ((extensionEquiv w R v unique covers).symm a)]
  exact congrArg (splitAt w R (v i)) ((extensionEquiv w R v unique covers).apply_symm_apply _)

end Splitting

/-! ### Induction -/

section Induction

variable (w R) in
/-- **(11.41)** The homomorphism `K(Ind_F) : K(RΓ) → K(RΛ)`. -/
def inductionMap (F : Γ ⥤ Λ) : UnreducedKGroup w R Γ →+ UnreducedKGroup w R Λ :=
  map (induction_preservesFreeGenerators R F) (induction_preservesRepresentableAutos R F)

@[simp]
theorem inductionMap_cls (F : Γ ⥤ Λ) (A : EIKGenerator w.toKind R Γ) :
    inductionMap w R F (cls A) = cls (A.map (induction_preservesFreeGenerators R F)) :=
  map_cls _ _ A

/-- **(11.33)** Induction commutes with extension: `Ind_F E_x = E_y Ind_{F_x}` for `F x ≅ y`. -/
theorem inductionMap_extension (F : Γ ⥤ Λ) {x : Γ} {y : Λ} (e : F.obj x ≅ y)
    (a : UnreducedKGroup w R (PointCat x)) :
    inductionMap w R F (extension w R x a) =
      extension w R y (inductionMap w R (pointFunctor F e) a) :=
  ext_prodReduced
    (((toReduced_prodMap _ _ _).trans (congrArg _ (toReduced_prodMap _ _ _))).trans
      ((EIKGroup.inductionMap_extension F e _).trans
        ((toReduced_prodMap _ _ _).trans (congrArg _ (toReduced_prodMap _ _ _))).symm))
    (((toFree_prodMap _ _ _).trans (congrArg _ (toFree_prodMap _ _ _))).trans
      ((EIKGroup.inductionMap_extension F e _).trans
        ((toFree_prodMap _ _ _).trans (congrArg _ (toFree_prodMap _ _ _))).symm))

/-- **(11.34)** The splitting `S_y` of a class which is induced from `x` with `F x ≅ y`. -/
theorem splitAt_inductionMap_extension [IsEICategory Λ] (F : Γ ⥤ Λ) {x : Γ} {y : Λ}
    (e : F.obj x ≅ y) (a : UnreducedKGroup w R (PointCat x)) :
    splitAt w R y (inductionMap w R F (extension w R x a)) =
      inductionMap w R (pointFunctor F e) a := by
  rw [inductionMap_extension F e, splitAt_extension]

/-- **(11.34)** The splitting `S_y` of a class which is induced from `x` is zero if `F x` is not
isomorphic to `y`. -/
theorem splitAt_inductionMap_extension_other [IsEICategory Λ] (F : Γ ⥤ Λ) {x : Γ} {y : Λ}
    (h : IsEmpty (F.obj x ≅ y)) (a : UnreducedKGroup w R (PointCat x)) :
    splitAt w R y (inductionMap w R F (extension w R x a)) = 0 := by
  rw [inductionMap_extension F (Iso.refl _),
    splitAt_extension_other ⟨fun e => h.false e.symm⟩]

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (F : Γ ⥤ Λ) (v : ι → Γ) (z : κ → Λ) (d : ι → κ) (e : ∀ i, F.obj (v i) ≅ z (d i))

variable (w R) in
/-- The matrix of `K(Ind_F)`: the column of `x = v i` has the entry `K(Ind_{F_x})` in the row of the
class of `F x`, and zeros otherwise. -/
def inductionMatrix : pointSum w R v →+ pointSum w R z :=
  DirectSum.toAddMonoid fun i =>
    (DirectSum.of (fun j => UnreducedKGroup w R (PointCat (z j))) (d i)).comp
      (inductionMap w R (pointFunctor F (e i)))

@[simp]
theorem inductionMatrix_of (i : ι) (a : UnreducedKGroup w R (PointCat (v i))) :
    inductionMatrix w R F v z d e
        (DirectSum.of (fun j => UnreducedKGroup w R (PointCat (v j))) i a) =
      DirectSum.of (fun j => UnreducedKGroup w R (PointCat (z j))) (d i)
        (inductionMap w R (pointFunctor F (e i)) a) := by
  unfold inductionMatrix
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]

/-- **(11.43)(i)** for the extension homomorphisms. -/
theorem inductionMatrix_commutes (a : pointSum w R v) :
    extensionSum w R z (inductionMatrix w R F v z d e a) =
      inductionMap w R F (extensionSum w R v a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i b => rw [inductionMatrix_of, extensionSum_of, extensionSum_of,
      inductionMap_extension F (e i)]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **(11.43)(i)** In the coordinates of the splittings `K(Ind_F)` is given by the matrix
`inductionMatrix`. -/
theorem inductionMatrix_coordinates [IsEICategory Γ] [IsEICategory Λ]
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ x : Γ, ∃ i, Nonempty (v i ≅ x))
    (hz : ∀ i j, Nonempty (z i ≅ z j) → i = j) (sz : ∀ y : Λ, ∃ i, Nonempty (z i ≅ y))
    (a : UnreducedKGroup w R Γ) :
    (extensionEquiv w R z hz sz).symm (inductionMap w R F a) =
      inductionMatrix w R F v z d e ((extensionEquiv w R v hv sv).symm a) := by
  apply (extensionEquiv w R z hz sz).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg (inductionMap w R F)
    ((extensionEquiv w R v hv sv).apply_symm_apply a)).symm.trans
      (inductionMatrix_commutes F v z d e _).symm

end Induction

/-! ### Restriction -/

section Restriction

variable [IsEICategory Γ] [IsEICategory Λ] {F : Γ ⥤ Λ} (h : KAdmissible F)

variable (w R) in
/-- **(11.42)** The homomorphism `K(Res_F) : K(RΛ) → K(RΓ)` for an admissible functor `F`. -/
def restrictionMap : UnreducedKGroup w R Λ →+ UnreducedKGroup w R Γ :=
  prodMap (EIKGroup.restrictionMap w.toKind R h) (EIKGroup.restrictionMap .free R h)

@[simp]
theorem restrictionMap_cls (A : EIKGenerator w.toKind R Λ) :
    restrictionMap w R h (cls A) = cls (A.restrict h) := by
  refine prodMap_cls _ _ (EIKGroup.restrictionMap_cls h A)
    ((EIKGroup.restrictionMap_cls h _).trans ?_)
  exact EIKGroup.cls_iso (A := (A.baseGen w.requiresFree_toKind).restrict h)
    (B := (A.restrict h).baseGen w.requiresFree_toKind) (Iso.refl _)
    ((Category.comp_id _).trans (((restrictionFunctor R F).map_id _).trans
      (Category.comp_id _).symm))

variable (w R) in
/-- The entry `K(S_x Res_F E_y)` of the matrix of `K(Res_F)`. -/
def restrictionEntry (x : Γ) (y : Λ) :
    UnreducedKGroup w R (PointCat y) →+ UnreducedKGroup w R (PointCat x) :=
  (splitAt w R x).comp ((restrictionMap w R h).comp (extension w R y))

/-- **(11.43)(ii)** The entry at `(x, y)` is given by the tensor product with the bimodule
`R Irr(x, y)` of the irreducible arrows, `[f] ↦ [f ⊗ 1]`. -/
theorem restrictionEntry_tensor (x : Γ) (y : Λ) (A : EIKGenerator w.toKind R (PointCat y)) :
    ∃ (B : EIKGenerator w.toKind R (PointCat x))
      (e : B.obj ≅ CatTensor.bimodule A.obj (irreducibleBimodule R F x y)),
      restrictionEntry w R h x y (cls A) = cls B ∧
      B.aut.hom ≫ e.hom =
        e.hom ≫ CatTensor.bimoduleMapLeft A.obj (irreducibleBimodule R F x y) A.aut.hom := by
  refine ⟨((A.map (induction_preservesFreeGenerators R (pointInclusion y))).restrict h).map
    (splitting_preservesFreeGenerators R x), splittingRestrictionExtensionIso F x y A.obj, ?_,
    splittingRestrictionExtension_natural F x y A.aut.hom⟩
  unfold restrictionEntry splitAt extension
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_cls, restrictionMap_cls, map_cls]

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ] (v : ι → Γ) (z : κ → Λ)
  (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ x : Γ, ∃ i, Nonempty (v i ≅ x))

variable (w R) in
/-- The matrix of `K(Res_F)`, with the entries `restrictionEntry`. -/
def restrictionMatrix : pointSum w R z →+ pointSum w R v :=
  DirectSum.toAddMonoid fun j => (extensionEquiv w R v hv sv).symm.toAddMonoidHom.comp
    ((restrictionMap w R h).comp (extension w R (z j)))

theorem restrictionMatrix_of (i : ι) (j : κ) (a : UnreducedKGroup w R (PointCat (z j))) :
    restrictionMatrix w R h v z hv sv
        (DirectSum.of (fun l => UnreducedKGroup w R (PointCat (z l))) j a) i =
      restrictionEntry w R h (v i) (z j) a := by
  unfold restrictionMatrix
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    extensionEquiv_symm_apply]
  rfl

theorem restrictionMatrix_commutes (a : pointSum w R z) :
    extensionSum w R v (restrictionMatrix w R h v z hv sv a) =
      restrictionMap w R h (extensionSum w R z a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j b =>
    unfold restrictionMatrix
    rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, extensionSum_of]
    exact (extensionEquiv w R v hv sv).apply_symm_apply _
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **(11.43)(ii)** In the coordinates of the splittings `K(Res_F)` is given by the matrix
`restrictionMatrix`. -/
theorem restrictionMatrix_coordinates
    (hz : ∀ i j, Nonempty (z i ≅ z j) → i = j) (sz : ∀ y : Λ, ∃ j, Nonempty (z j ≅ y))
    (a : UnreducedKGroup w R Λ) :
    (extensionEquiv w R v hv sv).symm (restrictionMap w R h a) =
      restrictionMatrix w R h v z hv sv ((extensionEquiv w R z hz sz).symm a) := by
  apply (extensionEquiv w R v hv sv).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg (restrictionMap w R h)
    ((extensionEquiv w R z hz sz).apply_symm_apply a)).symm.trans
      (restrictionMatrix_commutes h v z hv sv _).symm

end Restriction

end UnreducedKGroup

end TopComb

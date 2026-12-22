module

public import TopComb.Algebra.CategoryModules.EIKSplitting

/-!
# Induction under the module and K-group splittings

T. tom Dieck, *Transformation Groups*, I.11.C. Choosing representatives in the target requires
transport along an isomorphism `F x ≅ y`. This produces the point-category functors used in
(11.33), (11.34) and the induction matrix of (11.43).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace TopComb

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ]

section Induction

variable (F : Γ ⥤ Λ) {x : Γ} {y : Λ}

/-- The homomorphism `Aut(x) → Aut(y)` induced by `F` and transported through `e`. -/
def pointFunctor (e : F.obj x ≅ y) : PointCat x ⥤ PointCat y where
  obj _ := pointObj y
  map f := InducedCategory.homMk (e.inv ≫ F.map f.hom ≫ e.hom)
  map_id _ := InducedCategory.hom_ext (by simp)
  map_comp f g := InducedCategory.hom_ext (by simp)

/-- The square of the point inclusions commutes up to the chosen isomorphism. -/
def pointFunctorSquare (e : F.obj x ≅ y) :
    pointInclusion x ⋙ F ≅ pointFunctor F e ⋙ pointInclusion y :=
  NatIso.ofComponents (fun _ => e) fun {_ _} f => by
    change F.map f.hom ≫ e.hom = e.hom ≫ e.inv ≫ F.map f.hom ≫ e.hom
    simp

variable (R) in
/-- Induction along naturally isomorphic functors gives naturally isomorphic functors. -/
def inductionAlongIso {F G : Γ ⥤ Λ} (e : F ≅ G) :
    inductionFunctor R F ≅ inductionFunctor R G :=
  (indAdjunction F).leftAdjointUniq
    ((indAdjunction G).ofNatIsoRight ((Functor.whiskeringLeft _ _ _).mapIso (NatIso.op e)))

variable (R) in
/-- **(11.33)** Extension at a point commutes with induction, up to canonical isomorphism. -/
def inductionPointIso (e : F.obj x ≅ y) :
    inductionFunctor R (pointInclusion x) ⋙ inductionFunctor R F ≅
      inductionFunctor R (pointFunctor F e) ⋙ inductionFunctor R (pointInclusion y) :=
  (indCompIso (pointInclusion x) F).symm ≪≫ inductionAlongIso R (pointFunctorSquare F e) ≪≫
    indCompIso (pointFunctor F e) (pointInclusion y)

variable [IsEICategory Λ]

/-- A single summand induced from the class of `y`. -/
def splitInducedPointIso (e : F.obj x ≅ y) (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) :
    (splitting R y).obj ((inductionFunctor R F).obj
      ((inductionFunctor R (pointInclusion x)).obj A)) ≅
      (inductionFunctor R (pointFunctor F e)).obj A :=
  (splitting R y).mapIso ((inductionPointIso R F e).app A) ≪≫
    (splittingExtensionIso R y).app _

/-- A summand from a different class disappears. -/
theorem splitInducedPoint_zero (e : IsEmpty (F.obj x ≅ y))
    (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) :
    IsZero ((splitting R y).obj ((inductionFunctor R F).obj
      ((inductionFunctor R (pointInclusion x)).obj A))) := by
  let d := Iso.refl (F.obj x)
  apply IsZero.of_iso _ ((splitting R y).mapIso ((inductionPointIso R F d).app A))
  exact (Functor.isZero_iff _).2 fun z => ModuleCat.isZero_iff_subsingleton.2
    (splitting_extension_subsingleton (x := F.obj x) (y := y) ⟨fun f => e.false f.symm⟩
      ((inductionFunctor R (pointFunctor F d)).obj A) z)

/-- The universal property of a coproduct permits discarding the zero summands. -/
private def restrictCoproduct {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type u} (H : ι → C) (P : ι → Prop) [HasCoproduct H]
    [HasCoproduct fun i : Subtype P => H i.val] (hz : ∀ i, ¬ P i → IsZero (H i)) :
    ∐ H ≅ ∐ (fun i : Subtype P => H i.val) := by
  classical
  let G := fun i : Subtype P => H i.val
  let p : ∀ i, H i ⟶ ∐ G := fun i => if h : P i then Sigma.ι G ⟨i, h⟩ else 0
  refine ⟨Sigma.desc p, Sigma.desc (f := G) (fun i => Sigma.ι H i.val), ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    by_cases hi : P i
    · rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
      simp [p, hi]
    · exact (hz i hi).eq_of_src _ _
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
    simp [p, i.property]
    rfl

/-- **(11.34)** Only the input classes whose images are isomorphic to `y` contribute to the
splitting of an induced projective of finite type. -/
theorem splitting_induction [IsEICategory Γ] {M : Γᵒᵖ ⥤ ModuleCat.{u} R}
    (hM : IsFiniteTypeCategoryModule M) (hP : Projective M) {ι : Type u} (v : ι → Γ)
    (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) (y : Λ) :
    Nonempty ((splitting R y).obj ((inductionFunctor R F).obj M) ≅
      ∐ (fun i : {j : ι // Nonempty (F.obj (v j) ≅ y)} =>
        (inductionFunctor R (pointFunctor F i.property.some)).obj
          ((splitting R (v i.val)).obj M))) := by
  obtain ⟨d⟩ := hM.decomposition_all hP v unique covers
  let T := inductionFunctor R F
  let S := splitting R y
  let H := fun i => pointSummand M (v i)
  let P := fun i => Nonempty (F.obj (v i) ≅ y)
  have := inductionFunctor_preservesColimits (R := R) F
  have hz (i : ι) (hi : ¬ P i) : IsZero (S.obj (T.obj (H i))) :=
    splitInducedPoint_zero F (x := v i) (y := y) ⟨hi ∘ Nonempty.intro⟩ _
  refine ⟨S.mapIso (T.mapIso d ≪≫ PreservesCoproduct.iso T H) ≪≫
    PreservesCoproduct.iso S (fun i => T.obj (H i)) ≪≫
    restrictCoproduct _ P hz ≪≫ ?_⟩
  exact Limits.Sigma.mapIso fun i => splitInducedPointIso F i.property.some _

end Induction

namespace EIKGroup

variable (k R) in
/-- **(11.41)** Induction acts on each of the seven K-groups. -/
def inductionMap (F : Γ ⥤ Λ) : EIKGroup k R Γ →+ EIKGroup k R Λ :=
  map (induction_preservesFreeGenerators R F) (induction_preservesRepresentableAutos R F)

@[simp]
theorem inductionMap_cls (F : Γ ⥤ Λ) (A : EIKGenerator k R Γ) :
    inductionMap k R F (cls A) = cls (A.map (induction_preservesFreeGenerators R F)) :=
  map_cls _ _ A

theorem inductionMap_comp {Θ : Type u} [SmallCategory Θ] (F : Γ ⥤ Λ) (G : Λ ⥤ Θ) :
    inductionMap k R (F ⋙ G) = (inductionMap k R G).comp (inductionMap k R F) := by
  apply hom_ext
  intro A
  rw [AddMonoidHom.comp_apply, inductionMap_cls, inductionMap_cls, inductionMap_cls]
  exact cls_iso (A := A.map (induction_preservesFreeGenerators R (F ⋙ G)))
    (B := (A.map (induction_preservesFreeGenerators R F)).map
      (induction_preservesFreeGenerators R G))
    ((indCompIso F G).app A.obj) ((indCompIso F G).hom.naturality A.aut.hom)

/-- Induction carries one point-category summand to the corresponding image class. -/
theorem inductionMap_extension (F : Γ ⥤ Λ) {x : Γ} {y : Λ} (e : F.obj x ≅ y)
    (a : EIKGroup k R (PointCat x)) :
    inductionMap k R F (extension k R x a) =
      extension k R y (inductionMap k R (pointFunctor F e) a) := by
  suffices (inductionMap k R F).comp (extension k R x) =
      (extension k R y).comp (inductionMap k R (pointFunctor F e)) from
    DFunLike.congr_fun this a
  apply hom_ext
  intro A
  unfold extension
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_cls, inductionMap_cls,
    inductionMap_cls, map_cls]
  exact cls_iso (A := (A.map (induction_preservesFreeGenerators R (pointInclusion x))).map
      (induction_preservesFreeGenerators R F))
    (B := (A.map (induction_preservesFreeGenerators R (pointFunctor F e))).map
      (induction_preservesFreeGenerators R (pointInclusion y)))
    ((inductionPointIso R F e).app A.obj) ((inductionPointIso R F e).hom.naturality A.aut.hom)

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (F : Γ ⥤ Λ) (v : ι → Γ) (w : κ → Λ) (d : ι → κ) (e : ∀ i, F.obj (v i) ≅ w (d i))

variable (k R) in
/-- The induction matrix on the direct sums. Column `i` has a single potentially nonzero entry,
in row `d i`, given by induction along the transported point-category homomorphism. -/
def inductionMatrix : pointSum k R v →+ pointSum k R w :=
  DirectSum.toAddMonoid fun i =>
    (DirectSum.of (fun j => EIKGroup k R (PointCat (w j))) (d i)).comp
      (inductionMap k R (pointFunctor F (e i)))

@[simp]
theorem inductionMatrix_of (i : ι) (a : EIKGroup k R (PointCat (v i))) :
    inductionMatrix k R F v w d e (DirectSum.of (fun j => EIKGroup k R (PointCat (v j))) i a) =
      DirectSum.of (fun j => EIKGroup k R (PointCat (w j))) (d i)
        (inductionMap k R (pointFunctor F (e i)) a) := by
  unfold inductionMatrix
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]

/-- **(11.43), induction.** The matrix intertwines the extension maps, which are the
isomorphisms of (11.29) for systems of isomorphism class representatives. -/
theorem inductionMatrix_commutes (a : pointSum k R v) :
    extensionSum k R w (inductionMatrix k R F v w d e a) =
      inductionMap k R F (extensionSum k R v a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i z => rw [inductionMatrix_of, extensionSum_of, extensionSum_of,
      inductionMap_extension F (e i)]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **(11.43), induction.** Taking all splitting coordinates of the induced class is
matrix multiplication on the splitting coordinates of the source class. -/
theorem inductionMatrix_coordinates [IsEICategory Γ] [IsEICategory Λ]
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z))
    (hw : ∀ i j, Nonempty (w i ≅ w j) → i = j) (sw : ∀ z : Λ, ∃ i, Nonempty (w i ≅ z))
    (a : EIKGroup k R Γ) :
    (extensionEquiv k R w hw sw).symm (inductionMap k R F a) =
      inductionMatrix k R F v w d e ((extensionEquiv k R v hv sv).symm a) := by
  apply (extensionEquiv k R w hw sw).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg (inductionMap k R F)
    ((extensionEquiv k R v hv sv).apply_symm_apply a)).symm.trans
      (inductionMatrix_commutes F v w d e _).symm

end EIKGroup

end TopComb

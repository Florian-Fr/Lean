module

public import TopComb.Algebra.CategoryModules.EIKQuotient
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import Mathlib.Data.Fintype.Sum

/-!
# Comparison with split Grothendieck groups

For (11.23) and (11.24) the automorphism presentation agrees with the split Grothendieck
group of the full subcategory of finitely generated projectives or finitely generated free
modules. We work in the object universe of the module category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TopComb

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {M N : Γᵒᵖ ⥤ ModuleCat.{u} R}

private def sumFamiliesIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι κ : Type u} (F : ι → C) (G : κ → C) [HasCoproduct F] [HasCoproduct G]
    [HasCoproduct (Sum.elim F G)] [HasBinaryBiproduct (∐ F) (∐ G)] :
    (∐ F) ⊞ (∐ G) ≅ ∐ (Sum.elim F G) := by
  let H := Sum.elim F G
  let p : ∀ i, H i ⟶ (∐ F) ⊞ (∐ G) := fun i => match i with
    | .inl j => Sigma.ι F j ≫ biprod.inl
    | .inr j => Sigma.ι G j ≫ biprod.inr
  refine ⟨biprod.desc (Sigma.desc (f := F) fun i => Sigma.ι H (.inl i))
    (Sigma.desc (f := G) fun i => Sigma.ι H (.inr i)), Sigma.desc p, ?_, ?_⟩
  · apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      intro i
      erw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
      rfl
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      intro i
      erw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
      rfl
  · apply Sigma.hom_ext
    rintro (i | i)
    · rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
      change (Sigma.ι F i ≫ biprod.inl) ≫ _ = _
      erw [Category.assoc, biprod.inl_desc, Sigma.ι_comp_desc]
    · rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
      change (Sigma.ι G i ≫ biprod.inr) ≫ _ = _
      erw [Category.assoc, biprod.inr_desc, Sigma.ι_comp_desc]

theorem IsFreeCategoryModule.biprod (hM : IsFreeCategoryModule M) (hN : IsFreeCategoryModule N) :
    IsFreeCategoryModule (M ⊞ N) := by
  obtain ⟨ι, F, hf, ⟨e⟩⟩ := hM
  obtain ⟨κ, G, hg, ⟨d⟩⟩ := hN
  refine ⟨ι ⊕ κ, Sum.elim F G, ?_, ⟨Limits.biprod.mapIso e d ≪≫ sumFamiliesIso F G⟩⟩
  exact Sum.rec hf hg

theorem IsFinitelyGeneratedCategoryModule.biprod (hM : IsFinitelyGeneratedCategoryModule M)
    (hN : IsFinitelyGeneratedCategoryModule N) : IsFinitelyGeneratedCategoryModule (M ⊞ N) := by
  obtain ⟨ι, F, hι, hf, p, hp⟩ := hM
  obtain ⟨κ, G, hκ, hg, q, hq⟩ := hN
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  refine ⟨ι ⊕ κ, Sum.elim F G, inferInstance, ?_, (sumFamiliesIso F G).inv ≫
    Limits.biprod.map p q, inferInstance⟩
  exact Sum.rec hf hg

variable (k R Γ) in
/-- The property defining the full subcategory underlying a presentation. -/
def eikObjects : ObjectProperty (Γᵒᵖ ⥤ ModuleCat.{u} R) :=
  fun X => IsFinitelyGeneratedCategoryModule X ∧ Projective X ∧
    (k.requiresFree → IsFreeCategoryModule X)

variable (k R Γ) in
/-- The full subcategory of admissible category modules. -/
abbrev EIKCategory := (eikObjects k R Γ).FullSubcategory

namespace EIKCategory

/-- A biproduct taken in the ambient category still belongs to the full subcategory. -/
def biprodObj (X Y : EIKCategory k R Γ) : EIKCategory k R Γ := by
  have := X.property.2.1
  have := Y.property.2.1
  exact ⟨X.obj ⊞ Y.obj, X.property.1.biprod Y.property.1,
    inferInstance, fun h => (X.property.2.2 h).biprod (Y.property.2.2 h)⟩

/-- The binary bicone with the ambient biproduct as its midpoint. -/
def binaryBicone (X Y : EIKCategory k R Γ) : BinaryBicone X Y where
  pt := biprodObj X Y
  fst := ObjectProperty.homMk (biprod.fst : X.obj ⊞ Y.obj ⟶ X.obj)
  snd := ObjectProperty.homMk (biprod.snd : X.obj ⊞ Y.obj ⟶ Y.obj)
  inl := ObjectProperty.homMk (biprod.inl : X.obj ⟶ X.obj ⊞ Y.obj)
  inr := ObjectProperty.homMk (biprod.inr : Y.obj ⟶ X.obj ⊞ Y.obj)
  inl_fst := (eikObjects k R Γ).ι.map_injective biprod.inl_fst
  inl_snd := (eikObjects k R Γ).ι.map_injective biprod.inl_snd
  inr_fst := (eikObjects k R Γ).ι.map_injective biprod.inr_fst
  inr_snd := (eikObjects k R Γ).ι.map_injective biprod.inr_snd

def binaryBilimit (X Y : EIKCategory k R Γ) : (binaryBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ ((eikObjects k R Γ).ι.map_injective (biprod.total (X := X.obj)
    (Y := Y.obj)))

instance hasBinaryBiproducts : HasBinaryBiproducts (EIKCategory k R Γ) :=
  ⟨fun X Y => HasBinaryBiproduct.mk ⟨_, binaryBilimit X Y⟩⟩

/-- The ambient biproduct compared to the chosen biproduct of the full subcategory. -/
def biprodIso (X Y : EIKCategory k R Γ) : biprodObj X Y ≅ X ⊞ Y :=
  biprod.uniqueUpToIso X Y (binaryBilimit X Y)

/-- A generator with identity automorphism. -/
def gen (X : EIKCategory k R Γ) : EIKGenerator k R Γ :=
  ⟨X.obj, X.property.1, X.property.2.1, X.property.2.2, Iso.refl _, fun _ => rfl⟩

end EIKCategory

/-- Forget the automorphism while retaining the finiteness and projectivity conditions. -/
def EIKGenerator.forget (A : EIKGenerator k R Γ) : EIKCategory k R Γ :=
  ⟨A.obj, A.finite, A.projective, A.free⟩

namespace EIKGroup

open EIKCategory TauCeti

variable (k R Γ) in
/-- The ordinary split Grothendieck group in the object universe. -/
abbrev splitGroup := SplitK0.{u + 1} (EIKCategory k R Γ)

/-- The identity-automorphism class is a split-additive invariant of the full subcategory. -/
def classInvariant : SplitK0.AdditiveInvariant (EIKCategory k R Γ) (EIKGroup k R Γ) where
  obj X := cls (gen X)
  map_iso {X Y} e := by
    refine cls_iso (A := gen X) (B := gen Y) ((eikObjects k R Γ).ι.mapIso e) ?_
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map_biprod X Y := by
    have h : cls (gen (X ⊞ Y)) = cls (gen (biprodObj X Y)) := by
      refine cls_iso (A := gen (X ⊞ Y)) (B := gen (biprodObj X Y))
        ((eikObjects k R Γ).ι.mapIso (EIKCategory.biprodIso X Y).symm) ?_
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    rw [h]
    refine cls_split (A := gen X) (B := gen (biprodObj X Y)) (C := gen Y)
      (i := biprod.inl (X := X.obj) (Y := Y.obj))
      (p := biprod.snd (X := X.obj) (Y := Y.obj)) (hip := biprod.inl_snd)
      ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩ ?_ ?_
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Passage from the split Grothendieck group to classes with identity automorphism. -/
def fromSplit : splitGroup k R Γ →+ EIKGroup k R Γ := SplitK0.lift classInvariant

@[simp]
theorem fromSplit_of (X : EIKCategory k R Γ) :
    fromSplit (SplitK0.of X) = cls (gen X) := SplitK0.lift_of _ _

/-- Passage to split Grothendieck classes in either of the two degree-zero presentations before
reduction. -/
def toSplit (hk : k = .projective ∨ k = .free) : EIKGroup k R Γ →+ splitGroup k R Γ := by
  refine lift (fun A => SplitK0.of A.forget) ?_
  intro r hr
  cases hr with
  | iso A B e _ =>
    rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact SplitK0.of_congr ((eikObjects k R Γ).isoMk e)
  | zero A h =>
    rw [FreeAbelianGroup.lift_apply_of]
    apply SplitK0.of_eq_zero_of_isZero
    rw [IsZero.iff_id_eq_zero]
    exact (eikObjects k R Γ).ι.map_injective ((IsZero.iff_id_eq_zero _).mp h)
  | split A B C i p hip hs hi hp =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    let e : B.forget ≅ biprodObj A.forget C.forget :=
      (eikObjects k R Γ).isoMk hs.isoBinaryBiproduct
    rw [SplitK0.of_congr.{u + 1} (e ≪≫ EIKCategory.biprodIso A.forget C.forget), SplitK0.of_biprod.{u + 1}]
  | reduced A h _ => rcases hk with rfl | rfl <;> contradiction
  | compose A h _ => rcases hk with rfl | rfl <;> exact False.elim h
  | signed A h _ => rcases hk with rfl | rfl <;> simp [EIKKind.isWhitehead] at h
  | identity A h _ => rcases hk with rfl | rfl <;> simp [EIKKind.killsIdentity] at h

@[simp]
theorem toSplit_cls (hk : k = .projective ∨ k = .free) (A : EIKGenerator k R Γ) :
    toSplit hk (cls A) = SplitK0.of.{u + 1} A.forget :=
  lift_cls _ _ _

/-- **(11.23) and (11.24)** The presentations are isomorphic to the ordinary split
Grothendieck groups of the full subcategories of finitely generated projectives and finitely
generated free modules, respectively. -/
def splitEquiv (hk : k = .projective ∨ k = .free) : EIKGroup k R Γ ≃+ splitGroup k R Γ := by
  have h₁ : fromSplit.comp (toSplit (R := R) (Γ := Γ) hk) = AddMonoidHom.id _ := by
    apply hom_ext
    intro A
    rw [AddMonoidHom.comp_apply, toSplit_cls, fromSplit_of, AddMonoidHom.id_apply]
    refine cls_iso (A := gen A.forget) (B := A) (Iso.refl _) ?_
    have hd : ¬ k.degreeOne := by rcases hk with rfl | rfl <;> exact id
    rw [A.trivial hd]
    rfl
  have h₂ : (toSplit (R := R) (Γ := Γ) hk).comp fromSplit = AddMonoidHom.id _ := by
    apply SplitK0.hom_ext
    intro X
    rw [AddMonoidHom.comp_apply, fromSplit_of, toSplit_cls]
    rfl
  exact ⟨⟨toSplit hk, fromSplit, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩,
    map_add (toSplit hk)⟩

end EIKGroup

end TopComb

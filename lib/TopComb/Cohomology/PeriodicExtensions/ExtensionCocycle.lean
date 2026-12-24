module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Yoneda products with extension classes on cocycles

Let `R` be a projective resolution of `X` in an abelian category and `0 → A → B → C → 0` a short
exact sequence. A cocycle `f₃ : Rₙ → C` lifts to `f₂ : Rₙ → B`, and `f₂ ∘ d` factors through a
cocycle `f₁ : Rₙ₊₁ → A`. In Mathlib's conventions the product of the class of `f₃` with the class
of the short exact sequence is `(-1)ⁿ⁺¹` times the class of `f₁`. Mathlib has the corresponding
statement for injective resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian CochainComplex HomComplex

namespace TopComb.PeriodicExtensions

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}
  (R : ProjectiveResolution X)

/-- The product of the class of a cocycle `f₃ : Rₙ → C` with the class of `0 → A → B → C → 0` is
`(-1)ⁿ⁺¹` times the class of the cocycle `f₁ : Rₙ₊₁ → A` obtained by lifting `f₃` to `B`. -/
theorem extMk_comp_extClass {S : ShortComplex C} (hS : S.ShortExact) {n m : ℕ} (hm : n + 1 = m)
    (f₃ : R.complex.X n ⟶ S.X₃) (f₂ : R.complex.X n ⟶ S.X₂) (hf₂ : f₂ ≫ S.g = f₃)
    (f₁ : R.complex.X m ⟶ S.X₁) (hf₁ : f₁ ≫ S.f = R.complex.d m n ≫ f₂)
    (m' : ℕ) (hm' : m + 1 = m') (h₃ : R.complex.d m n ≫ f₃ = 0)
    (h₁ : R.complex.d m' m ≫ f₁ = 0) :
    (R.extMk f₃ m hm h₃).comp hS.extClass (by lia) =
      R.extMk (Int.negOnePow m • f₁) m' hm' (by simp [h₁]) := by
  have := HasDerivedCategory.standard C
  ext
  let φ := (HomologicalComplex.single C (.up ℤ) 0).map S.f
  let α₁ : Cocycle R.cochainComplex ((singleFunctor C 0).obj S.X₁) m :=
    Cocycle.toSingleMk ((R.cochainComplexXIso (-m) m rfl).hom ≫ f₁) (by simp) (-m') (by lia)
      (by simp [R.cochainComplex_d _ _ _ _ rfl rfl, h₁])
  let β : Cochain R.cochainComplex ((singleFunctor C 0).obj S.X₂) n :=
    Cochain.toSingleMk ((R.cochainComplexXIso (-n) n rfl).hom ≫ f₂) (by simp)
  have hβ : δ (n : ℤ) m β = Int.negOnePow m • α₁.1.comp (Cochain.ofHom φ) (add_zero _) := by
    rw [Cochain.δ_toSingleMk _ _ _ (-m : ℤ) (by lia)]
    congr 1
    change _ = (Cochain.toSingleMk ((R.cochainComplexXIso (-m) m rfl).hom ≫ f₁)
      (by simp : -(m : ℤ) + m = 0)).comp (.ofHom ((singleFunctor C 0).map S.f)) _
    rw [← Cochain.toSingleMk_postcomp, Category.assoc, hf₁, R.cochainComplex_d _ _ _ _ rfl rfl]
    simp
  let z : Cocycle R.cochainComplex (mappingCone φ) n :=
    Cocycle.mk (-(Int.negOnePow m • α₁.1.comp (mappingCone.inl φ) (by lia)) +
      β.comp (Cochain.ofHom (mappingCone.inr φ)) (add_zero _)) m (by lia) (by
        rw [δ_add, δ_neg, δ_units_smul, δ_comp_ofHom, hβ,
          δ_comp α₁.1 (mappingCone.inl φ) (by lia) (m + 1) 0 m (by lia) (by lia) (by lia),
          mappingCone.δ_inl, α₁.δ_eq_zero]
        simp [Cochain.ofHom_comp])
  have hz : z.postcomp
      (mappingCone.descShortComplex (S.map (HomologicalComplex.single C (.up ℤ) 0)))
      = Cocycle.toSingleMk ((R.cochainComplexXIso (-n) n rfl).hom ≫ f₃) (by simp) (-m) (by lia)
        (by simpa [R.cochainComplex_d _ _ _ _ rfl rfl]) := by
    apply Subtype.ext
    change (-(Int.negOnePow m • α₁.1.comp (mappingCone.inl φ) (by lia : (m : ℤ) + -1 = n)) +
      β.comp (Cochain.ofHom (mappingCone.inr φ)) (add_zero _)).comp
        (Cochain.ofHom (mappingCone.descShortComplex
          (S.map (HomologicalComplex.single C (.up ℤ) 0)))) (add_zero _) = _
    have h0 : (mappingCone.inl φ).comp (Cochain.ofHom (mappingCone.descShortComplex
        (S.map (HomologicalComplex.single C (.up ℤ) 0)))) (add_zero _) = 0 := by
      ext p q hpq
      rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
      exact mappingCone.inl_v_descShortComplex_f
        (S.map (HomologicalComplex.single C (.up ℤ) 0)) _ _ _
    rw [Cochain.add_comp, Cochain.neg_comp, Cochain.units_smul_comp,
      Cochain.comp_assoc_of_third_is_zero_cochain, h0, Cochain.comp_zero, smul_zero, neg_zero,
      zero_add, Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp]
    refine (congrArg (fun t => β.comp (Cochain.ofHom t) (add_zero _))
      (mappingCone.inr_descShortComplex
        (S.map (HomologicalComplex.single C (.up ℤ) 0)))).trans ?_
    refine (Cochain.toSingleMk_postcomp _ (by simp : -(n : ℤ) + n = 0) S.g).symm.trans ?_
    rw [Category.assoc, hf₂]
    rfl
  simp only [Ext.comp_hom, ShortComplex.ShortExact.extClass_hom, ProjectiveResolution.extMk_hom]
  have hw : z.comp (Cocycle.equivHomShift (mappingCone.triangle φ).mor₃)
        (by lia : (n : ℤ) + 1 = m) =
      Cocycle.toSingleMk ((R.cochainComplexXIso (-m) m rfl).hom ≫ (Int.negOnePow m • f₁))
        (by simp) (-m') (by lia) (by simp [R.cochainComplex_d _ _ _ _ rfl rfl, h₁]) := by
    apply Subtype.ext
    change (-(Int.negOnePow m • α₁.1.comp (mappingCone.inl φ) (by lia : (m : ℤ) + -1 = n)) +
      β.comp (Cochain.ofHom (mappingCone.inr φ)) (add_zero _)).comp _ (by lia : (n : ℤ) + 1 = m) = _
    have h1 : Cocycle.equivHomShift (mappingCone.triangle φ).mor₃ = -mappingCone.fst φ :=
      AddEquiv.apply_symm_apply Cocycle.equivHomShift _
    have h2 : (mappingCone.inl φ).comp (mappingCone.fst φ).1 (neg_add_cancel 1) =
        Cochain.ofHom (𝟙 _) := mappingCone.inl_fst φ
    rw [h1, Cocycle.coe_neg, Cochain.comp_neg, Cochain.add_comp, Cochain.neg_comp,
      Cochain.units_smul_comp, Cochain.comp_assoc _ _ _ _ (neg_add_cancel 1) (by lia), h2,
      Cochain.comp_id, Cochain.comp_assoc_of_second_is_zero_cochain, mappingCone.inr_fst,
      Cochain.comp_zero, add_zero, neg_neg]
    have h3 : -(m : ℤ) + m = 0 := by simp
    change Int.negOnePow m • Cochain.toSingleMk _ h3 = Cochain.toSingleMk _ h3
    rw [Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, Cochain.toSingleMk_smul]
  have hc : Cocycle.equivHomShift.symm
      (z.comp (Cocycle.equivHomShift (mappingCone.triangle φ).mor₃) (by lia : (n : ℤ) + 1 = m)) =
      ShiftedHom.comp (Cocycle.equivHomShift.symm z) (mappingCone.triangle φ).mor₃
        (by lia : (1 : ℤ) + n = m) := by
    have h := Cocycle.shiftedHomComp_equivHomShift_symm
      (Cocycle.equivHomShift (mappingCone.triangle φ).mor₃) (Cocycle.equivHomShift.symm z)
      (by lia : (1 : ℤ) + n = m)
    rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply] at h
    exact h.symm
  rw [← hz, Cocycle.equivHomShift_symm_postcomp, ← hw, hc,
    ShiftedHom.comp_assoc _ _ _ _ (by lia : (1 : ℤ) + n = m) (by lia)]
  congr 1
  have hid (Y : C) {K : DerivedCategory C} {a : ℤ}
      (f : ShiftedHom K (DerivedCategory.Q.obj ((singleFunctor C 0).obj Y)) a) :
      f.comp (ShiftedHom.mk₀ (0 : ℤ) rfl ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app Y))
        (zero_add _) = f := by
    rw [DerivedCategory.singleFunctorIsoCompQ_inv_app]
    exact ShiftedHom.comp_mk₀_id f 0 rfl
  refine (congrArg (fun t => ShiftedHom.comp t hS.singleδ (by lia)) (hid _ _)).trans
    (Eq.trans ?_ (hid _ _).symm)
  rw [ShiftedHom.map_comp, ← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  refine (ShiftedHom.comp_assoc _ _ _ (zero_add _) (add_zero _) (by lia)).trans ?_
  congr 1
  rw [ShiftedHom.mk₀_comp]
  exact ShortComplex.ShortExact.descShortComplex_singleδ hS

omit [HasExt.{w} C] in
private theorem mk₀_v {K L : CochainComplex C ℤ} (f : K ⟶ L) (m₀ : ℤ) (hm : m₀ = 0) (p : ℤ)
    (hp : p + m₀ = p) :
    (Cocycle.equivHomShift (ShiftedHom.mk₀ m₀ hm f)).1.v p p hp = f.f p := by
  subst hm
  rw [Cocycle.equivHomShift_apply]
  simp [ShiftedHom.mk₀, Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p), shiftFunctorObjXIso,
    CategoryTheory.shiftFunctorZero', shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq]

/-- The augmentation of a projective resolution of `X` represents the identity of `X`. -/
theorem extMk_augmentation (h : R.complex.d 1 0 ≫ R.π.f 0 = 0) :
    R.extMk (Y := X) (R.π.f 0) 1 rfl h = Ext.mk₀ (𝟙 X) := by
  have := HasDerivedCategory.standard C
  ext
  have hz : ∀ h', Cocycle.equivHomShift.symm (Cocycle.toSingleMk
      ((R.cochainComplexXIso (-((0 : ℕ) : ℤ)) 0 rfl).hom ≫ R.π.f 0)
        (by simp : -((0 : ℕ) : ℤ) + (0 : ℕ) = 0) (-((1 : ℕ) : ℤ)) (by lia) h') =
      ShiftedHom.mk₀ ((0 : ℕ) : ℤ) rfl R.π' := by
    intro h'
    apply Cocycle.equivHomShift.injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    ext p q hpq
    obtain rfl : p = q := by simpa using hpq
    by_cases hp : p = 0
    · subst hp
      have h1 := Cochain.toSingleMk_v ((R.cochainComplexXIso (-((0 : ℕ) : ℤ)) 0 rfl).hom ≫ R.π.f 0)
        (by simp : -((0 : ℕ) : ℤ) + (0 : ℕ) = 0)
      refine h1.trans ?_
      refine Eq.trans ?_ (mk₀_v R.π' _ rfl 0 hpq).symm
      rw [R.π'_f_zero]
      exact Category.assoc _ _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_tgt _ _
  refine (R.extMk_hom (Y := X) (R.π.f 0) 1 rfl h).trans ?_
  refine (congrArg (fun t => (ShiftedHom.mk₀ _ rfl
    ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X ≫
      inv (DerivedCategory.Q.map R.π'))).comp ((ShiftedHom.map t DerivedCategory.Q).comp
        (.mk₀ _ rfl ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X))
          (zero_add _)) (add_zero _)) (hz _)).trans ?_
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀, Ext.mk₀_hom]
  congr 1
  simp

end TopComb.PeriodicExtensions

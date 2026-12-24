module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Perfect
public import TauCeti.CategoryTheory.GrothendieckGroup.BoundedComplex

/-!
# The class of a perfect complex in the projective class group

For a ring `R`, `TauCeti.SplitK0 (finiteProjectiveModules R).FullSubcategory` is the Grothendieck
group of the finitely generated projective left `R`-modules. An object of the derived category of
`R`-modules is perfect if it is represented by a bounded complex `P` of such modules, and the
alternating sum of the classes `[Pⁿ]` does not depend on the choice of `P`. We define this class
(`TopComb.perfectClass`), and show that it is additive for distinguished triangles
(`TopComb.perfectClass_of_distinguished`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ZeroObject Pretriangulated TauCeti DerivedCategory TauCeti.DerivedDeRham

universe w u

namespace TopComb

/-- The Grothendieck group of the finitely generated projective left modules over `R`. -/
abbrev ProjectiveClassGroup (R : Type u) [Ring R] : Type u :=
  SplitK0.{u} (finiteProjectiveModules R).FullSubcategory

variable {R : Type u} [Ring R]

/-- A complex of finitely generated projective modules, as a complex in the full subcategory. -/
def liftProjective (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (h : ∀ i, finiteProjectiveModules R (P.X i)) :
    CochainComplex (finiteProjectiveModules R).FullSubcategory ℤ where
  X i := ⟨P.X i, h i⟩
  d i j := ObjectProperty.homMk (P.d i j)
  shape i j hij := ObjectProperty.hom_ext _ (P.shape i j hij)
  d_comp_d' i j k _ _ := ObjectProperty.hom_ext _ (P.d_comp_d i j k)

/-- The underlying complex of modules. -/
abbrev forgetProjective : CochainComplex (finiteProjectiveModules R).FullSubcategory ℤ ⥤
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (finiteProjectiveModules R).ι.mapHomologicalComplex _

theorem forgetProjective_liftProjective (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (h : ∀ i, finiteProjectiveModules R (P.X i)) :
    forgetProjective.obj (liftProjective P h) = P := rfl

theorem isZero_iff_of_projective (X : (finiteProjectiveModules R).FullSubcategory) :
    IsZero X ↔ IsZero X.obj := by
  constructor
  · exact fun h ↦ (finiteProjectiveModules R).ι.map_isZero h
  · intro h
    rw [IsZero.iff_id_eq_zero] at h ⊢
    exact ObjectProperty.hom_ext _ h

variable {P S : CochainComplex (finiteProjectiveModules R).FullSubcategory ℤ} {s t : Finset ℤ}

theorem isKProjective_forgetProjective (hs : ∀ n ∉ s, IsZero (P.X n)) :
    (forgetProjective.obj P).IsKProjective := by
  obtain ⟨b, hb⟩ := s.bddAbove
  have : (forgetProjective.obj P).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact (isZero_iff_of_projective _).1 (hs i fun h ↦ absurd (hb h) (not_le.2 hi))
  have (i : ℤ) : Projective ((forgetProjective.obj P).X i) := by
    have : Module.Projective R ((forgetProjective.obj P).X i) :=
      inferInstanceAs (Module.Projective R (P.X i).obj)
    infer_instance
  exact CochainComplex.isKProjective_of_projective _ b

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Bounded complexes of finitely generated projective modules which are isomorphic in the derived
category have the same Euler characteristic. -/
theorem eulerChar_eq_of_iso (hs : ∀ n ∉ s, IsZero (P.X n)) (ht : ∀ n ∉ t, IsZero (S.X n))
    (e : Q.obj (forgetProjective.obj P) ≅ Q.obj (forgetProjective.obj S)) :
    SplitK0.eulerChar.{u} P s = SplitK0.eulerChar.{u} S t := by
  have := isKProjective_forgetProjective hs
  have := isKProjective_forgetProjective ht
  obtain ⟨f, hf⟩ := CochainComplex.IsKProjective.Q_map_surjective _ _ e.hom
  have hq : QuasiIso f := (isIso_Q_map_iff_quasiIso _ f).1 (hf ▸ inferInstance)
  obtain ⟨h, -⟩ := (CochainComplex.IsKProjective.quasiIso_iff f).1 hq
  obtain ⟨a, ha⟩ := forgetProjective.map_surjective h.hom
  obtain ⟨b, hb⟩ := forgetProjective.map_surjective h.inv
  refine SplitK0.eulerChar_eq_of_homotopyEquiv_of_isZero.{u}
    ⟨a, b, (finiteProjectiveModules R).ι.preimageHomotopy ?_,
      (finiteProjectiveModules R).ι.preimageHomotopy ?_⟩ hs ht
  · refine (Homotopy.ofEq ?_).trans (h.homotopyHomInvId.trans (Homotopy.ofEq ?_))
    · rw [Functor.map_comp]; exact congrArg₂ _ ha hb
    · exact (forgetProjective.map_id P).symm
  · refine (Homotopy.ofEq ?_).trans (h.homotopyInvHomId.trans (Homotopy.ofEq ?_))
    · rw [Functor.map_comp]; exact congrArg₂ _ hb ha
    · exact (forgetProjective.map_id S).symm

/-- A perfect object is represented by a bounded complex of finitely generated projective
modules. -/
theorem IsPerfect.exists_complex {K : DerivedCategory (ModuleCat.{u} R)} (h : IsPerfect R K) :
    ∃ (P : CochainComplex (finiteProjectiveModules R).FullSubcategory ℤ) (s : Finset ℤ),
      (∀ n ∉ s, IsZero (P.X n)) ∧ Nonempty (Q.obj (forgetProjective.obj P) ≅ K) := by
  obtain ⟨P, a, b, ha, hb, hf, hp, e⟩ := (isPerfect_iff K).1 h
  obtain ⟨s, hs⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X _ P).1
    ((CochainComplex.bounded_iff _ P).2 ⟨a, b, ha, hb⟩)
  exact ⟨liftProjective P fun i ↦ finiteProjectiveModules_iff.2 ⟨hf i, hp i⟩, s,
    fun n hn ↦ (isZero_iff_of_projective _).2 (hs n hn), e⟩

theorem isPerfect_of_complex (hs : ∀ n ∉ s, IsZero (P.X n)) :
    IsPerfect R (Q.obj (forgetProjective.obj P)) := by
  have h₁ (i : ℤ) : Module.Finite R ((forgetProjective.obj P).X i) :=
    inferInstanceAs (Module.Finite R (P.X i).obj)
  have h₂ (i : ℤ) : Module.Projective R ((forgetProjective.obj P).X i) :=
    inferInstanceAs (Module.Projective R (P.X i).obj)
  exact CochainComplex.isPerfect_Q_obj _
    ((CochainComplex.bounded_iff_exists_finset_isZero_X _ _).2
      ⟨s, fun n hn ↦ (isZero_iff_of_projective _).1 (hs n hn)⟩)

open Classical in
/-- **The class of a perfect object of the derived category** in the Grothendieck group of finitely
generated projective modules: the alternating sum of the classes of the modules in a representing
bounded complex. It is zero for objects which are not perfect. -/
def perfectClass (K : DerivedCategory (ModuleCat.{u} R)) : ProjectiveClassGroup R :=
  if h : IsPerfect R K then
    SplitK0.eulerChar.{u} (IsPerfect.exists_complex h).choose
      (IsPerfect.exists_complex h).choose_spec.choose
  else 0

theorem perfectClass_eq (hs : ∀ n ∉ s, IsZero (P.X n)) {K : DerivedCategory (ModuleCat.{u} R)}
    (e : Q.obj (forgetProjective.obj P) ≅ K) : perfectClass K = SplitK0.eulerChar.{u} P s := by
  have h : IsPerfect R K := IsPerfect.of_iso (isPerfect_of_complex hs) e
  rw [perfectClass, dite_eq_left h]
  obtain ⟨h₁, ⟨e'⟩⟩ := (IsPerfect.exists_complex h).choose_spec.choose_spec
  exact eulerChar_eq_of_iso h₁ hs (e' ≪≫ e.symm)

theorem perfectClass_congr {K L : DerivedCategory (ModuleCat.{u} R)} (e : K ≅ L) :
    perfectClass K = perfectClass L := by
  by_cases h : IsPerfect R K
  · obtain ⟨P, s, hs, ⟨e'⟩⟩ := IsPerfect.exists_complex h
    rw [perfectClass_eq hs e', perfectClass_eq hs (e' ≪≫ e)]
  · rw [perfectClass, perfectClass, dite_eq_right h, dite_eq_right fun h' ↦ h (h'.of_iso e.symm)]

/-- **Additivity of the class of perfect objects** for distinguished triangles. -/
theorem perfectClass_of_distinguished (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (hT : T ∈ distTriang _) (h₁ : IsPerfect R T.obj₁) (h₂ : IsPerfect R T.obj₂) :
    IsPerfect R T.obj₃ ∧ perfectClass T.obj₂ = perfectClass T.obj₁ + perfectClass T.obj₃ := by
  obtain ⟨P, s, hs, ⟨eP⟩⟩ := IsPerfect.exists_complex h₁
  obtain ⟨S, t, ht, ⟨eS⟩⟩ := IsPerfect.exists_complex h₂
  have := isKProjective_forgetProjective hs
  obtain ⟨g, hg⟩ := CochainComplex.IsKProjective.Q_map_surjective _ _
    (eP.hom ≫ T.mor₁ ≫ eS.inv)
  obtain ⟨f, rfl⟩ := forgetProjective.map_surjective g
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _
    (mappingCone_triangle_distinguished (forgetProjective.map f)) hT
    (Arrow.isoMk eP eS (by simp [hg]))
  let e₃ : Q.obj (forgetProjective.obj (CochainComplex.mappingCone f)) ≅ T.obj₃ :=
    Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f _) ≪≫ Triangle.π₃.mapIso e
  obtain ⟨v, hv⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X _ _).1
    (CochainComplex.bounded_mappingCone f
      ((CochainComplex.bounded_iff_exists_finset_isZero_X _ _).2 ⟨s, hs⟩)
      ((CochainComplex.bounded_iff_exists_finset_isZero_X _ _).2 ⟨t, ht⟩))
  refine ⟨(isPerfect_of_complex hv).of_iso e₃, ?_⟩
  rw [perfectClass_eq hs eP, perfectClass_eq ht eS, perfectClass_eq hv e₃,
    SplitK0.eulerChar_mappingCone_of_isZero.{u} f hs ht hv, add_sub_cancel]

theorem perfectClass_of_isZero {K : DerivedCategory (ModuleCat.{u} R)} (h : IsZero K) :
    perfectClass K = 0 := by
  have hz : IsPerfect R (0 : DerivedCategory (ModuleCat.{u} R)) :=
    ObjectProperty.prop_of_isZero (IsPerfect R) (isZero_zero _)
  have h0 := (perfectClass_of_distinguished _ (contractible_distinguished
    (0 : DerivedCategory (ModuleCat.{u} R))) hz hz).2
  rw [perfectClass_congr (h.iso (isZero_zero _))]
  simpa using h0

theorem perfectClass_shift {K : DerivedCategory (ModuleCat.{u} R)} (h : IsPerfect R K) :
    perfectClass (K⟦(1 : ℤ)⟧) = -perfectClass K := by
  have hz : IsPerfect R (0 : DerivedCategory (ModuleCat.{u} R)) :=
    ObjectProperty.prop_of_isZero (IsPerfect R) (isZero_zero _)
  have h1 := (perfectClass_of_distinguished _ (contractible_distinguished₂ K) h hz).2
  dsimp [Triangle.mk] at h1
  rw [perfectClass_of_isZero (isZero_zero _)] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

/-- If the first and the third object of a distinguished triangle are perfect, then so is the
second. -/
theorem perfectClass_middle (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (hT : T ∈ distTriang _) (h₁ : IsPerfect R T.obj₁) (h₃ : IsPerfect R T.obj₃) :
    IsPerfect R T.obj₂ ∧ perfectClass T.obj₂ = perfectClass T.obj₁ + perfectClass T.obj₃ := by
  have hs : IsPerfect R (T.obj₃⟦(-1 : ℤ)⟧) := h₃.shift _
  have h : IsPerfect R T.obj₂ :=
    (perfectClass_of_distinguished _ (inv_rot_of_distTriang _ hT) hs h₁).1
  exact ⟨h, (perfectClass_of_distinguished T hT h₁ h).2⟩

end TopComb

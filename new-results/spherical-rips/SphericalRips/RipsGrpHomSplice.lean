import Mathlib.Algebra.Homology.Augment
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Truncated projective resolutions

A finite projective complex `P₅ → ⋯ → P₀ → Z`, exact at `Z` and at `P₀, …, P₄`, is completed to a
projective resolution of `Z` by splicing in a projective resolution of the kernel of `P₅ → P₄`.
In degrees `≤ 5` the completed complex is the given one, so the left derived functors of any
additive functor, in particular group homology, are computed in degrees `≤ 4` from the finite
complex alone.
-/

namespace SphericalRips.GrpHom

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A projective complex `P₅ → P₄ → P₃ → P₂ → P₁ → P₀ → Z`, exact at `Z, P₀, …, P₄`. -/
structure TruncRes (Z : C) where
  /-- The terms. -/
  P₀ : C
  /-- The terms. -/
  P₁ : C
  /-- The terms. -/
  P₂ : C
  /-- The terms. -/
  P₃ : C
  /-- The terms. -/
  P₄ : C
  /-- The terms. -/
  P₅ : C
  proj₀ : Projective P₀
  proj₁ : Projective P₁
  proj₂ : Projective P₂
  proj₃ : Projective P₃
  proj₄ : Projective P₄
  proj₅ : Projective P₅
  /-- The augmentation. -/
  ε : P₀ ⟶ Z
  /-- The differentials. -/
  d₁ : P₁ ⟶ P₀
  /-- The differentials. -/
  d₂ : P₂ ⟶ P₁
  /-- The differentials. -/
  d₃ : P₃ ⟶ P₂
  /-- The differentials. -/
  d₄ : P₄ ⟶ P₃
  /-- The differentials. -/
  d₅ : P₅ ⟶ P₄
  w₁ : d₁ ≫ ε = 0
  w₂ : d₂ ≫ d₁ = 0
  w₃ : d₃ ≫ d₂ = 0
  w₄ : d₄ ≫ d₃ = 0
  w₅ : d₅ ≫ d₄ = 0
  epi : Epi ε
  ex₀ : (ShortComplex.mk d₁ ε w₁).Exact
  ex₁ : (ShortComplex.mk d₂ d₁ w₂).Exact
  ex₂ : (ShortComplex.mk d₃ d₂ w₃).Exact
  ex₃ : (ShortComplex.mk d₄ d₃ w₄).Exact
  ex₄ : (ShortComplex.mk d₅ d₄ w₅).Exact

namespace TruncRes

lemma exactAt_augment_succ_succ (K : ChainComplex C ℕ) {X : C} (f : K.X 0 ⟶ X)
    (w : K.d 1 0 ≫ f = 0) (n : ℕ) :
    (K.augment f w).ExactAt (n + 2) ↔ K.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 3) (n + 2) (n + 1) (by simp) (by simp),
    HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  exact Iff.rfl

lemma exactAt_augment_one (K : ChainComplex C ℕ) {X : C} (f : K.X 0 ⟶ X)
    (w : K.d 1 0 ≫ f = 0) :
    (K.augment f w).ExactAt 1 ↔ (ShortComplex.mk (K.d 1 0) f w).Exact := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
  exact Iff.rfl

variable [HasProjectiveResolutions C] {Z : C} (T : TruncRes Z)

/-- The chosen projective resolution of the kernel of `d₅`. -/
noncomputable abbrev tail : ProjectiveResolution (kernel T.d₅) :=
  projectiveResolution (kernel T.d₅)

/-- The augmentation of the tail, followed by the inclusion of the kernel. -/
noncomputable def tailMap : T.tail.complex.X 0 ⟶ T.P₅ :=
  (T.tail.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom) ≫ kernel.ι T.d₅

lemma tailMap_d₅ : T.tailMap ≫ T.d₅ = 0 := by
  unfold tailMap
  rw [Category.assoc, kernel.condition, comp_zero]

lemma tail_d_tailMap : T.tail.complex.d 1 0 ≫ T.tailMap = 0 := by
  simp only [tailMap, ← Category.assoc, ProjectiveResolution.complex_d_comp_π_f_zero, zero_comp]

/-- The spliced complex, beginning with `P₀`. -/
noncomputable def complex : ChainComplex C ℕ :=
  (((((T.tail.complex.augment T.tailMap T.tail_d_tailMap).augment T.d₅ (by
    rw [ChainComplex.augment_d_one_zero]; exact T.tailMap_d₅)).augment T.d₄ T.w₅).augment T.d₃
      T.w₄).augment T.d₂ T.w₃).augment T.d₁
        T.w₂

lemma complex_d_one_zero : T.complex.d 1 0 = T.d₁ := rfl


/-- The augmentation of the tail, as a short complex. -/
lemma exact_tail_tailMap :
    (ShortComplex.mk (T.tail.complex.d 1 0) T.tailMap T.tail_d_tailMap).Exact := by
  let φ : ShortComplex.mk _ _ T.tail.complex_d_comp_π_f_zero ⟶
      ShortComplex.mk (T.tail.complex.d 1 0) T.tailMap T.tail_d_tailMap :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _
      τ₃ := (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (kernel T.d₅)).hom ≫
        kernel.ι T.d₅
      comm₂₃ := (Category.id_comp _).trans (Category.assoc _ _ _) }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 T.tail.exact₀

lemma exact_tailMap_d₅ :
    (ShortComplex.mk T.tailMap T.d₅ T.tailMap_d₅).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have : kernel.lift T.d₅ T.tailMap T.tailMap_d₅ =
      T.tail.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
        (kernel T.d₅)).hom := by
    ext
    rw [kernel.lift_ι]
    rfl
  dsimp
  rw [this]
  exact epi_comp _ _

lemma exactAt_succ (n : ℕ) : T.complex.ExactAt (n + 1) := by
  unfold complex
  match n with
  | 0 => exact (exactAt_augment_one _ _ _).2 T.ex₁
  | 1 => exact (exactAt_augment_succ_succ _ _ _ 0).2 ((exactAt_augment_one _ _ _).2 T.ex₂)
  | 2 => exact (exactAt_augment_succ_succ _ _ _ 1).2 ((exactAt_augment_succ_succ _ _ _ 0).2
      ((exactAt_augment_one _ _ _).2 T.ex₃))
  | 3 => exact (exactAt_augment_succ_succ _ _ _ 2).2 ((exactAt_augment_succ_succ _ _ _ 1).2
      ((exactAt_augment_succ_succ _ _ _ 0).2 ((exactAt_augment_one _ _ _).2 T.ex₄)))
  | 4 => exact (exactAt_augment_succ_succ _ _ _ 3).2 ((exactAt_augment_succ_succ _ _ _ 2).2
      ((exactAt_augment_succ_succ _ _ _ 1).2 ((exactAt_augment_succ_succ _ _ _ 0).2
      ((exactAt_augment_one _ _ _).2 T.exact_tailMap_d₅))))
  | 5 => exact (exactAt_augment_succ_succ _ _ _ 4).2 ((exactAt_augment_succ_succ _ _ _ 3).2
      ((exactAt_augment_succ_succ _ _ _ 2).2 ((exactAt_augment_succ_succ _ _ _ 1).2
      ((exactAt_augment_succ_succ _ _ _ 0).2 ((exactAt_augment_one _ _ _).2
        T.exact_tail_tailMap)))))
  | m + 6 => exact (exactAt_augment_succ_succ _ _ _ (m + 5)).2 (
      (exactAt_augment_succ_succ _ _ _ (m + 4)).2
      ((exactAt_augment_succ_succ _ _ _ (m + 3)).2 ((exactAt_augment_succ_succ _ _ _ (m + 2)).2
      ((exactAt_augment_succ_succ _ _ _ (m + 1)).2 ((exactAt_augment_succ_succ _ _ _ m).2
        ((HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)).2
          (T.tail.exact_succ m)))))))

/-- The augmentation of the spliced complex. -/
noncomputable def resπ : T.complex ⟶ (ChainComplex.single₀ C).obj Z :=
  (T.complex.toSingle₀Equiv Z).symm ⟨T.ε, T.w₁⟩

lemma resπ_f_zero : T.resπ.f 0 = T.ε :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

omit [HasProjectiveResolutions C] in
lemma exact_mk_of_eq {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃} (w : f ≫ g = 0)
    (hw : f ≫ g' = 0) (h : g' = g) (hex : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f g' hw).Exact := by
  subst h
  exact hex

/-- The spliced complex is a projective resolution of `Z`. -/
noncomputable def resolution : ProjectiveResolution Z where
  complex := T.complex
  projective n := by
    match n with
    | 0 => exact T.proj₀
    | 1 => exact T.proj₁
    | 2 => exact T.proj₂
    | 3 => exact T.proj₃
    | 4 => exact T.proj₄
    | 5 => exact T.proj₅
    | n + 6 => exact T.tail.projective n
  π := T.resπ
  quasiIso := ⟨fun n => by
    match n with
    | 0 =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine ⟨exact_mk_of_eq T.w₁ _ T.resπ_f_zero T.ex₀, ?_⟩
        change Epi (T.resπ.f 0)
        rw [T.resπ_f_zero]
        exact T.epi
      all_goals rfl
    | n + 1 =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact T.exactAt_succ n⟩

end TruncRes

end SphericalRips.GrpHom

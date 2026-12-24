module

public import TopComb.Algebra.CategoryModules.EIKSplitting
public import TopComb.Algebra.CategoryModules.EIRestrictionModules
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The Grothendieck group of finitely generated free modules over an EI-category

Let `R` be a nontrivial commutative ring and `Γ` a small category. The rank of the colimit defines a
homomorphism `EIKGroup.freeRank : K₀(RΓ, free) → ℤ` with value `1` on the modules `R Hom(?, y)`, and
the classes of these modules generate `K₀(RΓ, free)` (`EIKGroup.mem_closure_yoneda`).

If `Γ` is an EI-category, the composites `EIKGroup.rankAt x` of the splitting at `x` with the rank
give an isomorphism `EIKGroup.freeKZeroEquiv` of `K₀(RΓ, free)` with the free abelian group on the
isomorphism classes of objects of `Γ`. Compare T. tom Dieck, *Transformation Groups* (de Gruyter,
1987), (11.24), (11.29) and (11.44), Exercise 8.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

/-! ### Families of representables -/

/-- A free module is the direct sum of a family of representable modules. -/
theorem IsFreeCategoryModule.exists_family {M : Γᵒᵖ ⥤ ModuleCat.{u} R}
    (h : IsFreeCategoryModule M) :
    ∃ (ι : Type u) (v : ι → Γ), Nonempty (M ≅ familyModule R v) := by
  classical
  obtain ⟨ι, F, hF, ⟨e⟩⟩ := h
  have hn (i : {i : ι // ¬ IsZero (F i)}) : ∃ y, Nonempty (F i.1 ≅ freeYoneda R y) := by
    obtain ⟨y, _, hy⟩ := (hF i.1).resolve_left i.2
    exact ⟨y, hy⟩
  choose v hv using hn
  let d i := (hv i).some
  let f : ∐ F ⟶ familyModule R v := Sigma.desc fun i =>
    if hz : IsZero (F i) then 0 else (d ⟨i, hz⟩).hom ≫ familyInclusion R v ⟨i, hz⟩
  let g : familyModule R v ⟶ ∐ F := familyDesc v fun i => (d i).inv ≫ Sigma.ι F i.1
  refine ⟨_, v, ⟨e ≪≫ ⟨f, g, ?_, ?_⟩⟩⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    by_cases hz : IsZero (F i)
    · exact hz.eq_of_src _ _
    · rw [Sigma.ι_comp_desc_assoc, dite_eq_right hz, Category.assoc, familyInclusion_desc,
        Iso.hom_inv_id_assoc, Category.comp_id]
  · refine family_hom_ext v fun i => ?_
    rw [familyInclusion_desc_assoc, Category.assoc, Sigma.ι_comp_desc, dite_eq_right i.2,
      Iso.inv_hom_id_assoc, Category.comp_id]

/-! ### The colimit of a representable module -/

/-- The cocone on `R Hom(?, y)` given by the sum of the coefficients. -/
def freeYonedaCocone (R : Type u) [CommRing R] (y : Γ) : Cocone (freeYoneda R y) where
  pt := ModuleCat.of R R
  ι :=
    { app w := ModuleCat.ofHom (Finsupp.lsum R fun _ => LinearMap.id)
      naturality w w' g := by
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
        simp [freeYoneda] }

/-- The colimit of `R Hom(?, y)` is `R`. -/
def freeYonedaCoconeIsColimit (R : Type u) [CommRing R] (y : Γ) :
    IsColimit (freeYonedaCocone R y) where
  desc s := ModuleCat.ofHom (LinearMap.toSpanSingleton R s.pt
    (s.ι.app (op y) (Finsupp.single (𝟙 y) 1)))
  fac s w := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    have h := ConcreteCategory.congr_hom (s.w p.op) (Finsupp.single (𝟙 y) 1)
    simpa [freeYonedaCocone, freeYoneda] using h.symm
  uniq s m hm := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    have h := ConcreteCategory.congr_hom (hm (op y)) (Finsupp.single (𝟙 y) 1)
    refine (congrArg m.hom ?_).trans (h.trans (one_smul R _).symm)
    exact (Finsupp.lsum_single R (fun _ : y ⟶ y => (LinearMap.id : R →ₗ[R] R)) (𝟙 y) 1).symm

/-- The colimit of `R Hom(?, y)` is `R`. -/
def colimFreeYonedaIso (R : Type u) [CommRing R] (y : Γ) :
    colim.obj (freeYoneda R y) ≅ ModuleCat.of R R :=
  (colimit.isColimit _).coconePointUniqueUpToIso (freeYonedaCoconeIsColimit R y)

/-- The colimit of the free module on a family is the free `R`-module on the index set. -/
def colimFamilyEquiv (R : Type u) [CommRing R] {ι : Type u} (v : ι → Γ) :
    (colim.obj (familyModule R v) : ModuleCat.{u} R) ≃ₗ[R] (ι →₀ R) := by
  classical
  have : PreservesColimitsOfSize.{u, u}
      (colim : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
    colimConstAdj.leftAdjoint_preservesColimits
  exact ((colim.mapIso (familySumIso R v) ≪≫
    PreservesCoproduct.iso colim (fun i => freeYoneda R (v i)) ≪≫
    Sigma.mapIso (fun i => colimFreeYonedaIso R (v i)) ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : ι => ModuleCat.of R R)).toLinearEquiv).trans
      (finsuppLEquivDirectSum R R ι).symm

instance colim_additive : (colim : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).Additive := by
  have : (Functor.const Γᵒᵖ : ModuleCat.{u} R ⥤ _).Additive := ⟨rfl⟩
  exact colimConstAdj.left_adjoint_additive

/-- The colimit of a finitely generated module is finitely generated. -/
theorem IsFinitelyGeneratedCategoryModule.finite_colim {M : Γᵒᵖ ⥤ ModuleCat.{u} R}
    (h : IsFinitelyGeneratedCategoryModule M) :
    Module.Finite R (colim.obj M : ModuleCat.{u} R) := by
  obtain ⟨ι, F, hι, hF, p, hp⟩ := h
  have h1 : IsFinitelyGeneratedCategoryModule (∐ F) := ⟨ι, F, hι, hF, 𝟙 _, inferInstance⟩
  obtain ⟨κ, v, w, hκ⟩ : ∃ (κ : Type u) (v : κ → Γ) (q : familyModule R v ⟶ ∐ F),
      Finite κ ∧ Epi q := by
    classical
    have hn (i : {i : ι // ¬ IsZero (F i)}) : ∃ y, Nonempty (F i.1 ≅ freeYoneda R y) := by
      obtain ⟨y, _, hy⟩ := (hF i.1).resolve_left i.2
      exact ⟨y, hy⟩
    choose v hv using hn
    refine ⟨_, v, familyDesc v fun i => (hv i).some.inv ≫ Sigma.ι F i.1, inferInstance,
      ⟨fun a b hab => Sigma.hom_ext _ _ fun i => ?_⟩⟩
    by_cases hz : IsZero (F i)
    · exact hz.eq_of_src _ _
    · have := congrArg (fun t => familyInclusion R v ⟨i, hz⟩ ≫ t) hab
      simp only [familyInclusion_desc_assoc, Category.assoc, cancel_epi] at this
      exact this
  have := hκ.1
  have := hκ.2
  have : Module.Finite R (colim.obj (familyModule R v) : ModuleCat.{u} R) :=
    Module.Finite.equiv (colimFamilyEquiv R v).symm
  have : (colim : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction colimConstAdj
  exact Module.Finite.of_surjective (colim.map (w ≫ p)).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The colimit of a free module is a free `R`-module. -/
theorem IsFreeCategoryModule.free_colim {M : Γᵒᵖ ⥤ ModuleCat.{u} R}
    (h : IsFreeCategoryModule M) : Module.Free R (colim.obj M : ModuleCat.{u} R) := by
  obtain ⟨ι, v, ⟨e⟩⟩ := h.exists_family
  exact Module.Free.of_equiv
    ((colim.mapIso e).toLinearEquiv.trans (colimFamilyEquiv R v)).symm

/-- If the free module on a family of objects is finitely generated, the family is finite. -/
theorem finite_of_isFinitelyGenerated [Nontrivial R] {ι : Type u} {v : ι → Γ}
    (h : IsFinitelyGeneratedCategoryModule (familyModule R v)) : Finite ι := by
  have := h.finite_colim
  have : Module.Finite R (ι →₀ R) := Module.Finite.equiv (colimFamilyEquiv R v)
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := R) (ι := ι))

namespace EIKGroup

/-! ### The rank -/

/-- The class of `R Hom(?, y)`, with the identity automorphism, in each of the K-groups. -/
def yonedaGen (k : EIKKind) (R : Type u) [CommRing R] (y : Γ) : EIKGenerator k R Γ :=
  let h := freeYoneda_free_finitelyGenerated R y
  ⟨freeYoneda R y, h.2, h.1.projective, fun _ => h.1, Iso.refl _, fun _ => rfl⟩

variable (R Γ) in
/-- **The rank** `K₀(RΓ, free) → ℤ`: the class of `M` goes to the rank of the free `R`-module
`colim M`. -/
def freeRank [Nontrivial R] : categoryFreeKZero R Γ →+ ℤ :=
  lift (fun A => (Module.finrank R (colim.obj A.obj : ModuleCat.{u} R) : ℤ)) (by
    intro r hr
    cases hr with
    | iso A B e he =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero,
        (colim.mapIso e).toLinearEquiv.finrank_eq]
    | zero A h =>
      rw [FreeAbelianGroup.lift_apply_of]
      have := ModuleCat.isZero_iff_subsingleton.1 (colim.map_isZero h)
      exact_mod_cast Module.finrank_eq_zero_of_subsingleton R (colim.obj A.obj : ModuleCat.{u} R)
    | split A B C i p hip h hi hp =>
      have e := (h.map (colim : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R)).isoBinaryBiproduct ≪≫
        ModuleCat.biprodIsoProd _ _
      have := (A.free (Or.inl rfl)).free_colim
      have := (C.free (Or.inl rfl)).free_colim
      have := A.finite.finite_colim
      have := C.finite.finite_colim
      have h1 := e.toLinearEquiv.finrank_eq
      rw [map_sub, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_eq_zero, ← Nat.cast_add]
      exact congrArg _ (h1.trans (Module.finrank_prod (R := R)
        (M := (colim.obj A.obj : ModuleCat.{u} R)) (M' := (colim.obj C.obj : ModuleCat.{u} R))))
    | reduced A hk h => cases hk
    | compose A hk a => exact hk.elim
    | signed A hk h => rcases hk with hk | hk <;> cases hk
    | identity A hk h => rcases hk with hk | hk <;> cases hk)

theorem freeRank_cls [Nontrivial R] (A : EIKGenerator .free R Γ) :
    freeRank R Γ (cls A) = Module.finrank R (colim.obj A.obj : ModuleCat.{u} R) :=
  lift_cls _ _ _

/-- The rank of `R Hom(?, y)` is `1`. -/
@[simp]
theorem freeRank_yoneda [Nontrivial R] (y : Γ) : freeRank R Γ (cls (yonedaGen .free R y)) = 1 := by
  rw [freeRank_cls]
  have h : Module.finrank R (colim.obj (freeYoneda R y) : ModuleCat.{u} R) = 1 :=
    (colimFreeYonedaIso R y).toLinearEquiv.finrank_eq.trans (Module.finrank_self R)
  exact_mod_cast h

/-! ### Generation by representables -/

/-- Reindexing the free module on a family. -/
def familyReindexIso {ι κ : Type u} (e : ι ≃ κ) (v : κ → Γ) :
    familyModule R (v ∘ e) ≅ familyModule R v where
  hom := familyDesc _ fun i => familyInclusion R v (e i)
  inv := familyDesc _ fun j => eqToHom (by simp) ≫ familyInclusion R (v ∘ e) (e.symm j)
  hom_inv_id := family_hom_ext _ fun i => by
    rw [familyInclusion_desc_assoc, familyInclusion_desc, Category.comp_id]
    have key : ∀ (i' : ι) (h : i' = i), eqToHom (by rw [h]) ≫
        familyInclusion R (v ∘ e) i' = familyInclusion R (v ∘ e) i := by
      rintro _ rfl
      simp
    exact key _ (e.symm_apply_apply i)
  inv_hom_id := family_hom_ext _ fun j => by
    rw [familyInclusion_desc_assoc, Category.assoc, familyInclusion_desc, Category.comp_id]
    have key : ∀ (j' : κ) (h : j' = j), eqToHom (by rw [h]) ≫
        familyInclusion R v j' = familyInclusion R v j := by
      rintro _ rfl
      simp
    exact key _ (e.apply_symm_apply j)

/-- The split sequence `R Hom(?, v none) → ⊕_i R Hom(?, v i) → ⊕_j R Hom(?, v (some j))`. -/
def optionSplitting (R : Type u) [CommRing R] {ι : Type u} (v : Option ι → Γ) :
    (ShortComplex.mk (familyInclusion R v none)
      (familyDesc v fun i => match i with
        | none => (0 : freeYoneda R (v none) ⟶ familyModule R (v ∘ some))
        | some j => familyInclusion R (v ∘ some) j) (familyInclusion_desc _ _ _)).Splitting where
  r := familyDesc v fun i => match i with
    | none => 𝟙 (freeYoneda R (v none))
    | some _ => 0
  s := familyDesc (v ∘ some) fun j => familyInclusion R v (some j)
  f_r := familyInclusion_desc _ _ _
  s_g := family_hom_ext _ fun j => by
    rw [familyInclusion_desc_assoc, familyInclusion_desc]
    exact (Category.comp_id _).symm
  id := family_hom_ext _ fun i => by
    dsimp only
    rw [Preadditive.comp_add, familyInclusion_desc_assoc, familyInclusion_desc_assoc,
      Category.comp_id]
    cases i with
    | none => simp
    | some j =>
      dsimp only
      rw [familyInclusion_desc, zero_comp, zero_add]

/-- **The representables generate** `K₀(RΓ, free)`. -/
theorem mem_closure_yoneda [Nontrivial R] (a : categoryFreeKZero R Γ) :
    a ∈ AddSubgroup.closure (Set.range fun y : Γ => cls (yonedaGen .free R y)) := by
  have key (ι : Type u) [Finite ι] : ∀ (v : ι → Γ) (A : EIKGenerator .free R Γ),
      Nonempty (A.obj ≅ familyModule R v) →
        cls A ∈ AddSubgroup.closure (Set.range fun y : Γ => cls (yonedaGen .free R y)) := by
    induction ι using Finite.induction_empty_option with
    | of_equiv e ih =>
      rintro v A ⟨d⟩
      exact ih (v ∘ e) A ⟨d ≪≫ (familyReindexIso e v).symm⟩
    | h_empty =>
      rintro v A ⟨d⟩
      rw [cls_zero (A := A)]
      · exact zero_mem _
      · refine IsZero.of_iso ?_ d
        exact (IsZero.iff_id_eq_zero _).2 (family_hom_ext v fun i => i.elim)
    | h_option ih =>
      rintro v A ⟨d⟩
      have hs := optionSplitting R v
      let B : EIKGenerator .free R Γ := by
        refine ⟨familyModule R (v ∘ some), ⟨_, fun j => freeYoneda R (v (some j)), inferInstance,
          fun j => Or.inr ⟨_, trivial, ⟨Iso.refl _⟩⟩, (familySumIso R (v ∘ some)).inv,
          inferInstance⟩, ?_, fun _ => ?_, Iso.refl _, fun _ => rfl⟩
        · exact IsFreeCategoryModule.projective ⟨_, fun j => freeYoneda R (v (some j)),
            fun j => Or.inr ⟨_, trivial, ⟨Iso.refl _⟩⟩, ⟨familySumIso R (v ∘ some)⟩⟩
        · exact ⟨_, fun j => freeYoneda R (v (some j)),
            fun j => Or.inr ⟨_, trivial, ⟨Iso.refl _⟩⟩, ⟨familySumIso R (v ∘ some)⟩⟩
      have hA : A.aut.hom = 𝟙 _ := A.trivial id
      let S := ShortComplex.mk (familyInclusion R v none ≫ d.inv)
        (d.hom ≫ familyDesc v fun i => match i with
          | none => (0 : freeYoneda R (v none) ⟶ familyModule R (v ∘ some))
          | some j => familyInclusion R (v ∘ some) j) (by
            rw [Category.assoc, Iso.inv_hom_id_assoc, familyInclusion_desc])
      have hS : S.Splitting := hs.ofIso (ShortComplex.isoMk (Iso.refl _) d.symm (Iso.refl _)
        (by simp [S]) (by simp [S]))
      rw [cls_split (A := yonedaGen .free R (v none)) (B := A) (C := B) hS
        ((Category.id_comp _).trans (by rw [hA]; exact (Category.comp_id _).symm))
        ((by rw [hA]; exact Category.id_comp _ : _ = _).trans (Category.comp_id _).symm)]
      exact add_mem (AddSubgroup.subset_closure ⟨_, rfl⟩) (ih (v ∘ some) B ⟨Iso.refl _⟩)
  induction a using induction with
  | hz => exact zero_mem _
  | hg A =>
    obtain ⟨ι, v, ⟨e⟩⟩ := (A.free (Or.inl rfl)).exists_family
    have : Finite ι := by
      obtain ⟨κ, F, hκ, hF, p, hp⟩ := A.finite
      exact finite_of_isFinitelyGenerated (R := R) (v := v)
        ⟨κ, F, hκ, hF, p ≫ e.hom, inferInstance⟩
    exact key ι v A ⟨e⟩
  | hn _ h => exact neg_mem h
  | ha _ _ h h' => exact add_mem h h'

/-! ### EI-categories -/

section EI

variable [IsEICategory Γ] [Nontrivial R]

variable (R) in
/-- The rank of the splitting at `x`. -/
def rankAt (x : Γ) : categoryFreeKZero R Γ →+ ℤ :=
  (freeRank R (PointCat x)).comp (splitAt .free R x)

/-- The rank at `x` of `R Hom(?, y)` is `1` if `x ≅ y`. -/
theorem rankAt_yoneda {x y : Γ} (h : Nonempty (x ≅ y)) :
    rankAt R x (cls (yonedaGen .free R y)) = 1 := by
  unfold rankAt splitAt
  rw [AddMonoidHom.comp_apply, map_cls]
  refine (congrArg _ (cls_iso (B := yonedaGen .free R (pointObj x))
    (splittingFreeYonedaIso R h.some) ?_)).trans (freeRank_yoneda _)
  have h1 : ((yonedaGen .free R y).map (splitting_preservesFreeGenerators R x)).aut.hom = 𝟙 _ :=
    EIKGenerator.trivial _ id
  rw [h1]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The rank at `x` of `R Hom(?, y)` is `0` if `x` and `y` are not isomorphic. -/
theorem rankAt_yoneda_other {x y : Γ} (h : IsEmpty (x ≅ y)) :
    rankAt R x (cls (yonedaGen .free R y)) = 0 := by
  unfold rankAt splitAt
  rw [AddMonoidHom.comp_apply, map_cls, cls_zero, map_zero]
  exact (Functor.isZero_iff _).2 fun a =>
    ModuleCat.isZero_iff_subsingleton.2 (splitting_freeYoneda_isZero h a)

/-- The rank at `x` depends only on the isomorphism class of `x`. -/
theorem rankAt_congr {x y : Γ} (h : Nonempty (x ≅ y)) (a : categoryFreeKZero R Γ) :
    rankAt R x a = rankAt R y a := by
  refine AddMonoidHom.eqOn_closure (f := rankAt R x) (g := rankAt R y) ?_ (mem_closure_yoneda a)
  rintro _ ⟨z, rfl⟩
  by_cases hz : Nonempty (x ≅ z)
  · exact (rankAt_yoneda hz).trans (rankAt_yoneda ⟨h.some.symm ≪≫ hz.some⟩).symm
  · exact (rankAt_yoneda_other (not_nonempty_iff.1 hz)).trans (rankAt_yoneda_other
      (not_nonempty_iff.1 fun e => hz ⟨h.some ≪≫ e.some⟩)).symm

variable {ι : Type*} (v : ι → Γ) (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
  (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z))

variable (R) in
/-- The homomorphism from the free abelian group on `ι` with values the classes of the modules
`R Hom(?, v i)`. -/
def yonedaSum : (ι →₀ ℤ) →+ categoryFreeKZero R Γ :=
  (Finsupp.linearCombination ℤ fun i => cls (yonedaGen .free R (v i))).toAddMonoidHom

omit [IsEICategory Γ] [Nontrivial R] in
@[simp]
theorem yonedaSum_single (i : ι) (n : ℤ) :
    yonedaSum R v (Finsupp.single i n) = n • cls (yonedaGen .free R (v i)) :=
  Finsupp.linearCombination_single _ _ _

include unique in
theorem rankAt_yonedaSum (a : ι →₀ ℤ) (i : ι) : rankAt R (v i) (yonedaSum R v a) = a i := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.add_apply]
  | single j n =>
    rw [yonedaSum_single, map_zsmul]
    by_cases h : j = i
    · subst h
      rw [rankAt_yoneda ⟨Iso.refl _⟩, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rw [rankAt_yoneda_other ⟨fun e => h (unique _ _ ⟨e⟩).symm⟩, smul_zero,
        Finsupp.single_eq_of_ne (Ne.symm h)]

variable (R) in
/-- **`K₀(RΓ, free)` of an EI-category** is free abelian on the classes of the modules
`R Hom(?, v i)`, for representatives `v i` of the isomorphism classes of objects. The coordinate at
`i` is the rank of the splitting at `v i`. -/
def freeKZeroEquiv : (ι →₀ ℤ) ≃+ categoryFreeKZero R Γ :=
  AddEquiv.ofBijective (yonedaSum R v)
    ⟨fun a b h => Finsupp.ext fun i => by
      rw [← rankAt_yonedaSum (R := R) v unique a i, h, rankAt_yonedaSum v unique b i],
    fun a => by
      refine (AddSubgroup.closure_le (yonedaSum R v).range).2 ?_ (mem_closure_yoneda a)
      rintro _ ⟨y, rfl⟩
      obtain ⟨i, ⟨e⟩⟩ := covers y
      refine ⟨Finsupp.single i 1, (yonedaSum_single v i 1).trans ((one_smul ℤ _).trans ?_)⟩
      refine cls_iso (A := yonedaGen .free R (v i)) (B := yonedaGen .free R y)
        ((freeYonedaFunctor R Γ).mapIso e) ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm⟩

theorem freeKZeroEquiv_single (i : ι) :
    freeKZeroEquiv R v unique covers (Finsupp.single i 1) = cls (yonedaGen .free R (v i)) :=
  (yonedaSum_single v i 1).trans (one_smul ℤ _)

theorem freeKZeroEquiv_symm_apply (a : categoryFreeKZero R Γ) (i : ι) :
    (freeKZeroEquiv R v unique covers).symm a i = rankAt R (v i) a := by
  obtain ⟨b, rfl⟩ := (freeKZeroEquiv R v unique covers).surjective a
  rw [AddEquiv.symm_apply_apply]
  exact (rankAt_yonedaSum v unique b i).symm

end EI

end EIKGroup

end TopComb

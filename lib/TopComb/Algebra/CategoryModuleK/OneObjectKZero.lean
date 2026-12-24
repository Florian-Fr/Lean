module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TopComb.Algebra.CategoryModuleK.OneObjectKOne
public import TopComb.Algebra.CategoryModules.EIKZero
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# `K₀` of a category with one object

Let `Γ` be a small category in which all objects are isomorphic to `x`. The functor
`M ↦ Hom(R Hom(?, x), M) ≅ M(x)` is an equivalence from the category of finitely generated
projective `RΓ`-modules to the category of finitely generated projective right modules over the ring
`End (R Hom(?, x)) = R[End x]`. We deduce that `K₀(RΓ)` is the group `K₀` of the ring `R[End x]`.
For the category `Γ_x` of an object `x` of an EI-category this is the group `K₀` of the group ring
`R[Aut x]`; see (11.44), Exercise 10, of Chapter I of T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987).

* `coyoneda_map_bijective_of_retract`, `exists_retract_of_finite_projective`: for an object `X` of
  an idempotent complete preadditive category, `Hom(X, -)` is an equivalence from the retracts of
  finite sums of copies of `X` to the finitely generated projective right `End X`-modules;
* `ringKZeroCongr`: isomorphic rings have isomorphic groups `K₀`;
* `oneObjectKZeroEquiv`, `pointKZeroEquiv`: the isomorphisms `K₀(RΓ) ≅ K₀(R[End x])` and
  `K₀(R[x]) ≅ K₀(R[Aut x])`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulOpposite TauCeti

universe v u

namespace TopComb

/-! ### Retracts of finite sums of copies of an object -/

section Retracts

variable {C : Type u} [Category.{v} C] [Preadditive C] {X F : C} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A frame of `F` identifies the right `End X`-module `Hom(X, F)` with `(End X)^ι`. -/
def ObjectFrame.homEquiv (φ : ObjectFrame X F ι) :
    (preadditiveCoyonedaObj X).obj F ≃ₗ[(End X)ᵐᵒᵖ] (ι → (End X)ᵐᵒᵖ) where
  toFun g a := op (.of ((g : X ⟶ F) ≫ φ.proj a))
  map_add' g h := funext fun a => congrArg op (End.ext (Preadditive.add_comp _ _ _ _ _ _))
  map_smul' r g := funext fun a => congrArg op (End.ext (Category.assoc _ _ _))
  invFun c := (∑ a, (c a).unop.asHom ≫ φ.incl a : X ⟶ F)
  left_inv g := by
    have h (g : X ⟶ F) : ∑ a, (g ≫ φ.proj a) ≫ φ.incl a = g := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, φ.sum_proj_incl, Category.comp_id]
    exact h g
  right_inv c := by
    refine funext fun b => congrArg op (End.ext ?_)
    change (∑ a, (c a).unop.asHom ≫ φ.incl a) ≫ φ.proj b = (c b).unop.asHom
    rw [Preadditive.sum_comp, Finset.sum_eq_single b]
    · rw [Category.assoc, φ.incl_proj, ite_eq_left rfl, Category.comp_id]
    · intro a _ ha
      rw [Category.assoc, φ.incl_proj, ite_eq_right ha, comp_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- If `P` is a retract of a finite sum of copies of `X`, then `Hom(X, P)` is a finitely generated
projective right `End X`-module. -/
theorem coyoneda_finite_projective (φ : ObjectFrame X F ι) {P : C} (r : Retract P F) :
    finiteProjectiveModules (End X)ᵐᵒᵖ ((preadditiveCoyonedaObj X).obj P) := by
  refine (finiteProjectiveModules (End X)ᵐᵒᵖ).prop_of_retract
    (r.map (preadditiveCoyonedaObj X)) ?_
  exact finiteProjectiveModules_iff.2
    ⟨Module.Finite.equiv φ.homEquiv.symm, Module.Projective.of_equiv φ.homEquiv.symm⟩

/-- If `P` is a retract of a finite sum of copies of `X`, then `Hom(X, -)` is a bijection from
`Hom(P, N)` to the linear maps `Hom(X, P) → Hom(X, N)`. -/
theorem coyoneda_map_bijective_of_retract (φ : ObjectFrame X F ι) {P : C} (r : Retract P F)
    (N : C) : Function.Bijective
      ((preadditiveCoyonedaObj X).map : (P ⟶ N) → (_ ⟶ (preadditiveCoyonedaObj X).obj N)) := by
  have hr (Z : C) (g : Z ⟶ P) :
      ∑ a, ((g ≫ r.i) ≫ φ.proj a) ≫ φ.incl a ≫ r.r = g := by
    calc _ = (g ≫ r.i) ≫ (∑ a, φ.proj a ≫ φ.incl a) ≫ r.r := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = g := by
          rw [φ.sum_proj_incl, Category.id_comp, Category.assoc, r.retract, Category.comp_id]
  constructor
  · intro f g h
    have h' (a : X ⟶ P) : a ≫ f = a ≫ g := ConcreteCategory.congr_hom h a
    calc f = (∑ a, ((𝟙 P ≫ r.i) ≫ φ.proj a) ≫ φ.incl a ≫ r.r) ≫ f := by
          rw [hr, Category.id_comp]
      _ = (∑ a, ((𝟙 P ≫ r.i) ≫ φ.proj a) ≫ φ.incl a ≫ r.r) ≫ g := by
          rw [Preadditive.sum_comp, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Category.assoc, Category.assoc _ (φ.incl a ≫ r.r) g, h' (φ.incl a ≫ r.r)]
      _ = g := by rw [hr, Category.id_comp]
  · intro θ
    refine ⟨∑ a, r.i ≫ φ.proj a ≫ (θ.hom (φ.incl a ≫ r.r : X ⟶ P) : X ⟶ N), ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : X ⟶ P) => ?_)
    change g ≫ ∑ a, r.i ≫ φ.proj a ≫ (θ.hom (φ.incl a ≫ r.r : X ⟶ P) : X ⟶ N) = θ.hom g
    have h1 (a : ι) : g ≫ r.i ≫ φ.proj a ≫ (θ.hom (φ.incl a ≫ r.r : X ⟶ P) : X ⟶ N) =
        θ.hom (((g ≫ r.i) ≫ φ.proj a) ≫ φ.incl a ≫ r.r : X ⟶ P) := by
      refine Eq.trans ?_ (θ.hom.map_smul (op (End.of ((g ≫ r.i) ≫ φ.proj a)))
        (φ.incl a ≫ r.r : X ⟶ P)).symm
      change g ≫ r.i ≫ φ.proj a ≫ (θ.hom (φ.incl a ≫ r.r : X ⟶ P) : X ⟶ N) =
        ((g ≫ r.i) ≫ φ.proj a) ≫ (θ.hom (φ.incl a ≫ r.r : X ⟶ P) : X ⟶ N)
      exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
    rw [Preadditive.comp_sum, Finset.sum_congr rfl fun a _ => h1 a]
    refine (map_sum θ.hom _ _).symm.trans (congrArg θ.hom (hr X g))

/-- If the category is idempotent complete, then every finitely generated projective right
`End X`-module is isomorphic to `Hom(X, P)` for a retract `P` of a finite sum of copies of `X`. -/
theorem exists_retract_of_finite_projective [IsIdempotentComplete C]
    (hX : ∀ n : ℕ, ∃ F : C, Nonempty (ObjectFrame X F (Fin n))) (M : ModuleCat.{v} (End X)ᵐᵒᵖ)
    (hM : finiteProjectiveModules (End X)ᵐᵒᵖ M) :
    ∃ (n : ℕ) (F P : C) (_ : ObjectFrame X F (Fin n)) (_ : Retract P F),
      Nonempty ((preadditiveCoyonedaObj X).obj P ≅ M) := by
  obtain ⟨h1, h2⟩ := finiteProjectiveModules_iff.1 hM
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (End X)ᵐᵒᵖ M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  obtain ⟨F, ⟨φ⟩⟩ := hX n
  let T := preadditiveCoyonedaObj X
  let q : T.obj F ⟶ M := ModuleCat.ofHom (p ∘ₗ φ.homEquiv.toLinearMap)
  let j : M ⟶ T.obj F := ModuleCat.ofHom (φ.homEquiv.symm.toLinearMap ∘ₗ s)
  have hjq : j ≫ q = 𝟙 M := ModuleCat.hom_ext (LinearMap.ext fun m => by
    change p (φ.homEquiv (φ.homEquiv.symm (s m))) = m
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hs m)
  obtain ⟨e, he⟩ := (coyoneda_map_bijective_of_retract φ (Retract.refl F) F).2 (q ≫ j)
  have hee : e ≫ e = e := (coyoneda_map_bijective_of_retract φ (Retract.refl F) F).1 (by
    change T.map (e ≫ e) = T.map e
    rw [T.map_comp, he, Category.assoc, reassoc_of% hjq])
  obtain ⟨P, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split F e hee
  have he' : T.map r ≫ T.map i = q ≫ j := by rw [← T.map_comp, hri, he]
  have hi' : T.map i ≫ T.map r = 𝟙 _ := by rw [← T.map_comp, hir, T.map_id]
  refine ⟨n, F, P, φ, ⟨i, r, hir⟩, ⟨⟨T.map i ≫ q, j ≫ T.map r, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc q, ← he', Category.assoc, hi', Category.comp_id, hi']
  · rw [Category.assoc, ← Category.assoc (T.map r), he', Category.assoc, hjq, Category.comp_id, hjq]

end Retracts

/-! ### Isomorphic rings -/

section RingEquiv

variable {S T : Type u} [Ring S] [Ring T]

/-- Restriction along an isomorphism of rings preserves and detects finitely generated projective
modules. -/
theorem finiteProjectiveModules_inverseImage (e : S ≃+* T) :
    (finiteProjectiveModules S).inverseImage
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor = finiteProjectiveModules T := by
  ext M
  let N : ModuleCat S := (ModuleCat.restrictScalars e.toRingHom).obj M
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : S →+* T) (e.symm : T →+* S)
  let f : N ≃ₛₗ[(e : S →+* T)] M :=
    { AddEquiv.refl M with map_smul' := fun _ _ => rfl }
  constructor
  · intro h
    have h1 : Module.Finite S N := (finiteProjectiveModules_iff.1 h).1
    have h2 : Module.Projective S N := (finiteProjectiveModules_iff.1 h).2
    exact finiteProjectiveModules_iff.2 ⟨Module.Finite.of_surjective f.toLinearMap f.surjective,
      Module.Projective.of_equiv f⟩
  · intro h
    obtain ⟨h1, h2⟩ := finiteProjectiveModules_iff.1 h
    exact finiteProjectiveModules_iff.2
      ⟨Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective,
      Module.Projective.of_equiv f.symm⟩

/-- The categories of finitely generated projective right modules over isomorphic rings are
equivalent, by restriction. -/
def finiteProjectiveRightCongr (e : S ≃+* T) :
    FiniteProjectiveRight T ≌ FiniteProjectiveRight S :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.op e)).congrFullSubcategory
    (finiteProjectiveModules_inverseImage (RingEquiv.op e))

/-- Isomorphic rings have isomorphic groups `K₀`. -/
def ringKZeroCongr (e : S ≃+* T) : TauCeti.KZero S ≃+ TauCeti.KZero T :=
  SplitK0.mapEquiv (finiteProjectiveRightCongr e).symm

end RingEquiv

/-! ### The category with one object -/

section OneObject

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] {x : Γ}

/-- The standard free modules are finitely generated and projective. -/
theorem standardFree_finite_projective (x : Γ) (ι : Type) [Finite ι] :
    IsFinitelyGeneratedCategoryModule (standardFree R x ι) ∧ Projective (standardFree R x ι) :=
  ⟨(standardGen x ι (Iso.refl (standardFree R x ι))).finite,
    (standardGen x ι (Iso.refl (standardFree R x ι))).projective⟩

/-- If all objects of `Γ` are isomorphic to `x`, then the finitely generated projective modules are
the retracts of the finite sums of copies of `R Hom(?, x)`. -/
theorem finite_projective_iff_retract (hx : ∀ y : Γ, Nonempty (y ≅ x)) (P : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (IsFinitelyGeneratedCategoryModule P ∧ Projective P) ↔
      ∃ (n : ℕ) (F : Γᵒᵖ ⥤ ModuleCat.{u} R) (_ : ObjectFrame (freeYoneda R x) F (Fin n)),
        Nonempty (Retract P F) := by
  constructor
  · rintro ⟨⟨ι, G, hι, hG, p, hp⟩, hP⟩
    obtain ⟨n, ⟨φ⟩⟩ := ObjectFrame.exists_of_free (M := ∐ G) hx ⟨ι, G, hG, ⟨Iso.refl _⟩⟩
      ⟨ι, G, hι, hG, 𝟙 _, inferInstance⟩
    exact ⟨n, _, φ, ⟨⟨Projective.factorThru (𝟙 P) p, p, Projective.factorThru_comp _ _⟩⟩⟩
  · rintro ⟨n, F, φ, ⟨r⟩⟩
    obtain ⟨⟨ι, G, hι, hG, p, hp⟩, hP⟩ := standardFree_finite_projective (R := R) x (Fin n)
    let e := (standardFrame R x (Fin n)).frameIso φ
    have h1 : Epi r.r := ⟨fun a b h => by
      rw [← Category.id_comp a, ← Category.id_comp b, ← r.retract, Category.assoc, Category.assoc,
        h]⟩
    have h2 : Projective F := Projective.of_iso e hP
    exact ⟨⟨ι, G, hι, hG, p ≫ e.hom ≫ r.r, inferInstance⟩, ⟨fun f g _ => by
      refine ⟨r.i ≫ Projective.factorThru (r.r ≫ f) g, ?_⟩
      rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, r.retract,
        Category.id_comp]⟩⟩

variable (hx : ∀ y : Γ, Nonempty (y ≅ x))

/-- The functor `P ↦ Hom(R Hom(?, x), P)` on the finitely generated projective modules. -/
def oneObjectModules :
    EIKCategory .projective R Γ ⥤ FiniteProjectiveRight (End (freeYoneda R x)) :=
  ObjectProperty.lift _ ((eikObjects .projective R Γ).ι ⋙ preadditiveCoyonedaObj (freeYoneda R x))
    fun P => by
      obtain ⟨n, F, φ, ⟨r⟩⟩ := (finite_projective_iff_retract hx P.obj).1
        ⟨P.property.1, P.property.2.1⟩
      exact coyoneda_finite_projective φ r

/-- **The finitely generated projective `RΓ`-modules are the finitely generated projective right
modules over the ring `End (R Hom(?, x))`.** -/
theorem oneObjectModules_isEquivalence : (oneObjectModules (R := R) hx).IsEquivalence := by
  have key (P : EIKCategory .projective R Γ) (N : Γᵒᵖ ⥤ ModuleCat.{u} R) :
      Function.Bijective ((preadditiveCoyonedaObj (freeYoneda R x)).map :
        (P.obj ⟶ N) → (_ ⟶ (preadditiveCoyonedaObj (freeYoneda R x)).obj N)) := by
    obtain ⟨n, F, φ, ⟨r⟩⟩ := (finite_projective_iff_retract hx P.obj).1
      ⟨P.property.1, P.property.2.1⟩
    exact coyoneda_map_bijective_of_retract φ r N
  exact
    { faithful := ⟨fun {P N} f g h => ObjectProperty.hom_ext _
        ((key P N.obj).1 (congrArg (fun k => k.hom) h))⟩
      full := ⟨fun {P N} θ => by
        obtain ⟨f, hf⟩ := (key P N.obj).2 θ.hom
        exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
      essSurj := ⟨fun M => by
        obtain ⟨n, F, P, φ, r, ⟨e⟩⟩ := exists_retract_of_finite_projective
          (fun n => ⟨_, ⟨standardFrame R x (Fin n)⟩⟩) M.obj M.property
        have h := (finite_projective_iff_retract hx P).2 ⟨n, F, φ, ⟨r⟩⟩
        exact ⟨⟨P, h.1, h.2, fun h' => absurd h' (by rintro (h | h) <;> cases h)⟩,
          ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

/-- `K₀(RΓ)` is the group `K₀` of the ring `End (R Hom(?, x))`, if all objects of `Γ` are isomorphic
to `x`. -/
def oneObjectKZeroEquiv :
    categoryKZero R Γ ≃+ TauCeti.KZero (End (freeYoneda R x)) :=
  have := oneObjectModules_isEquivalence (R := R) hx
  (EIKGroup.splitEquiv (Or.inl rfl)).trans
    (SplitK0.mapEquiv.{u + 1, u} (oneObjectModules hx).asEquivalence)

/-- `oneObjectKZeroEquiv` maps `[P]` to the class of the right module `Hom(R Hom(?, x), P)`. -/
theorem oneObjectKZeroEquiv_cls (A : EIKGenerator .projective R Γ) :
    oneObjectKZeroEquiv hx (EIKGroup.cls A) =
      SplitK0.of.{u} ((oneObjectModules hx).obj A.forget) := by
  have := oneObjectModules_isEquivalence (R := R) hx
  refine (congrArg (SplitK0.mapEquiv.{u + 1, u} (oneObjectModules hx).asEquivalence)
    (EIKGroup.toSplit_cls (Or.inl rfl) A)).trans ?_
  exact SplitK0.mapEquiv_of _ _

variable (R) in
/-- **`K₀(R[x])` is the group `K₀` of the group ring `R[Aut x]`** (tom Dieck, *Transformation
Groups*, (11.44), Exercise 10): the split Grothendieck group of the finitely generated projective
right modules. -/
def pointKZeroEquiv [IsEICategory Γ] (x : Γ) :
    categoryKZero R (PointCat x) ≃+ TauCeti.KZero (MonoidAlgebra R (Aut x)) :=
  (oneObjectKZeroEquiv (x := pointObj x) fun _ => ⟨Iso.refl _⟩).trans
    (ringKZeroCongr (groupAlgebraEndEquiv R x)).symm

/-- The Yoneda isomorphism `Hom(R Hom(?, y), P) ≅ P(y)` is natural in `y`. -/
theorem freeYonedaHomEquiv_map_comp (P : Γᵒᵖ ⥤ ModuleCat.{u} R) {y z : Γ} (a : y ⟶ z)
    (f : freeYoneda R z ⟶ P) :
    freeYonedaHomEquiv P y ((freeYonedaFunctor R Γ).map a ≫ f) =
      P.map a.op (freeYonedaHomEquiv P z f) := by
  change f.app (.op y) (Finsupp.mapDomain (fun b => b ≫ a) (Finsupp.single (𝟙 y) (1 : R))) =
    P.map a.op (f.app (.op z) (Finsupp.single (𝟙 z) 1))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (f.naturality a.op) (Finsupp.single (𝟙 z) 1))
  change _ = f.app (.op y) (Finsupp.mapDomain (fun b => a ≫ b) (Finsupp.single (𝟙 z) (1 : R)))
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Category.id_comp, Category.comp_id]

/-- The right module of `P` is `P(x)`: an element `r g` of the group ring `R[Aut x]` acts on `P(x)`
from the right by `m ↦ r P(g)(m)`. -/
theorem freeYonedaHomEquiv_groupAlgebra_smul [IsEICategory Γ] (x : Γ)
    (P : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) (f : freeYoneda R (pointObj x) ⟶ P) (g : Aut x) (r : R) :
    freeYonedaHomEquiv P (pointObj x)
        ((groupAlgebraEndEquiv R x (MonoidAlgebra.single g r)).asHom ≫ f) =
      r • P.map (InducedCategory.homMk g.asIso.hom : pointObj x ⟶ pointObj x).op
        (freeYonedaHomEquiv P (pointObj x) f) := by
  have h : (groupAlgebraEndEquiv R x (MonoidAlgebra.single g r)).asHom =
      r • (freeYonedaFunctor R (PointCat x)).map (InducedCategory.homMk g.asIso.hom) := by
    refine Eq.trans (congrArg (fun a => (monoidAlgebraEnd R (pointObj x) a).asHom) ?_)
      (monoidAlgebraEnd_single (pointObj x) (pointEndEquiv x g) r)
    exact MonoidAlgebra.domCongr_single (R := R) (A := R) _ _ _
  rw [h, Linear.smul_comp, map_smul, freeYonedaHomEquiv_map_comp]

end OneObject

end TopComb

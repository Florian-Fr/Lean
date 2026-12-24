module

public import TopComb.Algebra.CategoryModuleK.OneObjectKZero

/-!
# The class of a module over the category of a point in `K₀` of the group ring

Let `x` be an object of an EI-category. A module `P` over the category `Γ_x` is the same as the
right module `P(x)` over the group ring `R[Aut x]`, in which `r g` acts by `m ↦ r P(g)(m)`. We show
that the isomorphism `pointKZeroEquiv` of `K₀(R[x])` with `K₀` of the group ring maps the class of
`P` to the class of this right module (`pointKZeroEquiv_cls`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulOpposite TauCeti

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] [IsEICategory Γ]

/-- The additive isomorphism `φ` identifies the value `P(x)` with the right module `N` over the
group ring `R[Aut x]`: the element `r g` acts on `P(x)` by `m ↦ r P(g)(m)`. -/
def IsGroupRingModule {x : Γ} (P : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R)
    (N : FiniteProjectiveRight (MonoidAlgebra R (Aut x)))
    (φ : P.obj (.op (pointObj x)) ≃+ N.obj) : Prop :=
  ∀ (g : Aut x) (r : R) (m : P.obj (.op (pointObj x))),
    φ (r • P.map (InducedCategory.homMk g.asIso.hom : pointObj x ⟶ pointObj x).op m) =
      op (MonoidAlgebra.single g r) • φ m

/-- The right module over the group ring of a finitely generated projective module over the
category of a point. -/
def pointModule {x : Γ} (A : EIKGenerator .projective R (PointCat x)) :
    FiniteProjectiveRight (MonoidAlgebra R (Aut x)) :=
  (finiteProjectiveRightCongr (groupAlgebraEndEquiv R x)).functor.obj
    ((oneObjectModules (x := pointObj x) fun _ => ⟨Iso.refl _⟩).obj A.forget)

theorem pointKZeroEquiv_cls_pointModule {x : Γ} (A : EIKGenerator .projective R (PointCat x)) :
    pointKZeroEquiv R x (EIKGroup.cls A) = SplitK0.of.{u} (pointModule A) := by
  refine (congrArg (ringKZeroCongr (groupAlgebraEndEquiv R x)).symm
    (oneObjectKZeroEquiv_cls (x := pointObj x) (fun _ => ⟨Iso.refl _⟩) A)).trans ?_
  refine (AddEquiv.symm_apply_eq _).2 ?_
  rw [ringKZeroCongr]
  exact (AddEquiv.symm_apply_eq _).1 (SplitK0.mapEquiv_symm_of _ _)

/-- The identification of `P(x)` with the right module of `P`. -/
theorem exists_isGroupRingModule {x : Γ} (A : EIKGenerator .projective R (PointCat x)) :
    ∃ φ : A.obj.obj (.op (pointObj x)) ≃+ (pointModule A).obj,
      IsGroupRingModule A.obj (pointModule A) φ := by
  refine ⟨(freeYonedaHomEquiv A.obj (pointObj x)).symm.toAddEquiv, fun g r m => ?_⟩
  apply (freeYonedaHomEquiv A.obj (pointObj x)).injective
  refine Eq.trans (LinearEquiv.apply_symm_apply _ _) ?_
  refine Eq.trans ?_ (freeYonedaHomEquiv_groupAlgebra_smul x A.obj
    ((freeYonedaHomEquiv A.obj (pointObj x)).symm m) g r).symm
  rw [LinearEquiv.apply_symm_apply]

omit [IsEICategory Γ] in
/-- The right module over the group ring is determined by `P` up to isomorphism. -/
theorem IsGroupRingModule.nonempty_iso {x : Γ} {P : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R}
    {N N' : FiniteProjectiveRight (MonoidAlgebra R (Aut x))}
    {φ : P.obj (.op (pointObj x)) ≃+ N.obj} {φ' : P.obj (.op (pointObj x)) ≃+ N'.obj}
    (h : IsGroupRingModule P N φ) (h' : IsGroupRingModule P N' φ') : Nonempty (N ≅ N') := by
  let e : N.obj ≃+ N'.obj := φ.symm.trans φ'
  have he (a : MonoidAlgebra R (Aut x)) (n : N.obj) : e (op a • n) = op a • e n := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero]
    | add a b ha hb => rw [MulOpposite.op_add, add_smul, add_smul, map_add, ha, hb]
    | single g r =>
      obtain ⟨m, rfl⟩ := φ.surjective n
      change φ' (φ.symm _) = _ • φ' (φ.symm (φ m))
      rw [← h, φ.symm_apply_apply, φ.symm_apply_apply, h']
  exact ⟨ObjectProperty.isoMk _ (LinearEquiv.toModuleIso
    { e with map_smul' := fun a n => he a.unop n })⟩

/-- **The isomorphism of `K₀(R[x])` with `K₀` of the group ring on generators** (tom Dieck,
*Transformation Groups*, (11.44), Exercise 10): the class of `P` is mapped to the class of the right
module `P(x)` over `R[Aut x]`. -/
theorem pointKZeroEquiv_cls {x : Γ} (A : EIKGenerator .projective R (PointCat x))
    {N : FiniteProjectiveRight (MonoidAlgebra R (Aut x))}
    {φ : A.obj.obj (.op (pointObj x)) ≃+ N.obj} (h : IsGroupRingModule A.obj N φ) :
    pointKZeroEquiv R x (EIKGroup.cls A) = SplitK0.of.{u} N := by
  obtain ⟨φ', h'⟩ := exists_isGroupRingModule A
  obtain ⟨e⟩ := h'.nonempty_iso h
  exact (pointKZeroEquiv_cls_pointModule A).trans (SplitK0.of_congr e)

end TopComb

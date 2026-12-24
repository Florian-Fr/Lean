module

public import TopComb.Algebra.CategoryModuleK.FrameMatrix
public import TopComb.Algebra.CategoryModuleK.UnreducedFunctor
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# `K₁` of a category with one object

Let `Γ` be a small category in which all objects are isomorphic to `x`. A finitely generated free
`RΓ`-module is a finite sum of copies of `R Hom(?, x)`, and the ring `End (R Hom(?, x))` is the
monoid ring `R[End x]`. The matrix of an automorphism with respect to a basis defines an isomorphism
`K̃₁(RΓ) ≅ K₁(R[End x])`, where `K₁(S) = GL(S)/[GL(S), GL(S)]` is the usual group `K₁` of a ring.
For the category `Γ_x` of an object `x` of an EI-category this is the group `K₁` of the group ring
`R[Aut x]`; see (11.44), Exercise 10, of Chapter I of T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987).

* `ObjectFrame.exists_of_free`: finitely generated free modules have a frame;
* `oneObjectKOneEquiv`: the isomorphism `K̃₁(RΓ) ≅ K₁(End (R Hom(?, x)))`;
* `monoidAlgebraEndEquiv`: the isomorphism of rings `R[End x] ≅ End (R Hom(?, x))`;
* `pointKOneEquiv`: the isomorphism `K̃₁(R[x]) ≅ K₁(R[Aut x])`;
* `pointUnreducedKOneEquiv`: the isomorphism `K₁(R[x]) ≅ K₁(R[Aut x]) ⊕ K₀(R[x], free)` for the
  group `K₁(R[x])` of (11.26).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe v u

namespace TopComb

/-! ### Frames of coproducts -/

namespace ObjectFrame

variable {C : Type u} [Category.{v} C] [Preadditive C] {X F G : C} {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coproduct of copies of `X` has a frame. -/
def ofCoproduct (X : C) (ι : Type*) [Fintype ι] [DecidableEq ι] [HasCoproduct fun _ : ι => X] :
    ObjectFrame X (∐ fun _ : ι => X) ι where
  incl a := Sigma.ι (fun _ : ι => X) a
  proj a := Sigma.desc fun b => if b = a then 𝟙 X else 0
  incl_proj a b := Sigma.ι_comp_desc _ _
  sum_proj_incl := Sigma.hom_ext _ _ fun a => by
    rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single a]
    · rw [Sigma.ι_comp_desc_assoc, ite_eq_left rfl, Category.id_comp]
    · intro b _ hb
      rw [Sigma.ι_comp_desc_assoc, ite_eq_right (Ne.symm hb), zero_comp]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- Transport of a frame along an isomorphism. -/
def ofIso (φ : ObjectFrame X F ι) (e : F ≅ G) : ObjectFrame X G ι where
  incl a := φ.incl a ≫ e.hom
  proj a := e.inv ≫ φ.proj a
  incl_proj a b := by rw [Category.assoc, e.hom_inv_id_assoc, φ.incl_proj]
  sum_proj_incl := by
    calc _ = e.inv ≫ (∑ a, φ.proj a ≫ φ.incl a) ≫ e.hom := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = _ := by rw [φ.sum_proj_incl, Category.id_comp, e.inv_hom_id]

/-- Change of the index set of a frame. -/
def reindex (φ : ObjectFrame X F ι) (e : κ ≃ ι) : ObjectFrame X F κ where
  incl a := φ.incl (e a)
  proj a := φ.proj (e a)
  incl_proj a b := by
    rw [φ.incl_proj]
    simp only [e.apply_eq_iff_eq]
  sum_proj_incl := (e.sum_comp fun a => φ.proj a ≫ φ.incl a).trans φ.sum_proj_incl

/-- A zero object has a frame with empty index set. -/
def ofIsZero (h : IsZero F) (X : C) : ObjectFrame X F (Fin 0) where
  incl a := a.elim0
  proj a := a.elim0
  incl_proj a := a.elim0
  sum_proj_incl := h.eq_of_src _ _

end ObjectFrame

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

-- Only the ring structure of `End X` is used, so that all matrix groups have the same type.
attribute [-instance] Preadditive.instSemiringEnd

/-- If all objects of `Γ` are isomorphic to `x`, then every finitely generated free module is a
finite sum of copies of `R Hom(?, x)`. -/
theorem ObjectFrame.exists_of_free {x : Γ} (hx : ∀ y : Γ, Nonempty (y ≅ x))
    {M : Γᵒᵖ ⥤ ModuleCat.{u} R} (hM : IsFreeCategoryModule M)
    (hf : IsFinitelyGeneratedCategoryModule M) :
    ∃ n : ℕ, Nonempty (ObjectFrame (freeYoneda R x) M (Fin n)) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, ⟨ofIsZero ((Functor.isZero_iff _).2 fun y => ModuleCat.isZero_iff_subsingleton.2
      (Module.subsingleton R _)) _⟩⟩
  · obtain ⟨ι, v, ⟨e⟩⟩ := hM.exists_family
    have h1 : Module.Finite R (colim.obj M : ModuleCat.{u} R) := hf.finite_colim
    have h2 : Module.Finite R (ι →₀ R) :=
      Module.Finite.equiv ((colim.mapIso e).toLinearEquiv.trans (colimFamilyEquiv R v))
    have h3 : Finite ι := Module.finite_finsupp_self_iff.1 h2 |>.resolve_left
      (not_subsingleton R)
    have := Fintype.ofFinite ι
    refine ⟨Fintype.card ι, ⟨((ofCoproduct (freeYoneda R x) ι).ofIso ?_).reindex
      (Fintype.equivFin ι).symm⟩⟩
    exact Sigma.mapIso (fun i => (freeYonedaFunctor R Γ).mapIso (hx (v i)).some.symm) ≪≫
      (familySumIso R v).symm ≪≫ e.symm

/-! ### The isomorphism -/

section KOne

variable (R) in
/-- The free module of rank `n`, given by a coproduct of copies of `R Hom(?, x)`. -/
abbrev standardFree (x : Γ) (ι : Type) : Γᵒᵖ ⥤ ModuleCat.{u} R :=
  ∐ fun _ : ULift.{u} ι => freeYoneda R x

variable (R) in
/-- The standard frame of the free module of rank `n`. -/
def standardFrame (x : Γ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ObjectFrame (freeYoneda R x) (standardFree R x ι) ι :=
  (ObjectFrame.ofCoproduct (freeYoneda R x) (ULift.{u} ι)).reindex Equiv.ulift.symm

/-- An automorphism of a standard free module as a generator of `K̃₁`. -/
def standardGen (x : Γ) (ι : Type) [Finite ι] (a : standardFree R x ι ≅ standardFree R x ι) :
    EIKGenerator .one R Γ :=
  EIKGroup.copiesGen x .one trivial a

/-- The homomorphism `GL(n, End (R Hom(?, x))) → K̃₁(RΓ)`. -/
def matrixClass (x : Γ) (n : ℕ) :
    GL (Fin n) (End (freeYoneda R x)) →* Multiplicative (categoryKOne R Γ) where
  toFun A := Multiplicative.ofAdd
    (EIKGroup.cls (standardGen x (Fin n) ((standardFrame R x (Fin n)).isoOf A)))
  map_one' := by
    refine congrArg Multiplicative.ofAdd (EIKGroup.cls_identity _ trivial ?_)
    exact ObjectFrame.homOf_one (standardFrame R x (Fin n))
  map_mul' A B := by
    refine congrArg Multiplicative.ofAdd (Eq.trans ?_ ((EIKGroup.cls_compose
      (standardGen x (Fin n) ((standardFrame R x (Fin n)).isoOf B)) trivial
        ((standardFrame R x (Fin n)).isoOf A)).trans (add_comm _ _)))
    refine congrArg (fun a => EIKGroup.cls (standardGen x (Fin n) a)) (Iso.ext ?_)
    exact ObjectFrame.homOf_mul (standardFrame R x (Fin n)) (standardFrame R x (Fin n))
      (standardFrame R x (Fin n)) A.val B.val

theorem matrixClass_stabilization (x : Γ) (m n : ℕ) (h : m ≤ n)
    (A : GL (Fin m) (End (freeYoneda R x))) :
    matrixClass (R := R) x n (stabilization _ m n h A) = matrixClass x m A := by
  classical
  let e : Fin m → Fin n := Fin.castLE h
  have he : Function.Injective e := Fin.castLE_injective h
  let φ := standardFrame R x (Fin m)
  let ψ := standardFrame R x (Fin n)
  let χ := standardFrame R x {b // b ∉ Set.range e}
  have key := EIKGroup.cls_split (A := standardGen x (Fin m) (φ.isoOf A))
    (B := standardGen x (Fin n) (ψ.isoOf (stabilization _ m n h A)))
    (C := standardGen x {b // b ∉ Set.range e} (Iso.refl _))
    (hip := (ObjectFrame.inclusionSequence e φ ψ χ).zero)
    (ObjectFrame.inclusionSplitting e he φ ψ χ) ?_ ?_
  · refine congrArg Multiplicative.ofAdd (key.trans ?_)
    rw [EIKGroup.cls_identity (standardGen x {b // b ∉ Set.range e} (Iso.refl _)) trivial rfl,
      add_zero]
  · change φ.homOf φ A.val ≫ φ.homOf ψ (inclusionMatrix e) = φ.homOf ψ (inclusionMatrix e) ≫
      ψ.homOf ψ (stabilization _ m n h A).val
    rw [← ObjectFrame.homOf_mul φ φ ψ, ← ObjectFrame.homOf_mul φ ψ ψ]
    exact congrArg _ (extendGL_mul_inclusionMatrix he A).symm
  · change ψ.homOf ψ (stabilization _ m n h A).val ≫ ψ.homOf χ (projectionMatrix Subtype.val) =
      ψ.homOf χ (projectionMatrix Subtype.val) ≫ 𝟙 _
    rw [← ObjectFrame.homOf_mul ψ ψ χ, Category.comp_id]
    exact congrArg _ (projectionMatrix_mul_extendGL he _ (fun i j h => i.2 ⟨j, h.symm⟩) A)

variable {x : Γ} (hx : ∀ y : Γ, Nonempty (y ≅ x))

/-- A frame of the module of a generator. -/
def EIKGenerator.frame (hx : ∀ y : Γ, Nonempty (y ≅ x)) (A : EIKGenerator .one R Γ) :
    Σ n : ℕ, ObjectFrame (freeYoneda R x) A.obj (Fin n) :=
  let h := ObjectFrame.exists_of_free hx (A.free UnreducedKind.one.requiresFree_toKind) A.finite
  ⟨h.choose, h.choose_spec.some⟩

/-- The class of the matrix of an automorphism. -/
def matrixKOne : categoryKOne R Γ →+ KOneOfRing (End (freeYoneda R x)) :=
  EIKGroup.lift (fun A => KOneOfRing.cls ((A.frame hx).2.matrixUnit A.aut)) fun r hr => by
    cases hr with
    | iso A B e he =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact ObjectFrame.cls_matrixUnit_eq _ _ e _ _ he
    | zero A h =>
      rw [FreeAbelianGroup.lift_apply_of]
      refine (ObjectFrame.cls_matrixUnit_eq _ (ObjectFrame.ofIsZero h _) (Iso.refl _) _ A.aut
        (h.eq_of_src _ _)).trans ?_
      exact (congrArg KOneOfRing.cls (Subsingleton.elim _ 1)).trans KOneOfRing.cls_one
    | split A B C i p hip s hi hp =>
      rw [map_sub, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact ObjectFrame.cls_matrixUnit_splitting s _ _ _ _ _ _ hi hp
    | reduced A hk h => exact absurd hk (by decide)
    | compose A hk a =>
      rw [map_sub, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      refine (congrArg KOneOfRing.cls (ObjectFrame.matrixUnit_trans _ A.aut a)).trans ?_
      exact (KOneOfRing.cls_mul _ _).trans (add_comm _ _)
    | signed A hk h => exact absurd hk (by rintro (h | h) <;> cases h)
    | identity A hk h => exact absurd hk (by rintro (h | h) <;> cases h)

/-- The value of `matrixKOne` can be computed with any frame. -/
theorem matrixKOne_cls (A : EIKGenerator .one R Γ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ObjectFrame (freeYoneda R x) A.obj ι) :
    matrixKOne hx (EIKGroup.cls A) = KOneOfRing.cls (φ.matrixUnit A.aut) :=
  (EIKGroup.lift_cls _ _ A).trans (ObjectFrame.cls_matrixUnit_eq _ _ (Iso.refl _) _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **`K̃₁` of a category with one isomorphism class of objects**: the class of an automorphism of a
finitely generated free module corresponds to the class of its matrix. -/
def oneObjectKOneEquiv : categoryKOne R Γ ≃+ KOneOfRing (End (freeYoneda R x)) :=
  AddMonoidHom.toAddEquiv (matrixKOne hx)
    (KOneOfRing.lift (matrixClass x) (matrixClass_stabilization x))
    (EIKGroup.hom_ext fun A => by
      let φ := A.frame hx
      change KOneOfRing.lift (matrixClass x) (matrixClass_stabilization x)
        (matrixKOne hx (EIKGroup.cls A)) = EIKGroup.cls A
      rw [matrixKOne_cls hx A φ.2, KOneOfRing.lift_cls]
      let ψ := standardFrame R x (Fin φ.1)
      exact (EIKGroup.cls_iso (A := A)
        (B := standardGen x (Fin φ.1) (ψ.isoOf (φ.2.matrixUnit A.aut)))
        (φ.2.frameIso ψ) (φ.2.frameIso_comm ψ A.aut)).symm)
    (KOneOfRing.hom_ext fun n A => by
      change matrixKOne hx (KOneOfRing.lift (matrixClass x) (matrixClass_stabilization x)
        (KOneOfRing.cls A)) = KOneOfRing.cls A
      rw [KOneOfRing.lift_cls]
      exact (matrixKOne_cls hx (standardGen x (Fin n) _) (standardFrame R x (Fin n))).trans
        (congrArg KOneOfRing.cls (ObjectFrame.matrixUnit_isoOf _ A)))

/-- The isomorphism `oneObjectKOneEquiv` maps `[f]` to the class of the matrix of `f`. -/
theorem oneObjectKOneEquiv_cls (A : EIKGenerator .one R Γ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ObjectFrame (freeYoneda R x) A.obj ι) :
    oneObjectKOneEquiv hx (EIKGroup.cls A) = KOneOfRing.cls (φ.matrixUnit A.aut) :=
  matrixKOne_cls hx A φ

/-! ### The endomorphism ring of `R Hom(?, x)` -/

variable (R) in
/-- The homomorphism of rings `R[End x] → End (R Hom(?, x))` which is given by the functor
`R Hom(?, -)`. -/
def monoidAlgebraEnd (x : Γ) : MonoidAlgebra R (End x) →+* End (freeYoneda R x) :=
  MonoidAlgebra.liftNCRingHom (R := End (freeYoneda R x))
    { toFun := fun r => .of (r • 𝟙 _)
      map_one' := End.ext (one_smul R _)
      map_mul' := fun r s => End.ext (by
        change (r * s) • 𝟙 (freeYoneda R x) = (s • 𝟙 _) ≫ (r • 𝟙 _)
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul])
      map_zero' := End.ext (zero_smul R _)
      map_add' := fun r s => End.ext (add_smul r s _) }
    { toFun := fun a => .of ((freeYonedaFunctor R Γ).map a.asHom)
      map_one' := End.ext ((freeYonedaFunctor R Γ).map_id x)
      map_mul' := fun a b => End.ext ((freeYonedaFunctor R Γ).map_comp b.asHom a.asHom) }
    fun r a => End.ext (by
      change (freeYonedaFunctor R Γ).map a.asHom ≫ (r • 𝟙 _) =
        (r • 𝟙 _) ≫ (freeYonedaFunctor R Γ).map a.asHom
      rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

theorem monoidAlgebraEnd_single (x : Γ) (a : End x) (r : R) :
    (monoidAlgebraEnd R x (MonoidAlgebra.single a r)).asHom =
      r • (freeYonedaFunctor R Γ).map a.asHom := by
  refine (congrArg End.asHom (MonoidAlgebra.liftNC_single _ _ a r)).trans ?_
  change (freeYonedaFunctor R Γ).map a.asHom ≫ (r • 𝟙 _) = _
  rw [Linear.comp_smul, Category.comp_id]

/-- The value of an endomorphism of `R Hom(?, x)` at `id_x` is the corresponding element of
`R[End x]`. -/
theorem freeYonedaHomEquiv_monoidAlgebraEnd (x : Γ) (a : MonoidAlgebra R (End x)) :
    freeYonedaHomEquiv (freeYoneda R x) x (monoidAlgebraEnd R x a).asHom =
      a.coeff.equivMapDomain (End.homEquiv (X := x)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero]
    exact (map_zero (freeYonedaHomEquiv (freeYoneda R x) x)).trans
      (Finsupp.equivMapDomain_zero).symm
  | add a b ha hb =>
    rw [map_add]
    refine (map_add (freeYonedaHomEquiv (freeYoneda R x) x) _ _).trans
      ((congrArg₂ (· + ·) ha hb).trans ?_)
    rw [MonoidAlgebra.coeff_add, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.mapDomain_add]
  | single a r =>
    rw [monoidAlgebraEnd_single, map_smul, MonoidAlgebra.coeff_single,
      Finsupp.equivMapDomain_single]
    change r • Finsupp.mapDomain (fun f => f ≫ a.asHom) (Finsupp.single (𝟙 x) (1 : R)) = _
    rw [Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one, Category.id_comp]
    rfl

theorem monoidAlgebraEnd_bijective (x : Γ) : Function.Bijective (monoidAlgebraEnd R x) := by
  let e : MonoidAlgebra R (End x) ≃ End (freeYoneda R x) :=
    { toFun := MonoidAlgebra.coeff
      invFun := MonoidAlgebra.ofCoeff
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl : MonoidAlgebra R (End x) ≃ (End x →₀ R) }.trans
    ((Finsupp.equivCongrLeft (End.homEquiv (X := x))).trans
      ((freeYonedaHomEquiv (freeYoneda R x) x).toEquiv.symm.trans End.homEquiv.symm))
  have h : ⇑(monoidAlgebraEnd R x) = e := funext fun a => End.ext
    ((LinearEquiv.eq_symm_apply _).2 (freeYonedaHomEquiv_monoidAlgebraEnd x a))
  rw [h]
  exact e.bijective

variable (R) in
/-- **The endomorphism ring of `R Hom(?, x)` is the monoid ring `R[End x]`.** -/
def monoidAlgebraEndEquiv (x : Γ) : MonoidAlgebra R (End x) ≃+* End (freeYoneda R x) :=
  RingEquiv.ofBijective (monoidAlgebraEnd R x) (monoidAlgebraEnd_bijective x)

/-- `K̃₁(RΓ)` is the group `K₁` of the monoid ring `R[End x]`, if all objects of `Γ` are isomorphic
to `x`. -/
def oneObjectMonoidKOneEquiv {x : Γ} (hx : ∀ y : Γ, Nonempty (y ≅ x)) :
    categoryKOne R Γ ≃+ KOneOfRing (MonoidAlgebra R (End x)) :=
  (oneObjectKOneEquiv hx).trans (KOneOfRing.mapEquiv (monoidAlgebraEndEquiv R x).symm)

/-! ### The point of an EI-category -/

/-- The endomorphisms of the object of `Γ_x` are the automorphisms of `x`, if `Γ` is an
EI-category. -/
def pointEndEquiv [IsEICategory Γ] (x : Γ) : Aut x ≃* End (pointObj x) where
  toFun a := .of (InducedCategory.homMk a.asIso.hom)
  invFun a :=
    have := IsEICategory.isIso_of_endo a.asHom.hom
    .of (asIso a.asHom.hom)
  left_inv _ := Aut.ext (Iso.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (R) in
/-- The group ring `R[Aut x]` is the endomorphism ring of the free `R[x]`-module of rank one. -/
def groupAlgebraEndEquiv [IsEICategory Γ] (x : Γ) :
    MonoidAlgebra R (Aut x) ≃+* End (freeYoneda R (pointObj x)) :=
  (MonoidAlgebra.domCongr R R (pointEndEquiv x)).toRingEquiv.trans
    (monoidAlgebraEndEquiv R (pointObj x))

variable (R) in
/-- **`K̃₁(R[x])` is the group `K₁` of the group ring `R[Aut x]`** (tom Dieck, *Transformation
Groups*, (11.44), Exercise 10). -/
def pointKOneEquiv [IsEICategory Γ] (x : Γ) :
    categoryKOne R (PointCat x) ≃+ KOneOfRing (MonoidAlgebra R (Aut x)) :=
  (oneObjectKOneEquiv (x := pointObj x) fun _ => ⟨Iso.refl _⟩).trans
    (KOneOfRing.mapEquiv (groupAlgebraEndEquiv R x).symm)

/-- The class of an automorphism corresponds to the class of its matrix over `R[Aut x]`. -/
theorem pointKOneEquiv_cls [IsEICategory Γ] (x : Γ) (A : EIKGenerator .one R (PointCat x))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ObjectFrame (freeYoneda R (pointObj x)) A.obj ι) :
    pointKOneEquiv R x (EIKGroup.cls A) = KOneOfRing.cls
      (Units.map (groupAlgebraEndEquiv R x).symm.toRingHom.mapMatrix.toMonoidHom
        (φ.matrixUnit A.aut)) := by
  refine (congrArg (KOneOfRing.mapEquiv _) (oneObjectKOneEquiv_cls _ A φ)).trans ?_
  exact KOneOfRing.mapEquiv_cls _ _

variable (R) in
/-- The group `K₁(R[x])` with the relations of (11.26) is the direct sum of the group `K₁` of the
group ring and of `K₀(R[x], free)`. -/
def pointUnreducedKOneEquiv [IsEICategory Γ] (x : Γ) :
    categoryUnreducedKOne R (PointCat x) ≃+
      KOneOfRing (MonoidAlgebra R (Aut x)) × categoryFreeKZero R (PointCat x) :=
  (UnreducedKGroup.prodReduced .one R (PointCat x)).trans
    ((pointKOneEquiv R x).prodCongr (AddEquiv.refl _))

end KOne

end TopComb

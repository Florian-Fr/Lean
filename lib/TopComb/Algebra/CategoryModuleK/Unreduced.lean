module

public import TopComb.Algebra.CategoryModuleProducts.FreeRank
public import TopComb.Algebra.CategoryModules.EIRestrictionWhitehead

/-!
# The unreduced groups `K₁` and `Wh` of modules over a category

Let `R` be a commutative ring and let `Γ` be a small category. In (11.26) and (11.27) of Chapter I
of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), `K₁(RΓ)` is the free abelian group on
the automorphisms `f : F → F` of finitely generated free `RΓ`-modules modulo the elements

* `[g f] - [f] - [g] + [id F]` for automorphisms `f`, `g` of `F`;
* `[f₁] - [f] + [f₂]` for automorphisms `f₁`, `f`, `f₂` of the terms of an exact sequence;

and `Wh(RΓ)` is the quotient by the elements `[± R Hom(?, a)] - [id]` for automorphisms `a` of
objects. In these groups `[id F]` need not vanish. The groups `EIKGroup .one R Γ` and
`EIKGroup .whitehead R Γ` are the reduced groups `K̃₁` and `W̃h` of (11.28), the quotients by the
elements `[id F]`. We show that `[f] ↦ ([f], [F])` is an isomorphism

`K₁(RΓ) ≅ K̃₁(RΓ) ⊕ K₀(RΓ, free)`, and similarly for `Wh`.

* `UnreducedKGroup w R Γ`: the group `K₁(RΓ)` or `Wh(RΓ)`, according to `w : UnreducedKind`;
* `UnreducedKGroup.existsUnique_hom`: the universal property;
* `UnreducedKGroup.prodReduced`: the splitting;
* `UnreducedKGroup.reducedQuotientEquiv`: the quotient by the classes `[id F]`;
* `UnreducedKGroup.signedQuotientEquiv`: `Wh` as a quotient of `K₁`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits
open scoped ZeroObject
open FreeAbelianGroup (of)

universe u

namespace TopComb

/-- The two groups of (11.26) and (11.27). -/
inductive UnreducedKind
  | one
  | whitehead
  deriving DecidableEq

namespace UnreducedKind

/-- The corresponding reduced group, `K̃₁` or `W̃h`. -/
def toKind : UnreducedKind → EIKKind
  | .one => .one
  | .whitehead => .whitehead

theorem degreeOne_toKind (w : UnreducedKind) : w.toKind.degreeOne := by cases w <;> trivial

theorem requiresFree_toKind (w : UnreducedKind) : w.toKind.requiresFree :=
  Or.inr w.degreeOne_toKind

end UnreducedKind

variable {w : UnreducedKind} {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

variable (R) in
/-- The automorphism `± R Hom(?, a)` of `R Hom(?, x)` for an automorphism `a` of `x`. -/
def signedYonedaAuto (ε : ℤˣ) {x : Γ} (a : x ≅ x) : freeYoneda R x ≅ freeYoneda R x where
  hom := (ε : ℤ) • (freeYonedaFunctor R Γ).map a.hom
  inv := (ε : ℤ) • (freeYonedaFunctor R Γ).map a.inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Functor.map_comp, a.hom_inv_id,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact (freeYonedaFunctor R Γ).map_id x
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Functor.map_comp, a.inv_hom_id,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact (freeYonedaFunctor R Γ).map_id x

namespace EIKGenerator

/-- The class of the underlying module: the module of `A` with the identity automorphism, as a
generator of `K₀(RΓ, free)`. -/
def baseGen (A : EIKGenerator k R Γ) (h : k.requiresFree) : EIKGenerator .free R Γ :=
  ⟨A.obj, A.finite, A.projective, fun _ => A.free h, Iso.refl _, fun _ => rfl⟩

/-- The identity automorphism of a finitely generated free module. -/
def identityGen (k : EIKKind) (A : EIKGenerator .free R Γ) : EIKGenerator k R Γ :=
  ⟨A.obj, A.finite, A.projective, fun _ => A.free (Or.inl rfl), Iso.refl _, fun _ => rfl⟩

end EIKGenerator

open EIKGenerator EIKGroup

/-- The relations of (11.26) and (11.27), as printed. The two terms of `compose` on the right are
the classes of `g` and of the identity of the module of `A`. -/
inductive UnreducedRelation : FreeAbelianGroup (EIKGenerator w.toKind R Γ) → Prop
  | compose (A : EIKGenerator w.toKind R Γ) (g : A.obj ≅ A.obj) :
      UnreducedRelation (of (A.withAut w.degreeOne_toKind (A.aut ≪≫ g)) - of A -
        of (A.withAut w.degreeOne_toKind g) + of (A.withAut w.degreeOne_toKind (Iso.refl _)))
  | exact (A B C : EIKGenerator w.toKind R Γ) (i : A.obj ⟶ B.obj) (p : B.obj ⟶ C.obj)
      (hip : i ≫ p = 0) (h : (ShortComplex.mk i p hip).ShortExact)
      (hi : A.aut.hom ≫ i = i ≫ B.aut.hom) (hp : B.aut.hom ≫ p = p ≫ C.aut.hom) :
      UnreducedRelation (of A - of B + of C)
  | signed (hw : w = .whitehead) (x : Γ) (ε : ℤˣ) (a : x ≅ x) :
      UnreducedRelation (of (singleGen x w.toKind w.degreeOne_toKind (signedYonedaAuto R ε a)) -
        of (singleGen x w.toKind w.degreeOne_toKind (Iso.refl _)))

variable (w R Γ) in
/-- **(11.26), (11.27)** The groups `K₁(RΓ)` (for `w = .one`) and `Wh(RΓ)` (for `w = .whitehead`),
with the relations printed in the book. -/
def UnreducedKGroup : Type (u + 1) :=
  FreeAbelianGroup (EIKGenerator w.toKind R Γ) ⧸
    AddSubgroup.closure {r | UnreducedRelation (w := w) r}

instance : AddCommGroup (UnreducedKGroup w R Γ) := by unfold UnreducedKGroup; infer_instance

variable (R Γ) in
/-- **(11.26)** The group `K₁(RΓ)` with the relation `[g f] = [f] + [g] - [id F]`. -/
abbrev categoryUnreducedKOne := UnreducedKGroup .one R Γ

variable (R Γ) in
/-- **(11.27)** The group `Wh(RΓ)`, the quotient of `K₁(RΓ)` by `[± R Hom(?, a)] - [id]`. -/
abbrev categoryUnreducedWhitehead := UnreducedKGroup .whitehead R Γ

namespace UnreducedKGroup

/-- The quotient projection. -/
def projection : FreeAbelianGroup (EIKGenerator w.toKind R Γ) →+ UnreducedKGroup w R Γ :=
  QuotientAddGroup.mk' _

/-- The class `[f]` of an automorphism `f` of a finitely generated free module. -/
def cls (A : EIKGenerator w.toKind R Γ) : UnreducedKGroup w R Γ := projection (of A)

theorem relation {r : FreeAbelianGroup (EIKGenerator w.toKind R Γ)}
    (hr : UnreducedRelation (w := w) r) : projection (w := w) r = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure hr)

/-- The class of the identity of the module of `A`. -/
abbrev idCls (A : EIKGenerator w.toKind R Γ) : UnreducedKGroup w R Γ :=
  cls (A.withAut w.degreeOne_toKind (Iso.refl _))

/-- The first relation: `[g f] = [f] + [g] - [id F]`. -/
theorem cls_compose (A : EIKGenerator w.toKind R Γ) (g : A.obj ≅ A.obj) :
    cls (A.withAut w.degreeOne_toKind (A.aut ≪≫ g)) =
      cls A + cls (A.withAut w.degreeOne_toKind g) - idCls A := by
  have h : cls (A.withAut w.degreeOne_toKind (A.aut ≪≫ g)) - cls A -
      cls (A.withAut w.degreeOne_toKind g) + idCls A = 0 := by
    have h := relation (.compose A g)
    rw [map_add, map_sub, map_sub] at h
    exact h
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  abel

/-- The second relation, for exact sequences. -/
theorem cls_exact {A B C : EIKGenerator w.toKind R Γ} {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}
    {hip : i ≫ p = 0} (h : (ShortComplex.mk i p hip).ShortExact)
    (hi : A.aut.hom ≫ i = i ≫ B.aut.hom) (hp : B.aut.hom ≫ p = p ≫ C.aut.hom) :
    cls B = cls A + cls C := by
  have h := relation (.exact A B C i p hip h hi hp)
  rw [map_add, map_sub, sub_add_eq_add_sub, sub_eq_zero] at h
  exact h.symm

/-- Automorphisms of zero modules have the class zero. -/
theorem cls_zero {A : EIKGenerator w.toKind R Γ} (h : IsZero A.obj) : cls A = 0 := by
  have hs : (ShortComplex.mk (0 : A.obj ⟶ A.obj) (0 : A.obj ⟶ A.obj) comp_zero).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ h
      mono_f := ⟨fun _ _ _ => h.eq_of_tgt _ _⟩
      epi_g := ⟨fun _ _ _ => h.eq_of_src _ _⟩ }
  exact left_eq_add.1 (cls_exact (A := A) (B := A) (C := A) hs (h.eq_of_src _ _)
    (h.eq_of_src _ _))

/-- Conjugate automorphisms have the same class. This is a consequence of the relation for exact
sequences. -/
theorem cls_iso {A B : EIKGenerator w.toKind R Γ} (e : A.obj ≅ B.obj)
    (he : A.aut.hom ≫ e.hom = e.hom ≫ B.aut.hom) : cls A = cls B := by
  have hz : IsZero (0 : Γᵒᵖ ⥤ ModuleCat.{u} R) := isZero_zero _
  have hfree : IsFreeCategoryModule (0 : Γᵒᵖ ⥤ ModuleCat.{u} R) :=
    ⟨PUnit, fun _ => 0, fun _ => Or.inl hz, ⟨hz.iso ((IsZero.iff_id_eq_zero _).2
      (Limits.Sigma.hom_ext _ _ fun _ => hz.eq_of_src _ _))⟩⟩
  let C : EIKGenerator w.toKind R Γ := ⟨0, ⟨PUnit, fun _ => 0, inferInstance, fun _ => Or.inl hz, 0,
    ⟨fun _ _ _ => hz.eq_of_src _ _⟩⟩, hfree.projective, fun _ => hfree, Iso.refl _, fun _ => rfl⟩
  have hs : (ShortComplex.mk e.hom (0 : B.obj ⟶ C.obj) comp_zero).ShortExact :=
    { exact := (ShortComplex.exact_iff_epi _ rfl).2 inferInstance
      mono_f := inferInstance
      epi_g := ⟨fun _ _ _ => hz.eq_of_src _ _⟩ }
  have h := cls_exact (A := A) (B := B) (C := C) hs he (hz.eq_of_tgt _ _)
  rw [cls_zero (A := C) hz, add_zero] at h
  exact h.symm

/-- The classes of the modules `(F, f)` depend only on `F` and `f` up to isomorphism; this is the
form for the identities. -/
theorem idCls_iso {A B : EIKGenerator w.toKind R Γ} (e : A.obj ≅ B.obj) : idCls A = idCls B :=
  cls_iso (A := A.withAut _ (Iso.refl _)) (B := B.withAut _ (Iso.refl _)) e
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem idCls_exact {A B C : EIKGenerator w.toKind R Γ} {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}
    {hip : i ≫ p = 0} (h : (ShortComplex.mk i p hip).ShortExact) :
    idCls B = idCls A + idCls C :=
  cls_exact (A := A.withAut _ (Iso.refl _)) (B := B.withAut _ (Iso.refl _))
    (C := C.withAut _ (Iso.refl _)) h ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The relation of (11.27) in `Wh(RΓ)`. -/
theorem cls_signed (hw : w = .whitehead) {A : EIKGenerator w.toKind R Γ} (h : A.signed) :
    cls A = idCls A := by
  obtain ⟨x, a, e, he⟩ := h
  have key (ε : ℤˣ) (hε : A.aut.hom ≫ e.hom = e.hom ≫ (signedYonedaAuto R ε a).hom) :
      cls A = idCls A := by
    have h1 := relation (.signed (R := R) hw x ε a)
    rw [map_sub, sub_eq_zero] at h1
    refine (cls_iso (A := A) (B := singleGen x _ w.degreeOne_toKind (signedYonedaAuto R ε a))
      e hε).trans (h1.trans ?_)
    exact (idCls_iso (A := A) (B := singleGen x _ w.degreeOne_toKind (Iso.refl _)) e).symm
  rcases he with he | he
  · refine key 1 (he.trans ?_)
    change _ = e.hom ≫ (((1 : ℤˣ) : ℤ) • (freeYonedaFunctor R Γ).map a.hom)
    rw [Units.val_one, one_smul]
  · refine key (-1) (he.trans ?_)
    change _ = e.hom ≫ (((-1 : ℤˣ) : ℤ) • (freeYonedaFunctor R Γ).map a.hom)
    rw [Units.val_neg, Units.val_one, neg_smul, one_smul, Preadditive.comp_neg]

section Lift

variable {G : Type*} [AddCommGroup G]

/-- Homomorphisms from `K₁(RΓ)` or `Wh(RΓ)`, given on classes. -/
def lift (f : EIKGenerator w.toKind R Γ → G)
    (hf : ∀ r, UnreducedRelation (w := w) r → FreeAbelianGroup.lift f r = 0) :
    UnreducedKGroup w R Γ →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f)
    ((AddSubgroup.closure_le _).2 fun r hr => AddMonoidHom.mem_ker.2 (hf r hr))

@[simp]
theorem lift_cls (f : EIKGenerator w.toKind R Γ → G) (hf) (A : EIKGenerator w.toKind R Γ) :
    lift f hf (cls A) = f A :=
  FreeAbelianGroup.lift_apply_of f A

@[elab_as_elim]
theorem induction {P : UnreducedKGroup w R Γ → Prop} (a : UnreducedKGroup w R Γ)
    (hz : P 0) (hg : ∀ A, P (cls A)) (hn : ∀ x, P x → P (-x))
    (ha : ∀ x y, P x → P y → P (x + y)) : P a := by
  refine QuotientAddGroup.induction_on a fun z => ?_
  change P (projection z)
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact hz
  | of x => exact hg x
  | neg x ih => rw [map_neg]; exact hn _ ih
  | add x y ix iy => rw [map_add]; exact ha _ _ ix iy

theorem hom_ext {f g : UnreducedKGroup w R Γ →+ G} (h : ∀ A, f (cls A) = g (cls A)) : f = g :=
  AddMonoidHom.ext fun a => induction a (by simp) h (fun _ hx => by rw [map_neg, map_neg, hx])
    (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])

/-- **The universal property of `K₁(RΓ)` and `Wh(RΓ)`**: a function on the automorphisms of finitely
generated free modules which satisfies the relations (i) and (ii) of (11.26), and for `Wh` also the
relation of (11.27), defines a unique homomorphism. -/
theorem existsUnique_hom (f : EIKGenerator w.toKind R Γ → G)
    (hc : ∀ (A : EIKGenerator w.toKind R Γ) (g : A.obj ≅ A.obj),
      f (A.withAut w.degreeOne_toKind (A.aut ≪≫ g)) - f A - f (A.withAut w.degreeOne_toKind g) +
        f (A.withAut w.degreeOne_toKind (Iso.refl _)) = 0)
    (he : ∀ (A B C : EIKGenerator w.toKind R Γ) (i : A.obj ⟶ B.obj) (p : B.obj ⟶ C.obj)
      (hip : i ≫ p = 0), (ShortComplex.mk i p hip).ShortExact →
      A.aut.hom ≫ i = i ≫ B.aut.hom → B.aut.hom ≫ p = p ≫ C.aut.hom → f A - f B + f C = 0)
    (hs : w = .whitehead → ∀ (x : Γ) (ε : ℤˣ) (a : x ≅ x),
      f (singleGen x w.toKind w.degreeOne_toKind (signedYonedaAuto R ε a)) =
        f (singleGen x w.toKind w.degreeOne_toKind (Iso.refl _))) :
    ∃! φ : UnreducedKGroup w R Γ →+ G, ∀ A, φ (cls A) = f A := by
  refine ⟨lift f fun r hr => ?_, lift_cls f _, fun ψ hψ => hom_ext fun A =>
    (hψ A).trans (lift_cls f _ A).symm⟩
  cases hr with
  | compose A g =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
    exact hc A g
  | exact A B C i p hip h hi hp =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
    exact he A B C i p hip h hi hp
  | signed hw x ε a =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact hs hw x ε a

end Lift

/-! ### The reduced groups and `K₀(RΓ, free)` -/

variable (w R Γ) in
/-- The projection `K₁(RΓ) → K̃₁(RΓ)` or `Wh(RΓ) → W̃h(RΓ)`, `[f] ↦ [f]`. -/
def toReduced : UnreducedKGroup w R Γ →+ EIKGroup w.toKind R Γ :=
  lift EIKGroup.cls (by
    intro r hr
    cases hr with
    | compose A g =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      rw [EIKGroup.cls_compose A w.degreeOne_toKind g,
        cls_identity (A.withAut w.degreeOne_toKind (Iso.refl _))
        w.degreeOne_toKind rfl]
      abel
    | exact A B C i p hip h hi hp =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      rw [cls_shortExact h hi hp]
      abel
    | signed hw x ε a =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      rw [cls_identity (singleGen x w.toKind w.degreeOne_toKind (Iso.refl _))
        w.degreeOne_toKind rfl]
      refine EIKGroup.relation (.signed _ (by subst hw; exact Or.inl rfl) ?_)
      refine ⟨x, a, Iso.refl _, ?_⟩
      change ((ε : ℤ) • (freeYonedaFunctor R Γ).map a.hom) ≫ 𝟙 _ = 𝟙 _ ≫ _ ∨
        ((ε : ℤ) • (freeYonedaFunctor R Γ).map a.hom) ≫ 𝟙 _ = -(𝟙 _ ≫ _)
      rw [Category.comp_id, Category.id_comp]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact Or.inl (one_smul _ _)
      · exact Or.inr (by rw [Units.val_neg, Units.val_one, neg_smul, one_smul]))

@[simp]
theorem toReduced_cls (A : EIKGenerator w.toKind R Γ) :
    toReduced w R Γ (cls A) = EIKGroup.cls A :=
  lift_cls _ _ _

variable (w R Γ) in
/-- The homomorphism `K₁(RΓ) → K₀(RΓ, free)`, `[f : F → F] ↦ [F]`, and similarly for `Wh(RΓ)`. -/
def toFree : UnreducedKGroup w R Γ →+ categoryFreeKZero R Γ :=
  lift (fun A => EIKGroup.cls (A.baseGen w.requiresFree_toKind)) (by
    intro r hr
    cases hr with
    | compose A g =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      exact (congrArg (· + _) (sub_sub_cancel_left _ _)).trans (neg_add_cancel _)
    | exact A B C i p hip h hi hp =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      rw [cls_shortExact (A := A.baseGen w.requiresFree_toKind)
        (B := B.baseGen w.requiresFree_toKind) (C := C.baseGen w.requiresFree_toKind) h
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)]
      abel
    | signed hw x ε a =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of]
      exact sub_self _)

@[simp]
theorem toFree_cls (A : EIKGenerator w.toKind R Γ) :
    toFree w R Γ (cls A) = EIKGroup.cls (A.baseGen w.requiresFree_toKind) :=
  lift_cls _ _ _

variable (w R Γ) in
/-- The homomorphism `K₀(RΓ, free) → K₁(RΓ)`, `[F] ↦ [id F]`, and similarly for `Wh(RΓ)`. -/
def ofFree : categoryFreeKZero R Γ →+ UnreducedKGroup w R Γ :=
  EIKGroup.lift (fun A => cls (A.identityGen w.toKind)) (by
    intro r hr
    cases hr with
    | iso A B e he =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso (A := A.identityGen w.toKind) (B := B.identityGen w.toKind) e
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    | zero A hz =>
      rw [FreeAbelianGroup.lift_apply_of]
      exact cls_zero (A := A.identityGen w.toKind) hz
    | split A B C i p hip h hi hp =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_exact (A := A.identityGen w.toKind) (B := B.identityGen w.toKind)
        (C := C.identityGen w.toKind) h.shortExact
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    | reduced A hk hf => exact absurd hk (by simp)
    | compose A hk a => exact hk.elim
    | signed A hk ha => exact absurd hk (by simp [EIKKind.isWhitehead])
    | identity A hk he => exact absurd hk (by simp [EIKKind.killsIdentity]))

@[simp]
theorem ofFree_cls (A : EIKGenerator .free R Γ) :
    ofFree w R Γ (EIKGroup.cls A) = cls (A.identityGen w.toKind) :=
  EIKGroup.lift_cls _ _ _

variable (w R Γ) in
/-- The section `K̃₁(RΓ) → K₁(RΓ)`, `[f] ↦ [f] - [id F]`, and similarly for `Wh(RΓ)`. -/
def ofReduced : EIKGroup w.toKind R Γ →+ UnreducedKGroup w R Γ :=
  EIKGroup.lift (fun A => cls A - idCls A) (by
    intro r hr
    cases hr with
    | iso A B e he =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      rw [cls_iso e he, idCls_iso e]
    | zero A hz =>
      rw [FreeAbelianGroup.lift_apply_of, cls_zero hz, idCls,
        cls_zero (A := A.withAut w.degreeOne_toKind (Iso.refl _)) hz, sub_zero]
    | split A B C i p hip h hi hp =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      rw [cls_exact h.shortExact hi hp, idCls_exact h.shortExact]
      abel
    | reduced A hk hf => cases w <;> simp [UnreducedKind.toKind] at hk
    | compose A hk a =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      rw [cls_compose A a]
      change _ - idCls A - idCls A = cls A - idCls A + (_ - idCls A)
      abel
    | signed A hk ha =>
      rw [FreeAbelianGroup.lift_apply_of, cls_signed _ ha, sub_self]
      cases w with
      | one => simp [UnreducedKind.toKind, EIKKind.isWhitehead] at hk
      | whitehead => rfl
    | identity A hk he =>
      cases w <;> simp [UnreducedKind.toKind, EIKKind.killsIdentity] at hk)

@[simp]
theorem ofReduced_cls (A : EIKGenerator w.toKind R Γ) :
    ofReduced w R Γ (EIKGroup.cls A) = cls A - idCls A :=
  EIKGroup.lift_cls _ _ _

theorem toReduced_ofReduced (a : EIKGroup w.toKind R Γ) :
    toReduced w R Γ (ofReduced w R Γ a) = a := by
  suffices (toReduced w R Γ).comp (ofReduced w R Γ) = AddMonoidHom.id _ from
    DFunLike.congr_fun this a
  refine EIKGroup.hom_ext fun A => ?_
  rw [AddMonoidHom.comp_apply, ofReduced_cls, map_sub, toReduced_cls, toReduced_cls,
    cls_identity (A.withAut w.degreeOne_toKind (Iso.refl _)) w.degreeOne_toKind rfl, sub_zero]
  rfl

theorem toFree_ofReduced (a : EIKGroup w.toKind R Γ) : toFree w R Γ (ofReduced w R Γ a) = 0 := by
  suffices (toFree w R Γ).comp (ofReduced w R Γ) = 0 from DFunLike.congr_fun this a
  refine EIKGroup.hom_ext fun A => ?_
  rw [AddMonoidHom.comp_apply, ofReduced_cls, map_sub, toFree_cls, toFree_cls]
  exact sub_self _

theorem toReduced_ofFree (a : categoryFreeKZero R Γ) : toReduced w R Γ (ofFree w R Γ a) = 0 := by
  suffices (toReduced w R Γ).comp (ofFree w R Γ) = 0 from DFunLike.congr_fun this a
  refine EIKGroup.hom_ext fun A => ?_
  rw [AddMonoidHom.comp_apply, ofFree_cls, toReduced_cls]
  exact cls_identity _ w.degreeOne_toKind rfl

theorem toFree_ofFree (a : categoryFreeKZero R Γ) : toFree w R Γ (ofFree w R Γ a) = a := by
  suffices (toFree w R Γ).comp (ofFree w R Γ) = AddMonoidHom.id _ from DFunLike.congr_fun this a
  refine EIKGroup.hom_ext fun A => ?_
  rw [AddMonoidHom.comp_apply, ofFree_cls, toFree_cls]
  exact EIKGroup.cls_iso (A := (A.identityGen w.toKind).baseGen w.requiresFree_toKind) (B := A)
    (Iso.refl _) (by rw [A.trivial id]; rfl)

theorem ofReduced_add_ofFree (a : UnreducedKGroup w R Γ) :
    ofReduced w R Γ (toReduced w R Γ a) + ofFree w R Γ (toFree w R Γ a) = a := by
  suffices (ofReduced w R Γ).comp (toReduced w R Γ) + (ofFree w R Γ).comp (toFree w R Γ) =
    AddMonoidHom.id _ from DFunLike.congr_fun this a
  refine hom_ext fun A => ?_
  rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, toReduced_cls,
    toFree_cls, ofReduced_cls, ofFree_cls]
  exact sub_add_cancel _ _

variable (w R Γ) in
/-- **The splitting of `K₁(RΓ)` and `Wh(RΓ)`**: `[f : F → F] ↦ ([f], [F])` is an isomorphism of
`K₁(RΓ)` with `K̃₁(RΓ) ⊕ K₀(RΓ, free)` and of `Wh(RΓ)` with `W̃h(RΓ) ⊕ K₀(RΓ, free)`. -/
def prodReduced : UnreducedKGroup w R Γ ≃+ EIKGroup w.toKind R Γ × categoryFreeKZero R Γ where
  toFun a := (toReduced w R Γ a, toFree w R Γ a)
  invFun p := ofReduced w R Γ p.1 + ofFree w R Γ p.2
  left_inv := ofReduced_add_ofFree
  right_inv p := Prod.ext
    (by
      change toReduced w R Γ (ofReduced w R Γ p.1 + ofFree w R Γ p.2) = p.1
      rw [map_add, toReduced_ofReduced, toReduced_ofFree, add_zero])
    (by
      change toFree w R Γ (ofReduced w R Γ p.1 + ofFree w R Γ p.2) = p.2
      rw [map_add, toFree_ofReduced, toFree_ofFree, zero_add])
  map_add' a b := Prod.ext (map_add _ a b) (map_add _ a b)

/-- Elements of `K₁(RΓ)` or `Wh(RΓ)` are equal if they have the same images in the reduced group and
in `K₀(RΓ, free)`. -/
theorem ext_prodReduced {a b : UnreducedKGroup w R Γ}
    (h : toReduced w R Γ a = toReduced w R Γ b) (h' : toFree w R Γ a = toFree w R Γ b) : a = b :=
  (prodReduced w R Γ).injective (Prod.ext h h')

/-! ### The quotient by the classes of the identities -/

variable (w R Γ) in
/-- The subgroup generated by the classes `[id F]`. -/
def identityClasses : AddSubgroup (UnreducedKGroup w R Γ) :=
  AddSubgroup.closure (Set.range fun A : EIKGenerator .free R Γ => cls (A.identityGen w.toKind))

/-- The classes `[id F]` generate the image of `K₀(RΓ, free)`. -/
theorem identityClasses_eq_range : identityClasses w R Γ = (ofFree w R Γ).range := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨A, rfl⟩
    exact ⟨EIKGroup.cls A, ofFree_cls A⟩
  · rintro _ ⟨a, rfl⟩
    induction a using EIKGroup.induction with
    | hz => rw [map_zero]; exact zero_mem _
    | hg A => rw [ofFree_cls]; exact AddSubgroup.subset_closure ⟨A, rfl⟩
    | hn _ h => rw [map_neg]; exact neg_mem h
    | ha _ _ h h' => rw [map_add]; exact add_mem h h'

theorem identityClasses_eq_ker : identityClasses w R Γ = (toReduced w R Γ).ker := by
  rw [identityClasses_eq_range]
  ext a
  constructor
  · rintro ⟨m, rfl⟩
    exact toReduced_ofFree m
  · intro h
    refine ⟨toFree w R Γ a, ?_⟩
    have := ofReduced_add_ofFree a
    rwa [AddMonoidHom.mem_ker.1 h, map_zero, zero_add] at this

variable (w R Γ) in
/-- **(11.28)** The quotient of `K₁(RΓ)` by the classes `[id F]` is `K̃₁(RΓ)`, and the quotient of
`Wh(RΓ)` is `W̃h(RΓ)`. -/
def reducedQuotientEquiv :
    UnreducedKGroup w R Γ ⧸ identityClasses w R Γ ≃+ EIKGroup w.toKind R Γ :=
  (QuotientAddGroup.quotientAddEquivOfEq identityClasses_eq_ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      fun a => ⟨ofReduced w R Γ a, toReduced_ofReduced a⟩)

theorem reducedQuotientEquiv_mk (A : EIKGenerator w.toKind R Γ) :
    reducedQuotientEquiv w R Γ (QuotientAddGroup.mk (cls A)) = EIKGroup.cls A :=
  toReduced_cls A

/-! ### The Whitehead group as a quotient -/

/-- An automorphism as a generator of `K₁` and as a generator of `Wh`. -/
def reindexGen (w' : UnreducedKind) (A : EIKGenerator w.toKind R Γ) : EIKGenerator w'.toKind R Γ :=
  ⟨A.obj, A.finite, A.projective, fun _ => A.free w.requiresFree_toKind, A.aut,
    fun h => (h w'.degreeOne_toKind).elim⟩

variable (R Γ) in
/-- The projection `K₁(RΓ) → Wh(RΓ)`. -/
def toWhitehead : categoryUnreducedKOne R Γ →+ categoryUnreducedWhitehead R Γ :=
  lift (fun A => cls (reindexGen .whitehead A)) (by
    intro r hr
    cases hr with
    | compose A g =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      exact relation (.compose (w := .whitehead) (reindexGen .whitehead A) g)
    | exact A B C i p hip h hi hp =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      exact relation (.exact (w := .whitehead) (reindexGen .whitehead A)
        (reindexGen .whitehead B) (reindexGen .whitehead C) i p hip h hi hp)
    | signed hw => cases hw)

@[simp]
theorem toWhitehead_cls (A : EIKGenerator UnreducedKind.one.toKind R Γ) :
    toWhitehead R Γ (cls A) = cls (reindexGen .whitehead A) :=
  lift_cls _ _ _

variable (R Γ) in
/-- The subgroup of `K₁(RΓ)` generated by the elements `[± R Hom(?, a)] - [id]` for automorphisms
`a` of objects. -/
def signedClasses : AddSubgroup (categoryUnreducedKOne R Γ) :=
  AddSubgroup.closure {z | ∃ (x : Γ) (ε : ℤˣ) (a : x ≅ x),
    z = cls (singleGen x _ UnreducedKind.one.degreeOne_toKind (signedYonedaAuto R ε a)) -
      cls (singleGen x _ UnreducedKind.one.degreeOne_toKind (Iso.refl _))}

variable (R Γ) in
/-- **(11.27)** `Wh(RΓ)` is the quotient of `K₁(RΓ)` by the subgroup generated by the elements
`[± R Hom(?, a)] - [id]`. -/
def signedQuotientEquiv :
    categoryUnreducedKOne R Γ ⧸ signedClasses R Γ ≃+ categoryUnreducedWhitehead R Γ := by
  let a : categoryUnreducedKOne R Γ ⧸ signedClasses R Γ →+ categoryUnreducedWhitehead R Γ :=
    QuotientAddGroup.lift _ (toWhitehead R Γ) ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨x, ε, b, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, toWhitehead_cls, toWhitehead_cls]
      exact relation (.signed (w := .whitehead) rfl x ε b)))
  let q : categoryUnreducedKOne R Γ →+ categoryUnreducedKOne R Γ ⧸ signedClasses R Γ :=
    QuotientAddGroup.mk' _
  let b : categoryUnreducedWhitehead R Γ →+ categoryUnreducedKOne R Γ ⧸ signedClasses R Γ :=
    lift (fun A => q (cls (reindexGen .one A))) (by
      intro r hr
      cases hr with
      | compose A g =>
        simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
        exact (congrArg q (relation (.compose (w := .one) (reindexGen .one A) g))).trans
          (map_zero q)
      | exact A B C i p hip h hi hp =>
        simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
        exact (congrArg q (relation (.exact (w := .one) (reindexGen .one A) (reindexGen .one B)
          (reindexGen .one C) i p hip h hi hp))).trans (map_zero q)
      | signed _ x ε c =>
        simp only [map_sub, FreeAbelianGroup.lift_apply_of]
        rw [← map_sub]
        exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, ε, c, rfl⟩))
  have h1 : b.comp (toWhitehead R Γ) = q := hom_ext fun A => by
    rw [AddMonoidHom.comp_apply, toWhitehead_cls]
    exact lift_cls _ _ _
  have h2 : a.comp b = AddMonoidHom.id _ := hom_ext fun A => by
    rw [AddMonoidHom.comp_apply]
    exact (congrArg a (lift_cls _ _ A)).trans (toWhitehead_cls (reindexGen .one A))
  exact ⟨⟨a, b, fun x => QuotientAddGroup.induction_on x fun y => DFunLike.congr_fun h1 y,
    fun y => DFunLike.congr_fun h2 y⟩, map_add a⟩

theorem signedQuotientEquiv_mk (a : categoryUnreducedKOne R Γ) :
    signedQuotientEquiv R Γ (QuotientAddGroup.mk a) = toWhitehead R Γ a := rfl

end UnreducedKGroup

end TopComb

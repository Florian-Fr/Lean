module

public import TopComb.Algebra.CategoryModules.EISplittingTheorem
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# K-groups and Whitehead groups of category modules

T. tom Dieck, *Transformation Groups*, I.11, (11.23)–(11.28). All seven groups have presentations
by finitely generated projectives with an automorphism. In degree zero this automorphism is
required to be the identity. In degree one the underlying module is required to be free.

The exact sequences of the underlying modules split because the rightmost object is projective.
The splitting need not commute with the automorphisms. Thus the degree-one additivity relation
also applies to upper triangular automorphisms with nonzero off-diagonal term.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

/-- The seven presentations in I.11.B. -/
inductive EIKKind
  | projective
  | free
  | reduced
  | one
  | whitehead
  | reducedOne
  | reducedWhitehead
  deriving DecidableEq

namespace EIKKind

/-- Degree-one groups use the automorphism composition relation. -/
def degreeOne : EIKKind → Prop
  | .projective | .free | .reduced => False
  | _ => True

/-- The permitted underlying modules are free in degree one and in the free version of K₀. -/
def requiresFree (k : EIKKind) : Prop := k = .free ∨ k.degreeOne

/-- The Whitehead relations kill signed automorphisms of representables. -/
def isWhitehead (k : EIKKind) : Prop := k = .whitehead ∨ k = .reducedWhitehead

/-- Presentations with explicit identity relations. -/
def killsIdentity (k : EIKKind) : Prop := k = .reducedOne ∨ k = .reducedWhitehead

end EIKKind

/-- Generators before imposing isomorphism and additivity. -/
structure EIKGenerator (k : EIKKind) (R : Type u) [CommRing R] (Γ : Type u) [SmallCategory Γ] where
  obj : Γᵒᵖ ⥤ ModuleCat.{u} R
  finite : IsFinitelyGeneratedCategoryModule obj
  projective : Projective obj
  free : k.requiresFree → IsFreeCategoryModule obj
  aut : obj ≅ obj
  trivial : ¬ k.degreeOne → aut.hom = 𝟙 _

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

namespace EIKGenerator

/-- The automorphism is obtained from a signed object automorphism by change of basis. -/
def signed (A : EIKGenerator k R Γ) : Prop :=
  ∃ (x : Γ) (a : x ≅ x) (e : A.obj ≅ freeYoneda R x),
    A.aut.hom ≫ e.hom = e.hom ≫ (freeYonedaFunctor R Γ).map a.hom ∨
    A.aut.hom ≫ e.hom = -(e.hom ≫ (freeYonedaFunctor R Γ).map a.hom)

/-- Replacing the automorphism on a fixed free module. -/
def withAut (A : EIKGenerator k R Γ) (hk : k.degreeOne) (a : A.obj ≅ A.obj) :
    EIKGenerator k R Γ :=
  { A with aut := a, trivial := fun h => (h hk).elim }

end EIKGenerator

open FreeAbelianGroup (of)

/-- Relations presenting (11.23)–(11.28). The middle automorphism in a split sequence need only
preserve the subobject and induce the specified automorphisms on it and the quotient. -/
inductive EIKRelation : FreeAbelianGroup (EIKGenerator k R Γ) → Prop
  | iso (A B : EIKGenerator k R Γ) (e : A.obj ≅ B.obj)
      (he : A.aut.hom ≫ e.hom = e.hom ≫ B.aut.hom) :
      EIKRelation (of A - of B)
  | zero (A : EIKGenerator k R Γ) (h : IsZero A.obj) : EIKRelation (of A)
  | split (A B C : EIKGenerator k R Γ) (i : A.obj ⟶ B.obj) (p : B.obj ⟶ C.obj)
      (hip : i ≫ p = 0) (h : (ShortComplex.mk i p hip).Splitting)
      (hi : A.aut.hom ≫ i = i ≫ B.aut.hom) (hp : B.aut.hom ≫ p = p ≫ C.aut.hom) :
      EIKRelation (of B - (of A + of C))
  | reduced (A : EIKGenerator k R Γ) (hk : k = .reduced) (h : IsFreeCategoryModule A.obj) :
      EIKRelation (of A)
  | compose (A : EIKGenerator k R Γ) (hk : k.degreeOne) (a : A.obj ≅ A.obj) :
      EIKRelation (of (A.withAut hk (A.aut ≪≫ a)) - (of A + of (A.withAut hk a)))
  | signed (A : EIKGenerator k R Γ) (hk : k.isWhitehead) (h : A.signed) :
      EIKRelation (of A)
  | identity (A : EIKGenerator k R Γ) (hk : k.killsIdentity) (h : A.aut.hom = 𝟙 _) :
      EIKRelation (of A)

variable (k R Γ) in
/-- The group with the indicated presentation. -/
def EIKGroup : Type (u + 1) :=
  FreeAbelianGroup (EIKGenerator k R Γ) ⧸ AddSubgroup.closure {r | EIKRelation r}

instance : AddCommGroup (EIKGroup k R Γ) := by unfold EIKGroup; infer_instance

section Names

variable (R Γ)

/-- **(11.23)** The Grothendieck group of finitely generated projective right modules. -/
abbrev categoryKZero := EIKGroup .projective R Γ

/-- **(11.24)** The Grothendieck group of finitely generated free right modules. -/
abbrev categoryFreeKZero := EIKGroup .free R Γ

/-- **(11.25)** Reduced K₀, presented by killing all classes of free modules. -/
abbrev categoryReducedKZero := EIKGroup .reduced R Γ

/-- **(11.26)** K₁ of automorphisms of finitely generated free right modules. -/
abbrev categoryKOne := EIKGroup .one R Γ

/-- **(11.27)** The Whitehead group modulo signed automorphisms of representable modules. -/
abbrev categoryWhitehead := EIKGroup .whitehead R Γ

/-- **(11.28)** K₁ with the identity relations imposed explicitly. -/
abbrev categoryReducedKOne := EIKGroup .reducedOne R Γ

/-- **(11.28)** The Whitehead group with identity relations imposed explicitly. -/
abbrev categoryReducedWhitehead := EIKGroup .reducedWhitehead R Γ

end Names

namespace EIKGroup

/-- The quotient projection. -/
def projection : FreeAbelianGroup (EIKGenerator k R Γ) →+ EIKGroup k R Γ :=
  QuotientAddGroup.mk' _

/-- The class of a generator in the group. -/
def cls (A : EIKGenerator k R Γ) : EIKGroup k R Γ := projection (of A)

theorem relation {r : FreeAbelianGroup (EIKGenerator k R Γ)} (hr : EIKRelation r) :
    projection r = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure hr)

theorem cls_iso {A B : EIKGenerator k R Γ} (e : A.obj ≅ B.obj)
    (he : A.aut.hom ≫ e.hom = e.hom ≫ B.aut.hom) : cls A = cls B :=
  sub_eq_zero.mp (by simpa only [map_sub, cls] using relation (.iso A B e he))

theorem cls_zero {A : EIKGenerator k R Γ} (h : IsZero A.obj) : cls A = 0 :=
  relation (.zero A h)

theorem cls_split {A B C : EIKGenerator k R Γ} {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}
    {hip : i ≫ p = 0} (h : (ShortComplex.mk i p hip).Splitting)
    (hi : A.aut.hom ≫ i = i ≫ B.aut.hom) (hp : B.aut.hom ≫ p = p ≫ C.aut.hom) :
    cls B = cls A + cls C :=
  sub_eq_zero.mp (by
    simpa only [map_sub, map_add, cls] using relation (.split A B C i p hip h hi hp))

theorem cls_compose (A : EIKGenerator k R Γ) (hk : k.degreeOne) (a : A.obj ≅ A.obj) :
    cls (A.withAut hk (A.aut ≪≫ a)) = cls A + cls (A.withAut hk a) :=
  sub_eq_zero.mp (by
    simpa only [map_sub, map_add, cls] using relation (.compose A hk a))

/-- Composition already forces the class of an identity automorphism to vanish. -/
theorem cls_identity (A : EIKGenerator k R Γ) (hk : k.degreeOne) (ha : A.aut.hom = 𝟙 _) :
    cls A = 0 := by
  have h := cls_compose A hk A.aut
  have eq : cls (A.withAut hk (A.aut ≪≫ A.aut)) = cls (A.withAut hk A.aut) := by
    refine cls_iso (A := A.withAut hk (A.aut ≪≫ A.aut)) (B := A.withAut hk A.aut) (Iso.refl _) ?_
    change (A.aut.hom ≫ A.aut.hom) ≫ 𝟙 _ = 𝟙 _ ≫ A.aut.hom
    simp [ha]
  rw [eq] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

variable {G : Type*} [AddCommGroup G]

/-- Descent of any assignment to the generators that annihilates the indicated relations. -/
def lift (f : EIKGenerator k R Γ → G) (hf : ∀ r, EIKRelation r → FreeAbelianGroup.lift f r = 0) :
    EIKGroup k R Γ →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f)
    ((AddSubgroup.closure_le _).2 fun r hr => AddMonoidHom.mem_ker.2 (hf r hr))

@[simp]
theorem lift_cls (f : EIKGenerator k R Γ → G) (hf) (A : EIKGenerator k R Γ) :
    lift f hf (cls A) = f A := by
  exact FreeAbelianGroup.lift_apply_of f A

@[elab_as_elim]
theorem induction {P : EIKGroup k R Γ → Prop} (a : EIKGroup k R Γ)
    (hz : P 0) (hg : ∀ A, P (cls A)) (hn : ∀ x, P x → P (-x))
    (ha : ∀ x y, P x → P y → P (x + y)) : P a := by
  refine QuotientAddGroup.induction_on a fun z => ?_
  change P (projection z)
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact hz
  | of x => exact hg x
  | neg x ih => rw [map_neg]; exact hn _ ih
  | add x y ix iy => rw [map_add]; exact ha _ _ ix iy

theorem hom_ext {f g : EIKGroup k R Γ →+ G} (h : ∀ A, f (cls A) = g (cls A)) : f = g := by
  apply AddMonoidHom.ext
  intro a
  exact induction a (by simp) h (fun _ hx => by rw [map_neg, map_neg, hx])
    (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])

end EIKGroup

end TopComb

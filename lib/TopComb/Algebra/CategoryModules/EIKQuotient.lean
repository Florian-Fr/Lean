module

public import TopComb.Algebra.CategoryModules.EIKTheory

/-!
# Cokernels and quotients in the K-group presentations

The maps between presentations send each class to the corresponding class with the same
module and automorphism. We identify reduced K₀ with the quotient by the image of free K₀ and
the Whitehead group with the quotient of K₁ by the indicated signed classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TopComb

variable {k l : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

/-- Conditions for the canonical map from one presentation to another. -/
structure EIKKind.Comparison (k l : EIKKind) : Prop where
  degree : k.degreeOne ↔ l.degreeOne
  free : l.requiresFree → k.requiresFree
  reduced : k = .reduced → l = .reduced
  whitehead : k.isWhitehead → l.isWhitehead
  identity : k.killsIdentity → l.killsIdentity

/-- Reinterpret a generator without changing its underlying module or automorphism. -/
def EIKGenerator.reindex (A : EIKGenerator k R Γ) (hd : k.degreeOne ↔ l.degreeOne)
    (hf : l.requiresFree → k.requiresFree) : EIKGenerator l R Γ where
  obj := A.obj
  finite := A.finite
  projective := A.projective
  free h := A.free (hf h)
  aut := A.aut
  trivial h := A.trivial (mt hd.mp h)

namespace EIKGroup

/-- Additivity for all invariant short exact sequences, since the underlying quotient module
is projective. No equivariance of a section is needed. -/
theorem cls_shortExact {A B C : EIKGenerator k R Γ} {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}
    {hip : i ≫ p = 0} (h : (ShortComplex.mk i p hip).ShortExact)
    (hi : A.aut.hom ≫ i = i ≫ B.aut.hom) (hp : B.aut.hom ≫ p = p ≫ C.aut.hom) :
    cls B = cls A + cls C := by
  have : Projective (ShortComplex.mk i p hip).X₃ := C.projective
  exact cls_split h.splittingOfProjective hi hp

section Compare

variable {G : Type*} [AddCommGroup G]
  (hd : k.degreeOne ↔ l.degreeOne) (hf : l.requiresFree → k.requiresFree)
  (f : EIKGroup l R Γ →+ G)
  (hr : ∀ A : EIKGenerator k R Γ, k = .reduced → IsFreeCategoryModule A.obj →
    f (cls (A.reindex hd hf)) = 0)
  (hw : ∀ A : EIKGenerator k R Γ, k.isWhitehead → A.signed → f (cls (A.reindex hd hf)) = 0)
  (hi : ∀ A : EIKGenerator k R Γ, k.killsIdentity → A.aut.hom = 𝟙 _ →
    f (cls (A.reindex hd hf)) = 0)

/-- Descent across presentations reduces to checking the extra quotient relations. -/
def liftReindex : EIKGroup k R Γ →+ G := by
  refine lift (fun A => f (cls (A.reindex hd hf))) ?_
  intro r h
  cases h with
  | iso A B e he =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact congrArg f (cls_iso (A := A.reindex hd hf) (B := B.reindex hd hf) e he)
  | zero A hz =>
    rw [FreeAbelianGroup.lift_apply_of, cls_zero (A := A.reindex hd hf) hz, map_zero]
  | split A B C i p hip hs ha hb =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    rw [cls_split (A := A.reindex hd hf) (B := B.reindex hd hf) (C := C.reindex hd hf)
      (i := i) (p := p) hs ha hb, map_add]
  | compose A hk a =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact (congrArg f (cls_compose (A.reindex hd hf) (hd.mp hk) a)).trans (map_add f _ _)
  | reduced A hk hA =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact hr A hk hA
  | signed A hk hA =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact hw A hk hA
  | identity A hk hA =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact hi A hk hA

@[simp]
theorem liftReindex_cls (A : EIKGenerator k R Γ) :
    liftReindex hd hf f hr hw hi (cls A) = f (cls (A.reindex hd hf)) :=
  lift_cls _ _ _

end Compare

variable (R Γ) in
/-- The homomorphism of K-groups induced by a comparison of presentations. -/
def compare (h : EIKKind.Comparison k l) : EIKGroup k R Γ →+ EIKGroup l R Γ :=
  liftReindex h.degree h.free (AddMonoidHom.id _)
    (fun A hk ha => relation (.reduced (A.reindex h.degree h.free) (h.reduced hk) ha))
    (fun A hk ha => relation (.signed (A.reindex h.degree h.free) (h.whitehead hk) ha))
    (fun A hk ha => relation (.identity (A.reindex h.degree h.free) (h.identity hk) ha))

@[simp]
theorem compare_cls (h : EIKKind.Comparison k l) (A : EIKGenerator k R Γ) :
    compare R Γ h (cls A) = cls (A.reindex h.degree h.free) :=
  liftReindex_cls _ _ _ _ _ _ _

/-- When the admissible objects agree, an explicit inverse to the induced quotient map comes
from assigning the original generator modulo the extra relations. -/
def quotientEquiv (h : EIKKind.Comparison k l) (hfree : k.requiresFree → l.requiresFree)
    (N : AddSubgroup (EIKGroup k R Γ)) (hn : N ≤ (compare R Γ h).ker)
    (hr : ∀ A : EIKGenerator k R Γ, l = .reduced → IsFreeCategoryModule A.obj → cls A ∈ N)
    (hw : ∀ A : EIKGenerator k R Γ, l.isWhitehead → A.signed → cls A ∈ N)
    (hi : ∀ A : EIKGenerator k R Γ, l.killsIdentity → A.aut.hom = 𝟙 _ → cls A ∈ N) :
    EIKGroup k R Γ ⧸ N ≃+ EIKGroup l R Γ := by
  let a := QuotientAddGroup.lift N (compare R Γ h) hn
  let b := liftReindex h.degree.symm hfree (QuotientAddGroup.mk' N)
    (fun A hk ha => (QuotientAddGroup.eq_zero_iff _).2 (hr (A.reindex _ hfree) hk ha))
    (fun A hk ha => (QuotientAddGroup.eq_zero_iff _).2 (hw (A.reindex _ hfree) hk ha))
    (fun A hk ha => (QuotientAddGroup.eq_zero_iff _).2 (hi (A.reindex _ hfree) hk ha))
  have hab : b.comp (compare R Γ h) = QuotientAddGroup.mk' N := by
    apply hom_ext
    intro A
    rw [AddMonoidHom.comp_apply, compare_cls]
    exact liftReindex_cls _ _ _ _ _ _ _
  have hba : a.comp b = AddMonoidHom.id _ := by
    apply hom_ext
    intro A
    rw [AddMonoidHom.comp_apply]
    have hb : b (cls A) = QuotientAddGroup.mk' N (cls (A.reindex h.degree.symm hfree)) :=
      liftReindex_cls _ _ _ _ _ _ _
    rw [hb]
    exact compare_cls h (A.reindex h.degree.symm hfree)
  refine ⟨⟨a, b, ?_, ?_⟩, map_add a⟩
  · intro x
    exact QuotientAddGroup.induction_on x fun y => DFunLike.congr_fun hab y
  · exact fun y => DFunLike.congr_fun hba y

/-- The comparison of free and projective presentations. -/
theorem freeComparison : EIKKind.Comparison .free .projective := by
  constructor <;> simp [EIKKind.degreeOne, EIKKind.requiresFree, EIKKind.isWhitehead,
    EIKKind.killsIdentity]

/-- The comparison killing free projectives. -/
theorem reducedComparison : EIKKind.Comparison .projective .reduced := by
  constructor <;> simp [EIKKind.degreeOne, EIKKind.requiresFree, EIKKind.isWhitehead,
    EIKKind.killsIdentity]

variable (R Γ) in
/-- The canonical map from free K₀ to projective K₀. -/
def freeToProjective : categoryFreeKZero R Γ →+ categoryKZero R Γ :=
  compare R Γ freeComparison

/-- **(11.25)** The reduced presentation computes the cokernel of the canonical map. -/
def reducedKZeroEquiv (R Γ : Type u) [CommRing R] [SmallCategory Γ] :
    categoryKZero R Γ ⧸ (freeToProjective R Γ).range ≃+ categoryReducedKZero R Γ := by
  refine quotientEquiv reducedComparison (fun h => (by
    simp [EIKKind.requiresFree, EIKKind.degreeOne] at h)) _ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hz
    clear hz
    rw [AddMonoidHom.mem_ker]
    induction a using induction with
    | hz => simp
    | hg A =>
      unfold freeToProjective
      rw [compare_cls, compare_cls]
      exact relation (.reduced _ rfl (A.free (Or.inl rfl)))
    | hn _ h => rw [map_neg, map_neg, h, neg_zero]
    | ha _ _ h h' => rw [map_add, map_add, h, h', add_zero]
  · intro A _ hf
    let B : EIKGenerator .free R Γ :=
      ⟨A.obj, A.finite, A.projective, fun _ => hf, A.aut, fun _ => A.trivial id⟩
    exact AddMonoidHom.mem_range.mpr ⟨cls B, compare_cls freeComparison B⟩
  · simp [EIKKind.isWhitehead]
  · simp [EIKKind.killsIdentity]

/-- Comparison imposing signed representable relations. -/
theorem whiteheadComparison : EIKKind.Comparison .one .whitehead := by
  constructor <;> simp [EIKKind.degreeOne, EIKKind.requiresFree, EIKKind.isWhitehead,
    EIKKind.killsIdentity]

variable (R Γ) in
/-- The subgroup generated by signed representable classes. -/
def signedSubgroup : AddSubgroup (categoryKOne R Γ) :=
  AddSubgroup.closure {a | ∃ A : EIKGenerator .one R Γ, A.signed ∧ cls A = a}

/-- **(11.27)** The Whitehead group is the quotient of K₁ by signed representable classes. -/
def whiteheadEquiv (R Γ : Type u) [CommRing R] [SmallCategory Γ] :
    categoryKOne R Γ ⧸ signedSubgroup R Γ ≃+ categoryWhitehead R Γ := by
  refine quotientEquiv whiteheadComparison (fun _ => Or.inr trivial) _ ?_ ?_ ?_ ?_
  · apply (AddSubgroup.closure_le _).2
    rintro _ ⟨A, ha, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, compare_cls]
    exact relation (.signed _ (Or.inl rfl) ha)
  · simp
  · exact fun A _ h => AddSubgroup.subset_closure ⟨A, h, rfl⟩
  · simp [EIKKind.killsIdentity]

/-- Comparison imposing the identity relation on K₁. -/
theorem reducedOneComparison : EIKKind.Comparison .one .reducedOne := by
  constructor <;> simp [EIKKind.degreeOne, EIKKind.requiresFree, EIKKind.isWhitehead,
    EIKKind.killsIdentity]

/-- Comparison imposing the identity relation on Whitehead classes. -/
theorem reducedWhiteheadComparison : EIKKind.Comparison .whitehead .reducedWhitehead := by
  constructor <;> simp [EIKKind.degreeOne, EIKKind.requiresFree, EIKKind.isWhitehead,
    EIKKind.killsIdentity]

variable (k R Γ) in
/-- The subgroup generated by classes of identity automorphisms. -/
def identitySubgroup : AddSubgroup (EIKGroup k R Γ) :=
  AddSubgroup.closure {a | ∃ A : EIKGenerator k R Γ, A.aut.hom = 𝟙 _ ∧ cls A = a}

theorem identitySubgroup_eq_bot (hk : k.degreeOne) : identitySubgroup k R Γ = ⊥ := by
  apply eq_bot_iff.2
  apply (AddSubgroup.closure_le _).2
  rintro _ ⟨A, ha, rfl⟩
  exact cls_identity A hk ha

/-- **(11.28)** The indicated identity quotient of K₁. -/
def reducedOneEquiv (R Γ : Type u) [CommRing R] [SmallCategory Γ] :
    categoryKOne R Γ ⧸ identitySubgroup .one R Γ ≃+ categoryReducedKOne R Γ := by
  refine quotientEquiv reducedOneComparison (fun _ => Or.inr trivial) _ ?_ ?_ ?_ ?_
  · rw [identitySubgroup_eq_bot (k := .one) trivial]; exact bot_le
  · simp
  · simp [EIKKind.isWhitehead]
  · exact fun A _ h => AddSubgroup.subset_closure ⟨A, h, rfl⟩

/-- **(11.28)** The indicated identity quotient of the Whitehead group. -/
def reducedWhiteheadEquiv (R Γ : Type u) [CommRing R] [SmallCategory Γ] :
    categoryWhitehead R Γ ⧸ identitySubgroup .whitehead R Γ ≃+ categoryReducedWhitehead R Γ := by
  refine quotientEquiv reducedWhiteheadComparison (fun _ => Or.inr trivial) _ ?_ ?_ ?_ ?_
  · rw [identitySubgroup_eq_bot (k := .whitehead) trivial]; exact bot_le
  · simp
  · intro A _ h
    have hz : cls A = 0 := relation (.signed A (Or.inl rfl) h)
    rw [hz]
    exact AddSubgroup.zero_mem _
  · exact fun A _ h => AddSubgroup.subset_closure ⟨A, h, rfl⟩

end EIKGroup

end TopComb

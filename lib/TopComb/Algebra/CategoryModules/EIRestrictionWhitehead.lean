module

public import TopComb.Algebra.CategoryModules.EIRestrictionModules
public import TopComb.Algebra.CategoryModules.EIKSplitting
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Signed permutations in the Whitehead groups

A permutation of a free basis is a product of transpositions. For a transposition of `i`
and `j`, the difference of these basis vectors spans a summand on which the action is
minus the identity, and the quotient action is the identity. This proves vanishing in the
Whitehead group over any coefficient ring, without division by two.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

namespace BasisSum

variable {C : Type*} [Category* C] [HasCoproducts.{u} C]
  (X : C) {ι : Type u}

/-- A sum of copies of one object. -/
abbrev copies (ι : Type u) := ∐ (fun _ : ι => X)

/-- The map at one index of a sum of copies. -/
abbrev ins (i : ι) : X ⟶ copies X ι := Sigma.ι (fun _ : ι => X) i

/-- Permute the copies. -/
def perm (σ : Equiv.Perm ι) : copies X ι ≅ copies X ι where
  hom := Sigma.desc fun i => ins X (σ i)
  inv := Sigma.desc fun i => ins X (σ.symm i)
  hom_inv_id := Sigma.hom_ext _ _ fun i => by simp [ins]
  inv_hom_id := Sigma.hom_ext _ _ fun i => by simp [ins]

@[reassoc (attr := simp)]
theorem ins_perm (σ : Equiv.Perm ι) (i : ι) :
    ins X i ≫ (perm X σ).hom = ins X (σ i) :=
  Sigma.ι_comp_desc _ i

theorem perm_mul (σ τ : Equiv.Perm ι) : perm X (σ * τ) = perm X τ ≪≫ perm X σ := by
  apply Iso.ext
  apply Sigma.hom_ext
  intro i
  change ins X i ≫ (perm X (σ * τ)).hom = ins X i ≫ (perm X τ).hom ≫ (perm X σ).hom
  simp

variable (i : ι)

/-- Inclusion of the remaining summands. -/
def tailIn : copies X {j // j ≠ i} ⟶ copies X ι :=
  Sigma.desc fun j => ins X j.val

@[reassoc (attr := simp)]
theorem ins_tailIn (j : {j // j ≠ i}) : ins X j ≫ tailIn X i = ins X j.val :=
  Sigma.ι_comp_desc _ j

variable (c : X ⟶ copies X {j // j ≠ i})

open Classical in
/-- Delete the i-th copy and map its generator to `c`. -/
def delete : copies X ι ⟶ copies X {j // j ≠ i} :=
  Sigma.desc fun j => if h : j = i then c else ins X ⟨j, h⟩

@[reassoc (attr := simp)]
theorem ins_delete : ins X i ≫ delete X i c = c := by
  simp [ins, delete]

@[reassoc]
theorem other_delete {j : ι} (h : j ≠ i) :
    ins X j ≫ delete X i c = ins X ⟨j, h⟩ := by
  simp [ins, delete, h]

@[reassoc (attr := simp)]
theorem tailIn_delete : tailIn X i ≫ delete X i c = 𝟙 _ := by
  apply Sigma.hom_ext
  intro j
  change ins X j ≫ tailIn X i ≫ delete X i c = ins X j ≫ 𝟙 _
  rw [ins_tailIn_assoc, other_delete X i c j.property, Category.comp_id]

variable [Preadditive C]

/-- A generator for the kernel of deletion. -/
def difference : X ⟶ copies X ι := ins X i - c ≫ tailIn X i

theorem difference_delete : difference X i c ≫ delete X i c = 0 := by
  simp [difference, Preadditive.sub_comp]

/-- The deletion sequence is split exact on underlying objects. -/
def deleteSplitting :
    (ShortComplex.mk (difference X i c) (delete X i c) (difference_delete X i c)).Splitting := by
  classical
  let r : copies X ι ⟶ X := Sigma.desc fun j => if j = i then 𝟙 X else 0
  have hri : ins X i ≫ r = 𝟙 X := by simp [ins, r]
  have hrj (j : ι) (h : j ≠ i) : ins X j ≫ r = 0 := by simp [ins, r, h]
  have hs : tailIn X i ≫ r = 0 := by
    apply Sigma.hom_ext
    intro j
    change ins X j ≫ tailIn X i ≫ r = ins X j ≫ 0
    rw [ins_tailIn_assoc, hrj _ j.property, comp_zero]
  refine ⟨r, tailIn X i, ?_, tailIn_delete _ _ _, ?_⟩
  · change difference X i c ≫ r = 𝟙 X
    rw [difference, Preadditive.sub_comp, hri, Category.assoc, hs, comp_zero, sub_zero]
  · apply Sigma.hom_ext
    intro j
    change ins X j ≫ (r ≫ difference X i c + delete X i c ≫ tailIn X i) = ins X j ≫ 𝟙 _
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, Category.comp_id]
    by_cases h : j = i
    · subst j
      rw [hri, ins_delete, Category.id_comp, difference, sub_add_cancel]
    · rw [hrj j h, zero_comp, zero_add, other_delete _ _ _ h, ins_tailIn]

end BasisSum

namespace EIKGroup

open BasisSum

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {ι : Type u} (x : Γ)

/-- A finite sum of copies of a representable with its specified automorphism. -/
def copiesGen (k : EIKKind) (hk : k.degreeOne) [Finite ι]
    (a : copies (freeYoneda R x) ι ≅ copies (freeYoneda R x) ι) :
    EIKGenerator k R Γ := by
  let Y := freeYoneda R x
  have hs : ∀ _ : ι, IsFreeSummandIn Set.univ Y := fun _ => Or.inr ⟨x, trivial, ⟨Iso.refl Y⟩⟩
  have hf : IsFreeCategoryModule (copies Y ι) := ⟨ι, fun _ => Y, hs, ⟨Iso.refl _⟩⟩
  exact ⟨copies Y ι, ⟨ι, fun _ => Y, inferInstance, hs, 𝟙 _, inferInstance⟩,
    hf.projective, fun _ => hf, a, fun h => (h hk).elim⟩

/-- A single representable with an automorphism. -/
def singleGen (k : EIKKind) (hk : k.degreeOne) (a : freeYoneda R x ≅ freeYoneda R x) :
    EIKGenerator k R Γ :=
  let h := freeYoneda_free_finitelyGenerated R x
  ⟨_, h.2, h.1.projective, fun _ => h.1, a, fun hn => (hn hk).elim⟩

variable (hw : k.isWhitehead)

theorem degreeOne_of_whitehead {k : EIKKind} (h : k.isWhitehead) : k.degreeOne := by
  rcases h with rfl | rfl <;> trivial

/-- On a sum of copies, an invariant line of signed representable type may be deleted. -/
theorem cls_delete [Finite ι] (i : ι)
    (c : freeYoneda R x ⟶ copies (freeYoneda R x) {j // j ≠ i})
    (a : copies (freeYoneda R x) ι ≅ copies (freeYoneda R x) ι)
    (b : copies (freeYoneda R x) {j // j ≠ i} ≅ copies (freeYoneda R x) {j // j ≠ i})
    (d : freeYoneda R x ≅ freeYoneda R x)
    (hd : (singleGen x k (degreeOne_of_whitehead hw) d).signed)
    (h₁ : d.hom ≫ difference _ i c = difference _ i c ≫ a.hom)
    (h₂ : a.hom ≫ delete _ i c = delete _ i c ≫ b.hom) :
    cls (copiesGen x k (degreeOne_of_whitehead hw) a) =
      cls (copiesGen x k (degreeOne_of_whitehead hw) b) := by
  have hk := degreeOne_of_whitehead hw
  have h := cls_split (A := singleGen x k hk d) (B := copiesGen x k hk a)
    (C := copiesGen x k hk b) (i := difference _ i c) (p := delete _ i c)
    (hip := difference_delete _ i c) (deleteSplitting _ i c) h₁ h₂
  have hz : cls (singleGen x k hk d) = 0 := relation (.signed _ hw hd)
  exact h.trans (by rw [hz, zero_add])

variable (R)

/-- The class of a basis transposition vanishes. Its invariant line is spanned by the
difference of the exchanged generators. -/
theorem cls_swap [Finite ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) :
    cls (copiesGen x k (degreeOne_of_whitehead hw) (perm (freeYoneda R x) (Equiv.swap i j))) = 0 := by
  let X := freeYoneda R x
  let t : {z // z ≠ i} := ⟨j, Ne.symm h⟩
  let c := ins X t
  let d : X ≅ X := ⟨-𝟙 X, -𝟙 X, by simp, by simp⟩
  have hd : (singleGen x k (degreeOne_of_whitehead hw) d).signed := by
    refine ⟨x, Iso.refl _, Iso.refl _, Or.inr ?_⟩
    change (-𝟙 X) ≫ 𝟙 _ = -(𝟙 _ ≫ (freeYonedaFunctor R Γ).map (𝟙 x))
    rw [(freeYonedaFunctor R Γ).map_id, Category.comp_id, Category.id_comp]
  refine (cls_delete x hw i c _ (Iso.refl _) d hd ?_ ?_).trans
    (cls_identity _ (degreeOne_of_whitehead hw) rfl)
  · have hc : c ≫ tailIn X i = ins X j := ins_tailIn X i t
    change (-𝟙 X) ≫ difference X i c = difference X i c ≫ (perm X (Equiv.swap i j)).hom
    rw [difference, hc, Preadditive.neg_comp, Category.id_comp, neg_sub, Preadditive.sub_comp,
      ins_perm, ins_perm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · change (perm X (Equiv.swap i j)).hom ≫ delete X i c = delete X i c ≫ 𝟙 _
    rw [Category.comp_id]
    apply Sigma.hom_ext
    intro z
    change ins X z ≫ (perm X (Equiv.swap i j)).hom ≫ delete X i c = ins X z ≫ delete X i c
    rw [ins_perm_assoc]
    by_cases hi : z = i
    · subst z
      rw [Equiv.swap_apply_left, ins_delete, other_delete X i c (Ne.symm h)]
    by_cases hj : z = j
    · subst z
      rw [Equiv.swap_apply_right, ins_delete, other_delete X i c (Ne.symm h)]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem cls_perm [Finite ι] (σ : Equiv.Perm ι) :
    cls (copiesGen x k (degreeOne_of_whitehead hw) (perm (freeYoneda R x) σ)) = 0 := by
  classical
  have hk := degreeOne_of_whitehead hw
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    apply cls_identity _ hk
    change (perm (freeYoneda R x) (1 : Equiv.Perm ι)).hom = 𝟙 _
    apply Sigma.hom_ext
    intro i
    rw [Category.comp_id]
    exact ins_perm _ _ i
  | swap_mul σ i j hij ih =>
    rw [perm_mul]
    exact (cls_compose (copiesGen x k hk (perm (freeYoneda R x) σ)) hk
      (perm (freeYoneda R x) (Equiv.swap i j))).trans
      ((congrArg₂ (· + ·) ih (cls_swap R x hw i j hij)).trans (add_zero _))

variable {R}

/-- Diagonal classes are sums of the individual classes. When the entries are signed
representable automorphisms every term vanishes. -/
theorem cls_diagonal {ι : Type u} [Finite ι]
    (d : ι → (freeYoneda R x ≅ freeYoneda R x))
    (hd : ∀ i, (singleGen x k (degreeOne_of_whitehead hw) (d i)).signed) :
    cls (copiesGen x k (degreeOne_of_whitehead hw) (Limits.Sigma.mapIso d)) = 0 := by
  classical
  let X := freeYoneda R x
  have hk := degreeOne_of_whitehead hw
  by_cases hn : Nonempty ι
  · let i := hn.some
    let b : {j // j ≠ i} → (X ≅ X) := fun j => d j.val
    refine (cls_delete x hw i 0 _ (Limits.Sigma.mapIso b) (d i) (hd i) ?_ ?_).trans
      (cls_diagonal b fun j => hd j.val)
    · rw [difference, zero_comp, sub_zero]
      exact (Sigma.ι_mapIso_hom d i).symm
    · apply Sigma.hom_ext
      intro j
      rw [Sigma.ι_mapIso_hom_assoc]
      by_cases h : j = i
      · subst j
        change (d i).hom ≫ ins X i ≫ delete X i 0 = ins X i ≫ delete X i 0 ≫ _
        rw [ins_delete, ins_delete_assoc, comp_zero, zero_comp]
      · change (d j).hom ≫ ins X j ≫ delete X i 0 = ins X j ≫ delete X i 0 ≫ _
        rw [other_delete X i 0 h, other_delete_assoc X i 0 h]
        exact (Sigma.ι_mapIso_hom b ⟨j, h⟩).symm
  · apply cls_zero
    exact (IsZero.iff_id_eq_zero (copies X ι)).2
      (Sigma.hom_ext _ _ fun i => (hn ⟨i⟩).elim)
termination_by Nat.card ι
decreasing_by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite {j // j ≠ i}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)

/-- Signed monomial automorphisms have zero Whitehead class. -/
theorem cls_monomial [Finite ι] (A : EIKGenerator k R Γ)
    (e : copies (freeYoneda R x) ι ≅ A.obj)
    (σ : Equiv.Perm ι) (d : ι → (freeYoneda R x ≅ freeYoneda R x))
    (hd : ∀ i, (singleGen x k (degreeOne_of_whitehead hw) (d i)).signed)
    (he : ∀ i, ins _ i ≫ e.hom ≫ A.aut.hom = (d i).hom ≫ ins _ (σ i) ≫ e.hom) :
    cls A = 0 := by
  let X := freeYoneda R x
  have hk := degreeOne_of_whitehead hw
  let a := Limits.Sigma.mapIso d
  let b := perm X σ
  let B := copiesGen x k hk a
  have hm : (a.hom ≫ b.hom) ≫ e.hom = e.hom ≫ A.aut.hom := by
    apply Sigma.hom_ext
    intro i
    rw [Category.assoc, Sigma.ι_mapIso_hom_assoc]
    exact (congrArg ((d i).hom ≫ ·) (ins_perm_assoc X σ i e.hom)).trans (he i).symm
  refine (cls_iso (A := B.withAut hk (B.aut ≪≫ b)) (B := A) e hm).symm.trans ?_
  refine (cls_compose B hk b).trans ?_
  exact (congrArg₂ (· + ·) (cls_diagonal x hw d hd) (cls_perm R x hw σ)).trans (add_zero _)

end EIKGroup

end TopComb

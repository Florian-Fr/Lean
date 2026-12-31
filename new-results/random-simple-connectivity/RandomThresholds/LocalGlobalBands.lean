import RandomThresholds.LocalGlobalSeparator

/-! Depth-band portion of the small separator proof.

For a nonnegative integer face depth which changes by at most one between
adjacent faces, delete a cheapest shifted residue modulo u. The surviving
faces lie in disjoint depth bands. There is at most one band containing
more than two thirds of the original faces. A separator for this single
heavy band extends to a separator of the entire face set with additive
cost at most |S|/u. The geometric task is reduced to bounding a separator
within a short depth band of the primal BFS tree. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E : Type*} [DecidableEq F] [DecidableEq E]

/-- Distribute faces among shifts so that exactly one shift deletes a face. -/
def shiftLabel (u : ℕ) [NeZero u] (depth : F → ℕ) (f : F) : Fin u :=
  -(Fin.ofNat u (depth f))

def shiftRemoved (u : ℕ) [NeZero u] (depth : F → ℕ) (S : Finset F) (r : Fin u) : Finset F :=
  S.filter fun f => shiftLabel u depth f = r

def band (u : ℕ) [NeZero u] (depth : F → ℕ) (r : Fin u) (f : F) : ℕ :=
  (depth f + r.val) / u

omit [DecidableEq F] in
theorem shiftLabel_eq_iff {u : ℕ} [NeZero u] (depth : F → ℕ) (f : F) (r : Fin u) :
    shiftLabel u depth f = r ↔ (depth f + r.val) % u = 0 := by
  have hval : ((Fin.ofNat u (depth f) + r : Fin u) : ℕ) = (depth f + r.val) % u := by
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod]
  have hzero : (Fin.ofNat u (depth f) + r = 0) ↔ (depth f + r.val)%u = 0 := by
    constructor
    · intro h
      rw [h,Fin.val_zero] at hval
      exact hval.symm
    · intro h
      apply Fin.ext
      rw [hval,h,Fin.val_zero]
  rw [← hzero, shiftLabel]
  constructor
  · rintro rfl
    exact add_neg_cancel _
  · intro h
    have h' := congrArg (fun x => -(Fin.ofNat u (depth f)) + x) h
    simpa [← add_assoc] using h'.symm

omit [DecidableEq F] in
/-- One residue class deletes at most floor(|S|/u) faces. -/
theorem exists_cheap_shift (u : ℕ) (hu : 0 < u) (depth : F → ℕ) (S : Finset F) :
    letI : NeZero u := ⟨hu.ne'⟩
    ∃ r : Fin u, (shiftRemoved u depth S r).card ≤ S.card/u := by
  classical
  let _ : NeZero u := ⟨hu.ne'⟩
  have hsum : ∑ r ∈ (univ : Finset (Fin u)), (shiftRemoved u depth S r).card = S.card := by
    simp only [shiftRemoved,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true]
  by_contra! h
  -- A strict inequality in every summand is stronger by at least u.
  have hle : ∑ _r ∈ (univ : Finset (Fin u)), (S.card/u+1) ≤
      ∑ r ∈ (univ : Finset (Fin u)), (shiftRemoved u depth S r).card :=
    sum_le_sum (s := (univ : Finset (Fin u))) (f := fun _ => S.card/u+1)
      (g := fun r => (shiftRemoved u depth S r).card) (fun r _ => h r)
  rw [hsum] at hle
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hle
  have hx := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (S.card/u))
  rw [Nat.mul_comm] at hle
  change S.card < (S.card/u+1)*u at hx
  exact (not_lt_of_ge hle) hx

/-- Consecutive nonremoved integer depths cannot cross a band boundary. -/
theorem quotient_eq_of_adjacent_nonzero_mod {u x y : ℕ} (hu : 0 < u)
    (hxy : x ≤ y+1) (hyx : y ≤ x+1) (hx : x%u ≠ 0) (hy : y%u ≠ 0) : x/u = y/u := by
  suffices h : ∀ x y : ℕ, y ≤ x+1 → y%u ≠ 0 → ¬ x/u < y/u by
    exact Nat.le_antisymm (Nat.le_of_not_gt (h y x hxy hx)) (Nat.le_of_not_gt (h x y hyx hy))
  intro a b hab hb hlt
  have hq : (a/u+1)*u ≤ (b/u)*u := Nat.mul_le_mul_right u hlt
  have ha : a < (a/u+1)*u := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (a/u))
  have hsum : (b/u)*u + b%u = b := by simpa [Nat.mul_comm] using Nat.div_add_mod b u
  omega

namespace TriangleIncidence

variable (D : TriangleIncidence F E)

/-- A finite set of labels on the surviving faces, and a proof that different
labels cannot share any domain side, gives a dual separator. Label types may
be infinite: only their finite image is used. -/
theorem exists_separator_of_labels {P : Type*} [DecidableEq P] {S Z : Finset F}
    (hZ : Z ⊆ S) (label : F → P)
    (hsmall : ∀ p, 3*((S \ Z).filter fun f => label f = p).card ≤ 2*S.card)
    (hsep : ∀ f ∈ S \ Z, ∀ g ∈ S \ Z, label f ≠ label g → Disjoint (D.sides f) (D.sides g)) :
    ∃ sep : D.DualSeparator S, sep.removed = Z := by
  classical
  let L := (S \ Z).image label
  let owner' : F → ↥L ⊕ Unit := fun f => if h : label f ∈ L then .inl ⟨label f,h⟩ else .inr ()
  let eqv : (↥L ⊕ Unit) ≃ Fin (Fintype.card (↥L ⊕ Unit)) := Fintype.equivFin _
  let owner := fun f => eqv (owner' f)
  have heq : ∀ f ∈ S \ Z, ∀ g ∈ S \ Z, owner f = owner g ↔ label f = label g := by
    intro f hf g hg
    have hf' : label f ∈ L := mem_image_of_mem _ hf
    have hg' : label g ∈ L := mem_image_of_mem _ hg
    simp [owner,owner',hf',hg']
  refine ⟨⟨Z,hZ,_,owner,?_,?_⟩,rfl⟩
  · intro i
    by_cases hne : ((S \ Z).filter fun f => owner f = i).Nonempty
    · obtain ⟨f,hf⟩ := hne
      obtain ⟨hf1,hf2⟩ := mem_filter.mp hf
      have hsub : (S \ Z).filter (fun g => owner g = i) ⊆ (S \ Z).filter (fun g => label g = label f) := by
        intro g hg
        obtain ⟨hg1,hg2⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨hg1,(heq g hg1 f hf1).mp (hg2.trans hf2.symm)⟩
      exact (Nat.mul_le_mul_left 3 (card_le_card hsub)).trans (hsmall (label f))
    · have hz := not_nonempty_iff_eq_empty.mp hne
      simp [hz]
  · intro f hf g hg hn
    exact hsep f hf g hg fun h => hn ((heq f hf g hg).mpr h)

/-- Two different large bands cannot both contain more than 2/3 of the
original face set. -/
theorem other_fiber_small {S P : Finset F} (hP : P ⊆ S) (label : F → ℕ)
    {j j' : ℕ} (hne : j ≠ j')
    (hbig : 2*S.card < 3*(P.filter fun f => label f = j).card) :
    3*(P.filter fun f => label f = j').card ≤ 2*S.card := by
  classical
  have hd : Disjoint (P.filter fun f => label f = j) (P.filter fun f => label f = j') := by
    rw [disjoint_left]
    intro f hf hg
    exact hne ((mem_filter.mp hf).2.symm.trans (mem_filter.mp hg).2)
  have hsub : (P.filter fun f => label f = j) ∪ (P.filter fun f => label f = j') ⊆ S :=
    union_subset ((filter_subset _ _).trans hP) ((filter_subset _ _).trans hP)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd] at hcard
  omega

/-- A separator for any heavy surviving band suffices to separate all the
faces after deleting the inexpensive residue class. This is a finite
assembly theorem; its only geometric input is the short-band separator. -/
theorem exists_separator_from_heavy_band (S : Finset F) (u : ℕ) (hu : 0 < u) (B : ℕ)
    (depth : F → ℕ)
    (hadj : ∀ f ∈ S, ∀ g ∈ S, ¬ Disjoint (D.sides f) (D.sides g) →
      depth f ≤ depth g+1 ∧ depth g ≤ depth f+1)
    (hheavy : letI : NeZero u := ⟨hu.ne'⟩; ∀ (r : Fin u) (j : ℕ),
      let H := (S \ shiftRemoved u depth S r).filter fun f => band u depth r f = j
      2*S.card < 3*H.card → ∃ sep : D.DualSeparator H, sep.removed.card ≤ B) :
    ∃ sep : D.DualSeparator S, sep.removed.card ≤ S.card/u + B := by
  classical
  let _ : NeZero u := ⟨hu.ne'⟩
  obtain ⟨r,hr⟩ := exists_cheap_shift u hu depth S
  let Z := shiftRemoved u depth S r
  let P := S \ Z
  let lab := band u depth r
  have hZS : Z ⊆ S := filter_subset _ _
  have hPS : P ⊆ S := sdiff_subset
  have hadjband : ∀ f ∈ P, ∀ g ∈ P, lab f ≠ lab g → Disjoint (D.sides f) (D.sides g) := by
    intro f hf g hg hl
    by_contra hdis
    have ⟨h₁,h₂⟩ := hadj f (hPS hf) g (hPS hg) hdis
    have hnf : (depth f + r.val)%u ≠ 0 := by
      intro hz
      apply (mem_sdiff.mp hf).2
      exact mem_filter.mpr ⟨hPS hf,(shiftLabel_eq_iff depth f r).mpr hz⟩
    have hng : (depth g + r.val)%u ≠ 0 := by
      intro hz
      apply (mem_sdiff.mp hg).2
      exact mem_filter.mpr ⟨hPS hg,(shiftLabel_eq_iff depth g r).mpr hz⟩
    exact hl (quotient_eq_of_adjacent_nonzero_mod hu (by omega) (by omega) hnf hng)
  by_cases h : ∃ j, 2*S.card < 3*(P.filter fun f => lab f = j).card
  · obtain ⟨j,hj⟩ := h
    let H := P.filter fun f => lab f = j
    obtain ⟨extra,hextra⟩ := hheavy r j hj
    let Z' := Z ∪ extra.removed
    have hHS : H ⊆ S := (filter_subset _ _).trans hPS
    have hZS' : Z' ⊆ S := union_subset hZS (extra.removed_subset.trans hHS)
    let label : F → ℕ × ℕ := fun f => (lab f, if lab f = j then (extra.owner f).val+1 else 0)
    have hsurv : S \ Z' ⊆ P := by
      intro f hf
      have hh := mem_sdiff.mp hf
      exact mem_sdiff.mpr ⟨hh.1, fun hz => hh.2 (mem_union_left _ hz)⟩
    have hinner : ∀ f ∈ S \ Z', lab f = j → f ∈ H \ extra.removed := by
      intro f hf hfj
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hsurv hf,hfj⟩,
        fun hz => (mem_sdiff.mp hf).2 (mem_union_right _ hz)⟩
    have hsmall : ∀ p, 3*((S \ Z').filter fun f => label f = p).card ≤ 2*S.card := by
      intro p
      by_cases hp : p.1 = j
      · by_cases hne : ((S \ Z').filter fun f => label f = p).Nonempty
        · obtain ⟨f,hf⟩ := hne
          obtain ⟨hf1,hf2⟩ := mem_filter.mp hf
          have hfj : lab f = j := (congrArg Prod.fst hf2).trans hp
          have hsub : (S \ Z').filter (fun g => label g = p) ⊆
              (H \ extra.removed).filter (fun g => extra.owner g = extra.owner f) := by
            intro g hg
            obtain ⟨hg1,hg2⟩ := mem_filter.mp hg
            have hgj : lab g = j := (congrArg Prod.fst hg2).trans hp
            have heq := congrArg Prod.snd (hg2.trans hf2.symm)
            simp only [label,hgj,hfj,ite_true] at heq
            exact mem_filter.mpr ⟨hinner g hg1 hgj,Fin.ext (by omega)⟩
          exact (Nat.mul_le_mul_left 3 (card_le_card hsub)).trans
            ((extra.component_small (extra.owner f)).trans (Nat.mul_le_mul_left 2 (card_le_card hHS)))
        · simp [not_nonempty_iff_eq_empty.mp hne]
      · have hs : (S \ Z').filter (fun f => label f = p) ⊆ P.filter (fun f => lab f = p.1) := by
          intro f hf
          obtain ⟨hf1,hf2⟩ := mem_filter.mp hf
          exact mem_filter.mpr ⟨hsurv hf1,congrArg Prod.fst hf2⟩
        exact (Nat.mul_le_mul_left 3 (card_le_card hs)).trans (other_fiber_small hPS lab (Ne.symm hp) hj)
    have hsep : ∀ f ∈ S \ Z', ∀ g ∈ S \ Z', label f ≠ label g → Disjoint (D.sides f) (D.sides g) := by
      intro f hf g hg hn
      by_cases hh : lab f = lab g
      · by_cases hf' : lab f = j
        · have hg' : lab g = j := hh.symm.trans hf'
          apply extra.separated f (hinner f hf hf') g (hinner g hg hg')
          intro ho
          apply hn
          simp [label,hh,hg',ho]
        · exfalso
          apply hn
          have hg' : lab g ≠ j := fun he => hf' (hh.trans he)
          simp [label,hh,hg']
      · exact hadjband f (hsurv hf) g (hsurv hg) hh
    obtain ⟨sep,hsep⟩ := D.exists_separator_of_labels hZS' label hsmall hsep
    refine ⟨sep, ?_⟩
    rw [hsep]
    exact (card_union_le _ _).trans (Nat.add_le_add hr hextra)
  · push Not at h
    obtain ⟨sep,hsep⟩ := D.exists_separator_of_labels hZS lab h hadjband
    exact ⟨sep, hsep ▸ hr.trans (Nat.le_add_right _ _)⟩

end TriangleIncidence
end RandomThresholds.LocalGlobal

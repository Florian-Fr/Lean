import HananiTutteGenusThree.TrimPlan
import HananiTutteGenusThree.SuppressDegreeTwo

/-!
# Counting invariants and retained rotations for rotation-minor sequences

A rotation state records a vertex rotation `σ`, a dart reversal `α`, the number `e` of active
edges and the number `r` of inactive darts. We call a state *good* when the inactive darts are
exactly counted by the fixed points of the reversal and every dart is either inactive or one of
the two darts of an active edge. Every elementary minor step preserves goodness. This removes any
need to count the edges of the large graph explicitly.

We also record how symbolic deletion acts on the retained darts of a vertex.
-/

namespace HananiTutteGenusThree.RotationMinor

set_option linter.unusedSectionVars false
open Equiv Equiv.Perm

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A rotation state is good if its inactive darts are the fixed points of its reversal and the
remaining darts come in pairs, one pair for each active edge. -/
def RotationState.Good (P : RotationState D) : Prop :=
  P.r = Fintype.card {x // P.α x = x} ∧ 2 * P.e + P.r = Fintype.card D

/-- Removing a reversed pair from the reversal creates exactly two new fixed points. -/
theorem card_fixed_removeRev (α : Perm D) (a b : D) (hab : a ≠ b) (ha : α a = b)
    (hb : α b = a) :
    Fintype.card {x // removeRev α a b x = x} = Fintype.card {x // α x = x} + 2 := by
  have key : ∀ x, removeRev α a b x = x ↔ (x = a ∨ x = b ∨ α x = x) := by
    intro x
    simp only [removeRev, Perm.mul_apply]
    by_cases hxa : x = a
    · subst hxa
      rw [swap_apply_left, hb]
      simp
    by_cases hxb : x = b
    · subst hxb
      rw [swap_apply_right, ha]
      simp
    rw [swap_apply_of_ne_of_ne hxa hxb]
    simp [hxa, hxb]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight key), Fintype.card_subtype,
    Fintype.card_subtype]
  have hset : (Finset.univ.filter fun x => x = a ∨ x = b ∨ α x = x) =
      insert a (insert b (Finset.univ.filter fun x => α x = x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  have hb' : b ∉ Finset.univ.filter fun x => α x = x := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb]
    exact hab
  have ha' : a ∉ insert b (Finset.univ.filter fun x => α x = x) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, ha, not_or]
    exact ⟨hab, Ne.symm hab⟩
  rw [hset, Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb']

namespace RotationState

/-- A good state with a dart that is not fixed by the reversal has an active edge. -/
theorem Good.pos_e {P : RotationState D} (hP : P.Good) {x : D} (hx : P.α x ≠ x) :
    0 < P.e := by
  have h := Fintype.card_subtype_lt (p := fun y => P.α y = y) hx
  have h1 := hP.1
  have h2 := hP.2
  omega

theorem Good.delete {P : RotationState D} (hP : P.Good) {a b : D} (hab : a ≠ b)
    (ha : P.α a = b) (hb : P.α b = a) : (P.delete a b).Good := by
  have hpos := hP.pos_e (x := a) (by rw [ha]; exact Ne.symm hab)
  refine ⟨?_, ?_⟩
  · change P.r + 2 = Fintype.card {x // removeRev P.α a b x = x}
    rw [card_fixed_removeRev P.α a b hab ha hb, hP.1]
  · change 2 * (P.e - 1) + (P.r + 2) = Fintype.card D
    have := hP.2
    omega

theorem Good.contract {P : RotationState D} (hP : P.Good) {a b : D} (hab : a ≠ b)
    (ha : P.α a = b) (hb : P.α b = a) : (P.contract a b).Good := by
  have hpos := hP.pos_e (x := a) (by rw [ha]; exact Ne.symm hab)
  refine ⟨?_, ?_⟩
  · change P.r + 2 = Fintype.card {x // removeRev P.α a b x = x}
    rw [card_fixed_removeRev P.α a b hab ha hb, hP.1]
  · change 2 * (P.e - 1) + (P.r + 2) = Fintype.card D
    have := hP.2
    omega

/-- Every elementary minor step preserves goodness. -/
theorem Good.step {P Q : RotationState D} (hP : P.Good) (h : MinorStep P Q) : Q.Good := by
  cases h with
  | delete a b _ hab _ ha hb _ _ => exact hP.delete hab ha hb
  | leaf a b _ hab _ ha hb _ _ => exact hP.delete hab ha hb
  | contract a b _ hab _ ha hb _ => exact hP.contract hab ha hb

theorem Good.chain {P Q : RotationState D} (hP : P.Good)
    (h : Relation.ReflTransGen MinorStep P Q) : Q.Good := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact ih.step hs

/-- Symbolic deletion of disjoint reversal pairs preserves goodness. -/
theorem Good.deleteMany {P : RotationState D} (hP : P.Good) (L : List (D × D))
    (hd : L.Pairwise DisjointPairs)
    (hr : ∀ e ∈ L, e.1 ≠ e.2 ∧ P.α e.1 = e.2 ∧ P.α e.2 = e.1) :
    (RotationMinor.deleteMany P L).Good := by
  induction L generalizing P with
  | nil => exact hP
  | cons e L ih =>
    obtain ⟨haway, hd'⟩ := List.pairwise_cons.1 hd
    obtain ⟨hne, ha, hb⟩ := hr e List.mem_cons_self
    apply ih (hP.delete hne ha hb) hd'
    intro f hf
    obtain ⟨h1, h2⟩ := haway f hf
    obtain ⟨hfne, hfa, hfb⟩ := hr f (List.mem_cons_of_mem _ hf)
    exact ⟨hfne, (delete_rev_away P e h1).trans hfa, (delete_rev_away P e h2).trans hfb⟩

end RotationState

/-- A deleted dart is fixed by the reversal after the deletions. -/
theorem deleteMany_rev_deleted (P : RotationState D) (L : List (D × D))
    (hd : L.Pairwise DisjointPairs) (hr : ∀ e ∈ L, P.α e.1 = e.2 ∧ P.α e.2 = e.1)
    (x : D) (hx : ¬Protected L x) : (deleteMany P L).α x = x := by
  induction L generalizing P with
  | nil => exact False.elim (hx (by simp [Protected]))
  | cons e L ih =>
    obtain ⟨haway, hd'⟩ := List.pairwise_cons.1 hd
    change (deleteMany (P.delete e.1 e.2) L).α x = x
    by_cases hxe : Away x e
    · apply ih (P.delete e.1 e.2) hd'
      · intro f hf
        obtain ⟨h1, h2⟩ := haway f hf
        obtain ⟨hfa, hfb⟩ := hr f (List.mem_cons_of_mem _ hf)
        exact ⟨(delete_rev_away P e h1).trans hfa, (delete_rev_away P e h2).trans hfb⟩
      · intro h
        apply hx
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hxe
        · exact h f hf
    · have hxe' : x = e.1 ∨ x = e.2 := by unfold Away at hxe; tauto
      have hprot : Protected L x := by
        intro f hf
        obtain ⟨h1, h2⟩ := haway f hf
        rcases hxe' with h | h
        · exact ⟨h ▸ h1.1.symm, h ▸ h2.1.symm⟩
        · exact ⟨h ▸ h1.2.symm, h ▸ h2.2.symm⟩
      rw [deleteMany_rev _ _ hprot]
      obtain ⟨ha, hb⟩ := hr e List.mem_cons_self
      have hfix := removeRev_fixed P.α e.1 e.2 ha hb
      rcases hxe' with h | h
      · rw [h]; exact hfix.1
      · rw [h]; exact hfix.2

/-- If a retained dart is followed by a retained dart, deletion does not change this. -/
theorem deleteMany_apply_protected (P : RotationState D) (L : List (D × D)) {x : D}
    (hx : Protected L x) (hy : Protected L (P.σ x)) : (deleteMany P L).σ x = P.σ x :=
  deleted_segment_next P L hx hy [] rfl List.nodup_nil (by simp)

/-- The rotation image of a retained dart is retained. -/
theorem deleteMany_image_protected (P : RotationState D) (L : List (D × D))
    (hd : L.Pairwise DisjointPairs) (hne : ∀ e ∈ L, e.1 ≠ e.2) {y : D} (hy : Protected L y) :
    Protected L ((deleteMany P L).σ y) := by
  by_contra hn
  have hf := deleted_fixed P L hd hne _ hn
  have he : (deleteMany P L).σ y = y := (deleteMany P L).σ.injective hf
  apply hn
  rw [he]
  exact hy

/-- A vertex with exactly two retained darts becomes a two-cycle. -/
theorem deleteMany_pair (P : RotationState D) (L : List (D × D))
    (hd : L.Pairwise DisjointPairs) (hne : ∀ e ∈ L, e.1 ≠ e.2)
    {a b : D} (hab : a ≠ b) (ha : Protected L a) (hb : Protected L b)
    (hs : P.σ.SameCycle a b)
    (honly : ∀ x, Protected L x → P.σ.SameCycle a x → x = a ∨ x = b) :
    (deleteMany P L).σ a = b ∧ (deleteMany P L).σ b = a := by
  let Q := deleteMany P L
  have hsQ : Q.σ.SameCycle a b := (deleteMany_sameCycle P L ha hb).2 hs
  have h1 := deleteMany_image_protected P L hd hne ha
  have h2 := deleteMany_image_protected P L hd hne hb
  have hc1 : P.σ.SameCycle a (Q.σ a) :=
    (deleteMany_sameCycle P L ha h1).1 (sameCycle_apply_right.2 (SameCycle.refl _ _))
  have hc2 : P.σ.SameCycle a (Q.σ b) :=
    (deleteMany_sameCycle P L ha h2).1 (hsQ.trans (sameCycle_apply_right.2 (SameCycle.refl _ _)))
  refine ⟨?_, ?_⟩
  · rcases honly _ h1 hc1 with h | h
    · exact False.elim (hab (hsQ.eq_of_left h))
    · exact h
  · rcases honly _ h2 hc2 with h | h
    · exact h
    · exact False.elim (hab (hsQ.symm.eq_of_left h).symm)

/-- A retained dart whose rotation cycle has another retained dart is not isolated. -/
theorem deleteMany_not_fixed (P : RotationState D) (L : List (D × D))
    {a b : D} (hab : a ≠ b) (ha : Protected L a) (hb : Protected L b)
    (hs : P.σ.SameCycle a b) : (deleteMany P L).σ a ≠ a := by
  intro h
  exact hab (((deleteMany_sameCycle P L ha hb).2 hs).eq_of_left h)

end HananiTutteGenusThree.RotationMinor

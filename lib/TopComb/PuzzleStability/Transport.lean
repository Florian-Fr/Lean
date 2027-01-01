module

public import TopComb.PuzzleStability.Slide

/-!
# Transport of two vacancies

Keep a pair of sites fixed. On the complement, the two occupancy
bits of adjacent sites can always be exchanged. The motion also
works when the two fixed tiles have been interchanged.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.PuzzleStability

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop}

variable {a b x y z : α}

/-- Move occupancy between two sites in the presence of a distinguished pair. -/
def Transport (E : α → α → Prop) (n : ℕ) (a b x y : α) :=
  ∀ f : Fin n ↪ α, ∃ g, Slide E f g ∧ Slide E (flipAt a b f) (flipAt a b g) ∧
    ∀ u, Free g u ↔ Free f (swap x y u)

theorem Transport.refl (x : α) : Transport E n a b x x :=
  fun f => ⟨f,.refl _,.refl _,fun _ => by simp⟩

theorem Transport.symm (h : Transport E n a b x y) : Transport E n a b y x := by
  unfold Transport
  rw [swap_comm]
  exact h

theorem Transport.trans (p : Transport E n a b x y) (q : Transport E n a b y z) :
    Transport E n a b x z := by
  by_cases hh : x = z
  · subst z
    exact Transport.refl _
  by_cases hy : y = z
  · subst z
    exact p
  intro f
  obtain ⟨g,pg,sg,hg⟩ := p f
  obtain ⟨l,pl,sl,hl⟩ := q g
  obtain ⟨m,pm,sm,hm⟩ := p l
  refine ⟨m,(pg.trans pl).trans pm,(sg.trans sl).trans sm,fun u => ?_⟩
  rw [hm,hl,hg,triple hh hy]

theorem Transport.adjacent (e : E x y) (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) :
    Transport E n a b x y := by
  intro f
  by_cases h : Free f x ∨ Free f y
  · refine ⟨flipAt x y f,.step e h,?_,free_iff _ _ _⟩
    rw [← commute hx hy]
    exact .step e (by simpa only [free_iff,swap_apply_of_ne_of_ne hx.1 hx.2,
      swap_apply_of_ne_of_ne hy.1 hy.2] using h)
  refine ⟨f,.refl _,.refl _,fun u => ?_⟩
  obtain ⟨hn,hm⟩ := not_or.mp h
  by_cases hu : u = x
  · simp [hu,hn,hm]
  by_cases hv : u = y
  · simp [hv,hn,hm]
  rw [swap_apply_of_ne_of_ne hu hv]

theorem vacancy [Fintype α] (h : n + 2 ≤ Fintype.card α) (f : Fin n ↪ α) (u : α) :
    ∃ v, Free f v ∧ v ≠ u := by
  let S := Finset.univ.image f
  have hl : (insert u S).card < (Finset.univ : Finset α).card := by
    rw [card_univ]
    have hS : S.card ≤ n := card_image_le.trans_eq (by simp)
    exact lt_of_le_of_lt (card_insert_le _ _) (by omega)
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card hl
  refine ⟨v,fun i he => hv (mem_insert_of_mem ?_),fun he => hv (mem_insert.mpr (.inl he))⟩
  exact mem_image.mpr ⟨i,mem_univ _,he⟩

/-- The marked pair has no effect on transporting vacancies on the complement. -/
theorem two_vacancies [Fintype α] (h : n + 2 ≤ Fintype.card α)
    (f : Fin n ↪ α) (ha : ¬Free f a) (hb : ¬Free f b)
    (p : ∀ x y, x ≠ a ∧ x ≠ b → y ≠ a ∧ y ≠ b → Transport E n a b x y)
    (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) (hne : x ≠ y) :
    ∃ g, Slide E f g ∧ Slide E (flipAt a b f) (flipAt a b g) ∧ Free g x ∧ Free g y := by
  obtain ⟨u,hu,_⟩ := vacancy h f x
  have hm : u ≠ a ∧ u ≠ b := ⟨fun e => ha (e ▸ hu),fun e => hb (e ▸ hu)⟩
  obtain ⟨g,pg,sg,hg⟩ := p u x hm hx f
  obtain ⟨v,hv,hn⟩ := vacancy h g x
  have ht : v ≠ a ∧ v ≠ b := by
    apply (hg v).mp at hv
    constructor
    · rintro rfl
      rw [swap_apply_of_ne_of_ne hm.1.symm hx.1.symm] at hv
      exact ha hv
    rintro rfl
    rw [swap_apply_of_ne_of_ne hm.2.symm hx.2.symm] at hv
    exact hb hv
  obtain ⟨l,pl,sl,hl⟩ := p v y ht hy g
  refine ⟨l,pg.trans pl,sg.trans sl,?_,?_⟩
  · rw [hl,swap_apply_of_ne_of_ne hn.symm hne,hg,swap_apply_right]
    exact hu
  rw [hl,swap_apply_right]
  exact hv

end TopComb.PuzzleStability

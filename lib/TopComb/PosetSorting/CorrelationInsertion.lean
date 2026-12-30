module

public import TopComb.PosetSorting.CorrelationLowerBasic
public import TopComb.PosetSorting.Heights
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Inserting two minimal elements into linear extensions

Fix two distinct minimal elements `x`, `y` of a finite poset. In an extension of the remaining
poset, let `i` and `j` count the slots available for `x` and `y` separately. There are `i * j`
ways to choose a slot for each. In the `min i j` cases where the two slots coincide, either
element can come first. This gives the three sums in `card_linearExtensions_insertion`.
-/

@[expose] public section

open Finset

namespace TopComb.PosetSorting

variable {A B X : Type*}

namespace Insertion

variable [Fintype A] [Fintype B]

open Classical in
/-- The first position occupied by an element of `U`, or the slot at the end if `U` is empty. -/
noncomputable def first (s : A → A → Prop) (U : A → Prop) : ℕ :=
  (insert (Fintype.card A + 1) ((univ.filter U).image (position s))).min'
    (insert_nonempty _ _)

/-- A slot is available if it precedes the positions of every point in the subset. -/
theorem lt_first {s : A → A → Prop} {U : A → Prop} {d : ℕ} :
    d < first s U ↔ d ≤ Fintype.card A ∧ ∀ a, U a → d < position s a := by
  classical
  simp [first, lt_min'_iff, Nat.lt_succ_iff]

private theorem first_cases (s : A → A → Prop) (U : A → Prop) :
    first s U = Fintype.card A + 1 ∨ ∃ a, U a ∧ first s U = position s a := by
  classical
  have h : first s U ∈ insert (Fintype.card A + 1) ((univ.filter U).image (position s)) :=
    min'_mem _ _
  simpa only [mem_insert, mem_image, mem_filter_univ, eq_comm] using h

private theorem first_le (s : A → A → Prop) (U : A → Prop) :
    first s U ≤ Fintype.card A + 1 ∧ ∀ a, U a → first s U ≤ position s a := by
  classical
  exact ⟨min'_le _ _ (mem_insert_self ..), fun a ha => min'_le _ _
    (mem_insert_of_mem (mem_image_of_mem _ ((mem_filter_univ a).2 ha)))⟩

end Insertion

open Insertion

/-- The number of slots for inserting `x` into the order `s` of a subset of `X`, before every
element above `x` in `r`. Slots are indexed by the number of elements before them. -/
noncomputable def insertionLimit (r : X → X → Prop) (x : X) {p : X → Prop}
    [Fintype (Subtype p)] (s : Subtype p → Subtype p → Prop) : ℕ :=
  first s fun a => r x a

theorem insertionLimit_pos (r : X → X → Prop) (x : X) {p : X → Prop}
    [Fintype (Subtype p)] (s : Subtype p → Subtype p → Prop) [IsLinearOrder _ s] :
    0 < insertionLimit r x s :=
  lt_first.2 ⟨Nat.zero_le _, fun a _ => (mem_Icc.1 (position_mem_Icc (s := s) a)).1⟩

namespace Insertion

/-- The inclusion of a set `A` into `B` with exactly one missing element `x`. -/
structure Deletion (A B : Type*) where
  x : B
  keep : A → B
  inj : Function.Injective keep
  ne : ∀ a, keep a ≠ x
  hits : ∀ b, b ≠ x → ∃ a, keep a = b

/-- Inserting an element after the first `d` terms shifts every larger position by one. -/
def shift (d k : ℕ) : ℕ := k + if d < k then 1 else 0

private theorem shift_mono (d : ℕ) : StrictMono (shift d) := by
  intro i j h
  unfold shift
  split_ifs <;> omega

variable [Fintype A] [Fintype B] (D : Deletion A B)

def pull (t : B → B → Prop) : A → A → Prop := fun a b => t (D.keep a) (D.keep b)

noncomputable def slot (t : B → B → Prop) : ℕ := position t D.x - 1

include D in
private theorem card_eq : Fintype.card A + 1 = Fintype.card B := by
  classical
  have h : #(@univ A _) = #((univ : Finset B).erase D.x) := by
    refine card_bij (fun a _ => D.keep a) ?_ (fun _ _ _ _ h => D.inj h) ?_
    · intro a _
      exact mem_erase.2 ⟨D.ne a, mem_univ _⟩
    · intro b hb
      obtain ⟨a, rfl⟩ := D.hits b (mem_erase.1 hb).1
      exact ⟨a, mem_univ _, rfl⟩
  rw [← card_univ, h, card_erase_add_one (mem_univ _), card_univ]

theorem position_shift (t : B → B → Prop) [IsLinearOrder B t] (a : A) :
    position t (D.keep a) = shift (slot D t) (position (pull D t) a) := by
  classical
  have he : position (pull D t) a =
      #((univ.filter fun b => t b (D.keep a)).erase D.x) := by
    unfold position
    refine card_bij (fun c _ => D.keep c) ?_ (fun _ _ _ _ h => D.inj h) ?_
    · intro c hc
      refine mem_erase.2 ⟨D.ne c, ?_⟩
      rw [mem_filter_univ] at hc ⊢
      exact hc
    · intro b hb
      obtain ⟨hne, hb⟩ := mem_erase.1 hb
      obtain ⟨c, rfl⟩ := D.hits b hne
      refine ⟨c, ?_, rfl⟩
      rw [mem_filter_univ] at hb ⊢
      exact hb
  simp only [card_erase_eq_ite, mem_filter_univ] at he
  change position (pull D t) a = if t D.x (D.keep a) then position t (D.keep a) - 1
    else position t (D.keep a) at he
  unfold shift slot
  have hpos := (mem_Icc.1 (position_mem_Icc (s := t) D.x)).1
  by_cases hx : t D.x (D.keep a)
  · have := position_add_one_le hx (D.ne a).symm
    simp only [hx, ↓reduceIte] at he
    split <;> omega
  · have := position_add_one_le ((total_of t _ _).resolve_left hx) (D.ne a)
    simp only [hx, ↓reduceIte] at he
    split <;> omega

private theorem slot_le (t : B → B → Prop) [IsLinearOrder B t] :
    slot D t ≤ Fintype.card A := by
  have h := (mem_Icc.1 (position_mem_Icc (s := t) D.x)).2
  rw [← card_eq D] at h
  unfold slot
  omega

private theorem first_shift (t : B → B → Prop) [IsLinearOrder B t] (U : B → Prop) (hU : ¬ U D.x) :
    first t U = shift (slot D t) (first (pull D t) (U ∘ D.keep)) := by
  have hcard : shift (slot D t) (Fintype.card A + 1) = Fintype.card B + 1 := by
    have h := slot_le D t
    rw [← card_eq D]
    unfold shift
    split <;> omega
  apply le_antisymm
  · obtain h | ⟨a, ha, h⟩ := first_cases (pull D t) (U ∘ D.keep)
    · rw [h, hcard]
      exact (first_le t U).1
    · rw [h, ← position_shift]
      exact (first_le t U).2 _ ha
  · obtain h | ⟨b, hb, h⟩ := first_cases t U
    · rw [h, ← hcard]
      exact (shift_mono _).monotone (first_le _ _).1
    · obtain ⟨a, rfl⟩ := D.hits b (by rintro rfl; exact hU hb)
      rw [h, position_shift]
      exact (shift_mono _).monotone ((first_le _ _).2 a hb)

theorem restrict_mem {t r : B → B → Prop} (ht : t ∈ linearExtensions r) :
    pull D t ∈ linearExtensions (pull D r) ∧
      slot D t < first (pull D t) (fun a => r D.x (D.keep a)) := by
  obtain ⟨htlin, ht⟩ := mem_linearExtensions.1 ht
  refine ⟨mem_linearExtensions.2 ⟨D.inj.isLinearOrder_onFun t, fun _ _ h => ht _ _ h⟩,
    lt_first.2 ⟨slot_le D t, fun a ha => ?_⟩⟩
  have h := position_add_one_le (ht _ _ ha) (D.ne a).symm
  rw [position_shift] at h
  unfold shift slot at *
  split at h <;> omega

theorem restrict_inj (t u : B → B → Prop) [IsLinearOrder B t] [IsLinearOrder B u]
    (hp : pull D t = pull D u) (hd : slot D t = slot D u) : t = u := by
  apply eq_of_position_eq
  intro b
  by_cases hb : b = D.x
  · subst b
    have ht := (mem_Icc.1 (position_mem_Icc (s := t) D.x)).1
    have hu := (mem_Icc.1 (position_mem_Icc (s := u) D.x)).1
    unfold slot at hd
    omega
  · obtain ⟨a, rfl⟩ := D.hits b hb
    rw [position_shift D t, position_shift D u, hp, hd]

private theorem realize_positions (f : B → ℕ) (hf : Function.Injective f)
    (hb : ∀ b, 1 ≤ f b ∧ f b ≤ Fintype.card B) :
    ∃ t : B → B → Prop, IsLinearOrder B t ∧ ∀ b, position t b = f b := by
  let g (b : B) : Fin (Fintype.card B) := ⟨f b - 1, by have := hb b; omega⟩
  have hg : Function.Injective g := by
    intro a b h
    have h₁ := hb a
    have h₂ := hb b
    have h' : f a - 1 = f b - 1 := congrArg Fin.val h
    exact hf (by omega)
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨hg, (Fintype.card_fin _).symm⟩)
  refine ⟨ofEquiv e, inferInstance, fun b => ?_⟩
  rw [position_ofEquiv]
  exact Nat.sub_add_cancel (hb b).1

private theorem exists_insert (s : A → A → Prop) [IsLinearOrder A s] (d : ℕ)
    (hd : d ≤ Fintype.card A) :
    ∃ t : B → B → Prop, IsLinearOrder B t ∧ position t D.x = d + 1 ∧
      ∀ a, position t (D.keep a) = shift d (position s a) := by
  classical
  let f (b : B) : ℕ :=
    if h : b = D.x then d + 1 else shift d (position s (D.hits b h).choose)
  have fx : f D.x = d + 1 := by simp [f]
  have fk (a : A) : f (D.keep a) = shift d (position s a) := by
    unfold f
    split
    · exact (D.ne a ‹_›).elim
    · rename_i h
      rw [D.inj (D.hits _ h).choose_spec]
  have fn (a : A) : f (D.keep a) ≠ f D.x := by
    rw [fx, fk]
    unfold shift
    split <;> omega
  have hf : Function.Injective f := by
    intro a b h
    by_cases ha : a = D.x
    · by_cases hb : b = D.x
      · exact ha.trans hb.symm
      · obtain ⟨c, rfl⟩ := D.hits b hb
        exact (fn c (h.symm.trans (congrArg f ha))).elim
    obtain ⟨c, rfl⟩ := D.hits a ha
    by_cases hb : b = D.x
    · exact (fn c (h.trans (congrArg f hb))).elim
    obtain ⟨e, rfl⟩ := D.hits b hb
    rw [fk, fk] at h
    exact congrArg D.keep (position_injective s ((shift_mono _).injective h))
  have hb (b : B) : 1 ≤ f b ∧ f b ≤ Fintype.card B := by
    rw [← card_eq D]
    by_cases h : b = D.x
    · rw [h, fx]
      omega
    obtain ⟨a, rfl⟩ := D.hits b h
    rw [fk]
    have := mem_Icc.1 (position_mem_Icc (s := s) a)
    unfold shift
    split <;> omega
  obtain ⟨t, ht, he⟩ := realize_positions f hf hb
  exact ⟨t, ht, (he _).trans fx, fun a => (he _).trans (fk a)⟩

private theorem order_iff_position {t : B → B → Prop} [IsLinearOrder B t] (a b : B) :
    t a b ↔ position t a ≤ position t b := by
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl t
  rw [position_ofEquiv, position_ofEquiv, ofEquiv_apply]
  omega

theorem restrict_surj (r : B → B → Prop) (hx : ∀ b, r b D.x → b = D.x)
    {s : A → A → Prop} (hs : s ∈ linearExtensions (pull D r)) {d : ℕ}
    (hd : d < first s (fun a => r D.x (D.keep a))) :
    ∃ t ∈ linearExtensions r, pull D t = s ∧ slot D t = d := by
  obtain ⟨hslin, hs⟩ := mem_linearExtensions.1 hs
  obtain ⟨hle, hd⟩ := lt_first.1 hd
  obtain ⟨t, htlin, hxpos, hkpos⟩ := exists_insert D s d hle
  have hp : pull D t = s := by
    ext a b
    unfold pull
    rw [order_iff_position (t := t), hkpos, hkpos, (shift_mono d).le_iff_le,
      ← order_iff_position (t := s)]
  refine ⟨t, mem_linearExtensions.2 ⟨htlin, ?_⟩, hp, by simp [slot, hxpos]⟩
  intro a b hab
  by_cases hb : b = D.x
  · subst b
    rw [hx _ hab]
    exact refl_of t _
  obtain ⟨c, rfl⟩ := D.hits b hb
  by_cases ha : a = D.x
  · subst a
    rw [order_iff_position (t := t), hxpos, hkpos]
    have := hd c hab
    unfold shift
    split <;> omega
  obtain ⟨e, rfl⟩ := D.hits a ha
  change pull D t e c
  rw [hp]
  exact hs _ _ hab

/-- Removing a minimal element records the restricted extension and its insertion slot.
The first position of a point of `U` is determined by these two data whenever `x ∉ U`. -/
private theorem sum_insert (r : B → B → Prop) (hx : ∀ b, r b D.x → b = D.x)
    (U : B → Prop) (hU : ¬ U D.x) (g : ℕ → ℕ) :
    ∑ t ∈ linearExtensions r, g (first t U) =
      ∑ s ∈ linearExtensions (pull D r), ∑ d ∈ range (first s fun a => r D.x (D.keep a)),
        g (shift d (first s (U ∘ D.keep))) := by
  rw [sum_sigma']
  refine sum_bij (fun t _ => ⟨pull D t, slot D t⟩) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hs, hd⟩ := restrict_mem D ht
    exact mem_sigma.2 ⟨hs, mem_range.2 hd⟩
  · intro t ht u hu he
    have := (mem_linearExtensions.1 ht).1
    have := (mem_linearExtensions.1 hu).1
    exact restrict_inj D t u (congrArg Sigma.fst he)
      (congrArg (fun e : Σ _ : A → A → Prop, ℕ => e.snd) he)
  · rintro ⟨s, d⟩ h
    obtain ⟨hs, hd⟩ := mem_sigma.1 h
    obtain ⟨t, ht, hp, hd⟩ := restrict_surj D r hx hs (mem_range.1 hd)
    exact ⟨t, ht, by simp [hp, hd]⟩
  · intro t ht
    have := (mem_linearExtensions.1 ht).1
    exact congrArg g (first_shift D t U hU)

private theorem card_insert (r : B → B → Prop) (hx : ∀ b, r b D.x → b = D.x) :
    #(linearExtensions r) =
      ∑ s ∈ linearExtensions (pull D r), first s fun a => r D.x (D.keep a) := by
  simpa using sum_insert D r hx (fun _ => False) (by simp) (fun _ => 1)

private theorem sum_shift (i j : ℕ) : ∑ d ∈ range i, shift d j = i * j + min i j := by
  have h : {d ∈ range i | d < j} = range (min i j) := by
    ext
    simp [lt_min_iff]
  simp only [shift, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_boole, h,
    Nat.cast_id]

variable [Fintype X] [DecidableEq X] {x y : X}

private def one (y : X) : Deletion {a : X // a ∉ ({y} : Finset X)} X where
  x := y
  keep := Subtype.val
  inj := Subtype.val_injective
  ne a := by simpa using a.property
  hits b h := ⟨⟨b, by simpa using h⟩, rfl⟩

private def two (hxy : x ≠ y) :
    Deletion {a : X // a ∉ ({x, y} : Finset X)} {b : X // b ∉ ({y} : Finset X)} where
  x := ⟨x, by simpa using hxy⟩
  keep a := ⟨a, fun h => a.property (mem_insert_of_mem h)⟩
  inj _ _ h := Subtype.ext (congrArg (fun a : {b : X // b ∉ ({y} : Finset X)} => a.val) h)
  ne a h := a.property (mem_insert.2 (.inl (congrArg Subtype.val h)))
  hits b h := ⟨⟨b, fun hb => h (Subtype.ext ((mem_insert.1 hb).resolve_right b.property))⟩,
    rfl⟩

private theorem single_sum (r : X → X → Prop) (hxy : x ≠ y) (hx : ∀ a, r a x → a = x) :
    deletedCount r {y} = ∑ s ∈ linearExtensions (deleteSet r {x, y}), insertionLimit r x s :=
  card_insert (two hxy) (deleteSet r {y}) fun a ha => Subtype.ext (hx a ha)

private theorem double_sum (r : X → X → Prop) (hxy : x ≠ y)
    (hx : ∀ a, r a x → a = x) (hy : ∀ a, r a y → a = y) :
    #(linearExtensions r) = ∑ s ∈ linearExtensions (deleteSet r {x, y}),
      (insertionLimit r x s * insertionLimit r y s +
        min (insertionLimit r x s) (insertionLimit r y s)) := by
  refine (card_insert (one y) r hy).trans ?_
  have h := sum_insert (two hxy) (deleteSet r {y}) (fun a ha => Subtype.ext (hx a ha))
    (fun b => r y b) (fun h => hxy (hx y h).symm) id
  simp only [id_eq, sum_shift] at h
  exact h

end Insertion

/-- The three counts obtained by inserting either or both of two distinct minimal elements.
Each sum runs over the linear extensions after deleting both elements. -/
theorem card_linearExtensions_insertion [Fintype X] [DecidableEq X] (r : X → X → Prop)
    (x y : X) (hxy : x ≠ y) (hx : ∀ a, r a x → a = x) (hy : ∀ a, r a y → a = y) :
    deletedCount r {y} = (∑ s ∈ linearExtensions (deleteSet r {x, y}), insertionLimit r x s) ∧
    deletedCount r {x} = (∑ s ∈ linearExtensions (deleteSet r {x, y}), insertionLimit r y s) ∧
    #(linearExtensions r) = ∑ s ∈ linearExtensions (deleteSet r {x, y}),
      (insertionLimit r x s * insertionLimit r y s +
        min (insertionLimit r x s) (insertionLimit r y s)) := by
  refine ⟨single_sum r hxy hx, ?_, double_sum r hxy hx hy⟩
  refine (single_sum r hxy.symm hy).trans ?_
  exact congrArg (fun A => ∑ s ∈ linearExtensions (deleteSet r A), insertionLimit r y s)
    (Finset.pair_comm y x)

end TopComb.PosetSorting

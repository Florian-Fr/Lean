module

public import TopComb.PosetSorting.CrossProductRatios

/-!
# Moving a single label across a marked position

For a marked point `x` move the last incomparable label before `x` to just
after it, or perform the reverse operation in the dual order. The resulting
extension and the distance moved determine the input extension. The crossed
block consists of predecessors (respectively successors) of the mark.

These are the elementary moves in Lemmas 5.3, 6.1 and 6.2 of Chan, Pak and
Panova, *On the cross-product conjecture for the number of linear extensions*.
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting.CrossProduct

variable {X : Type*} [Fintype X] {r s t s' : X → X → Prop} {x u a : X} {d : ℕ}

/-- Slide the last incomparable label immediately past the mark `x`. -/
structure RightStep (r s t : X → X → Prop) (x : X) (d : ℕ) : Prop where
  hs : s ∈ linearExtensions r
  ht : t ∈ linearExtensions r
  pos : 0 < d
  bound : d ≤ downFactor r x
  witness : ∃ a, position s a + d = position s x ∧ ¬ r a x
  covered : ∀ {a}, position s x < position s a + d → position s a ≤ position s x → r a x
  ranks : ∀ a, position t a = slide (position s x - d) (position s x) (position s a)

namespace RightStep

variable (h : RightStep r s t x d)
include h

theorem before (ha : position s a + d < position s x) : position t a = position s a := by
  rw [h.ranks]
  unfold slide
  split_ifs <;> omega

theorem after (ha : position s x < position s a) : position t a = position s a := by
  rw [h.ranks]
  unfold slide
  split_ifs <;> omega

theorem displaced (ha : position s a + d = position s x) : position t a = position s x := by
  rw [h.ranks, slide, ite_eq_left (by omega)]

theorem not_rel (ha : position s a + d = position s x) : ¬ r a x := by
  obtain ⟨b, hb, hn⟩ := h.witness
  have := (mem_linearExtensions.1 h.hs).1
  rwa [position_injective s (show position s a = position s b by omega)]

theorem between (ha : position s x < position s a + d) (hb : position s a ≤ position s x) :
    position t a + 1 = position s a := by
  have := (mem_linearExtensions.1 h.hs).1
  have := (mem_Icc.1 (position_mem_Icc (s := s) a)).1
  rw [h.ranks]
  unfold slide
  split_ifs <;> omega

theorem move : position t x + 1 = position s x :=
  h.between (Nat.lt_add_of_pos_right h.pos) le_rfl

theorem uniq (h' : RightStep r s' t x d) : s = s' := by
  have := (mem_linearExtensions.1 h.hs).1
  have := (mem_linearExtensions.1 h'.hs).1
  have he := h.move.symm.trans h'.move
  apply eq_of_position_eq
  intro a
  have ha := (h.ranks a).symm.trans (h'.ranks a)
  rw [he] at ha
  exact slide_injective (Nat.sub_le _ _) ha

end RightStep

/-- Slide the first incomparable label after the mark `x` to just before it. -/
structure LeftStep (r s t : X → X → Prop) (x : X) (d : ℕ) : Prop where
  dual : RightStep (swap r) (swap s) (swap t) x d

namespace LeftStep

variable (h : LeftStep r s t x d)
include h

theorem hs : s ∈ linearExtensions r := swap_extension h.dual.hs
theorem ht : t ∈ linearExtensions r := swap_extension h.dual.ht
theorem pos : 0 < d := h.dual.pos
theorem bound : d ≤ downFactor (swap r) x := h.dual.bound

private theorem flip (a : X) : position s a + position (swap s) a = Fintype.card X + 1 := by
  have := (mem_linearExtensions.1 h.hs).1
  exact position_add_swap s a

private theorem flip' (a : X) : position t a + position (swap t) a = Fintype.card X + 1 := by
  have := (mem_linearExtensions.1 h.ht).1
  exact position_add_swap t a

theorem before (ha : position s a < position s x) : position t a = position s a := by
  have h₁ := h.flip a
  have h₂ := h.flip x
  have h₃ := h.flip' a
  have := h.dual.after (a := a) (by omega)
  omega

theorem after (ha : position s x + d < position s a) : position t a = position s a := by
  have h₁ := h.flip a
  have h₂ := h.flip x
  have h₃ := h.flip' a
  have := h.dual.before (a := a) (by omega)
  omega

theorem displaced (ha : position s x + d = position s a) : position t a = position s x := by
  have h₁ := h.flip a
  have h₂ := h.flip x
  have h₃ := h.flip' a
  have := h.dual.displaced (a := a) (by omega)
  omega

theorem not_rel (ha : position s x + d = position s a) : ¬ r x a := by
  have h₁ := h.flip a
  have h₂ := h.flip x
  exact h.dual.not_rel (a := a) (by omega)

theorem witness : ∃ a, position s x + d = position s a ∧ ¬ r x a := by
  obtain ⟨b, hb, hn⟩ := h.dual.witness
  have h₁ := h.flip b
  have h₂ := h.flip x
  exact ⟨b, by omega, hn⟩

theorem between (ha : position s x ≤ position s a) (hb : position s a < position s x + d) :
    position t a = position s a + 1 := by
  have h₁ := h.flip a
  have h₂ := h.flip x
  have h₃ := h.flip' a
  have := h.dual.between (a := a) (by omega) (by omega)
  omega

theorem covered (ha : position s x ≤ position s a) (hb : position s a < position s x + d) :
    r x a := by
  have h₁ := h.flip a
  have h₂ := h.flip x
  exact h.dual.covered (a := a) (by omega) (by omega)

theorem move : position t x = position s x + 1 :=
  h.between le_rfl (Nat.lt_add_of_pos_right h.pos)

theorem uniq (h' : LeftStep r s' t x d) : s = s' :=
  congrArg swap (h.dual.uniq h'.dual)

end LeftStep

variable [IsPartialOrder X r]

/-- A mark can advance in rank toward the beginning precisely when its rank
exceeds the number of its weak predecessors. -/
theorem rightStep_of_lt (hs : s ∈ linearExtensions r) (hx : position r x < position s x) :
    ∃ t d, RightStep r s t x d := by
  obtain ⟨u, hu, hn, hm⟩ := last_incomparable hs hx
  have hd := displacement_bound hs hu hn hm
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  have hi := (mem_Icc.1 (position_mem_Icc (s := s) u)).1
  have hle := (mem_Icc.1 (position_mem_Icc (s := s) x)).2
  obtain ⟨t, ht, he, ht'⟩ := realize_slide s hi hu hle
  refine ⟨t, position s x - position s u, hs, mem_linearExtensions.2 ⟨ht, ?_⟩,
    by omega, hd, ⟨u, by omega, hn⟩, fun {a} ha hb => hm a (by omega) hb, ?_⟩
  · intro a b hab
    apply ht'
    have hle' : position s a ≤ position s b := by
      by_cases h : a = b
      · exact le_of_eq (congrArg _ h)
      · exact Nat.le_of_succ_le (position_add_one_le (hsub _ _ hab) h)
    refine slide_le hu.le hle' fun ha hb hb' => ?_
    have h := position_injective s ha
    exact hn (trans_of r (h ▸ hab) (hm b hb hb'))
  · rw [show position s x - (position s x - position s u) = position s u by omega]
    exact he

/-- A witness before a mark bounds the distance of a rightward slide. -/
theorem rightStep_of_before (hs : s ∈ linearExtensions r)
    (hu : position s u < position s x) (hn : ¬ r u x) :
    ∃ t d, RightStep r s t x d ∧ d ≤ position s x - position s u := by
  classical
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  have hux : s u x := by
    rcases total_of s u x with h | h
    · exact h
    have hne : x ≠ u := by rintro rfl; exact lt_irrefl _ hu
    have := position_add_one_le h hne
    omega
  have h : position r x < position s x := by
    unfold position
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [mem_filter_univ] at hb ⊢
      exact hsub _ _ hb
    · intro he
      apply hn
      exact (mem_filter_univ u).1 (he ((mem_filter_univ u).2 hux))
  obtain ⟨t, d, ht⟩ := rightStep_of_lt hs h
  refine ⟨t, d, ht, ?_⟩
  by_contra! hd
  exact hn (ht.covered (by omega) hu.le)

/-- The dual rank criterion for a leftward slide. -/
theorem leftStep_of_lt (hs : s ∈ linearExtensions r) (hx : position (swap r) x < position (swap s) x) :
    ∃ t d, LeftStep r s t x d := by
  have : IsPartialOrder X (swap r) := partial_swap
  obtain ⟨t, d, ht⟩ := rightStep_of_lt (swap_extension hs) hx
  exact ⟨swap t, d, ⟨ht⟩⟩

/-- A witness after a mark bounds the distance of a leftward slide. -/
theorem leftStep_of_after (hs : s ∈ linearExtensions r)
    (hu : position s x < position s u) (hn : ¬ r x u) :
    ∃ t d, LeftStep r s t x d ∧ d ≤ position s u - position s x := by
  have : IsPartialOrder X (swap r) := partial_swap
  have := (mem_linearExtensions.1 hs).1
  have h₁ := position_add_swap s x
  have h₂ := position_add_swap s u
  obtain ⟨t, d, ht, hd⟩ := rightStep_of_before (swap_extension hs)
    (show position (swap s) u < position (swap s) x by omega) hn
  exact ⟨swap t, d, ⟨ht⟩, by omega⟩

end TopComb.PosetSorting.CrossProduct

module

public import TopComb.PosetSorting.CrossProductPositions
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Single-position ratio bounds

To move a marked element at rank `k` one place earlier, take the last point preceding it
that is incomparable with it and move that point just past the mark. The displaced point
crosses a block of predecessors incomparable with it. Its displacement suffices to recover
the original extension, giving the counting injection of Lemma 5.1.

## References

* S. H. Chan, I. Pak, G. Panova, *On the cross-product conjecture for the number of linear
  extensions*, arXiv:2306.09240, Lemma 5.1, Corollary 5.2 and equation (7.1).
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s : X → X → Prop} {x : X} {k : ℕ}

/-- The number of linear extensions assigning rank `k` to `x`. -/
noncomputable def positionCount (r : X → X → Prop) (x : X) (k : ℕ) : ℕ :=
  #{s ∈ linearExtensions r | position s x = k}

open Classical in
/-- The parameter `t(x)` of Section 4.1. Its dual is `downFactor (swap r) x`. -/
noncomputable def downFactor (r : X → X → Prop) (x : X) : ℕ :=
  max 1 ((univ.filter fun b => ¬ r x b ∧ ¬ r b x).sup fun b =>
    #{a | r a x ∧ ¬ r b a ∧ ¬ r a b})

theorem downFactor_le_position (r : X → X → Prop) [IsPartialOrder X r] (x : X) :
    downFactor r x ≤ position r x := by
  classical
  unfold downFactor position
  refine max_le (card_pos.2 ⟨x, ?_⟩) (Finset.sup_le fun b _ => card_le_card ?_)
  · rw [mem_filter_univ]
    exact refl_of r x
  · intro a ha
    rw [mem_filter_univ] at ha ⊢
    exact ha.1

/-- Counting by the rank in the dual order reverses the indices. -/
theorem positionCount_dual (r : X → X → Prop) (x : X) {k l : ℕ}
    (h : k + l = Fintype.card X + 1) : positionCount (swap r) x l = positionCount r x k := by
  unfold positionCount
  refine card_bij' (fun s _ => swap s) (fun s _ => swap s) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    intro s hs
    obtain ⟨hs, he⟩ := mem_filter.1 hs
    have := (mem_linearExtensions.1 hs).1
    have hpos := position_add_swap s x
    exact mem_filter.2 ⟨swap_extension hs, by omega⟩

namespace CrossProduct

/-- The permutation of ranks that takes the point at `i` to `k` and closes the gap. -/
def slide (i k j : ℕ) := if j = i then k else if i < j ∧ j ≤ k then j - 1 else j

theorem slide_injective {i k : ℕ} (h : i ≤ k) : Injective (slide i k) := by
  intro a b he
  unfold slide at he
  split_ifs at he <;> omega

theorem slide_le {i k a b : ℕ} (hi : i ≤ k) (h : a ≤ b)
    (hn : a = i → i < b → b ≤ k → False) : slide i k a ≤ slide i k b := by
  have hno : ¬ (a = i ∧ i < b ∧ b ≤ k) := fun h => hn h.1 h.2.1 h.2.2
  unfold slide
  split_ifs <;> omega

theorem realize_slide (s : X → X → Prop) [IsLinearOrder X s]
    {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) (hk : k ≤ Fintype.card X) :
    ∃ t : X → X → Prop, IsLinearOrder X t ∧
      (∀ a, position t a = slide i k (position s a)) ∧
      ∀ a b, slide i k (position s a) ≤ slide i k (position s b) → t a b := by
  let f (a : X) := slide i k (position s a)
  have hb (a : X) : 1 ≤ f a ∧ f a ≤ Fintype.card X := by
    have := mem_Icc.1 (position_mem_Icc (s := s) a)
    unfold f slide
    split_ifs <;> omega
  let g (a : X) : Fin (Fintype.card X) := ⟨f a - 1, by have := hb a; omega⟩
  have hg : Injective g := by
    intro a b he
    have h₁ := hb a
    have h₂ := hb b
    have h' : f a - 1 = f b - 1 := congrArg Fin.val he
    have he' : f a = f b := by omega
    exact position_injective s (slide_injective hik.le he')
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨hg, (Fintype.card_fin _).symm⟩)
  refine ⟨ofEquiv e, inferInstance, fun a => ?_, fun a b h => ?_⟩
  · rw [position_ofEquiv]
    exact Nat.sub_add_cancel (hb a).1
  · exact Nat.sub_le_sub_right h 1

variable [IsPartialOrder X r]

theorem last_incomparable (hs : s ∈ linearExtensions r)
    (hlt : position r x < position s x) :
    ∃ u, position s u < position s x ∧ ¬ r u x ∧
      ∀ b, position s u < position s b → position s b ≤ position s x → r b x := by
  classical
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  let T := univ.filter fun b => s b x ∧ ¬ r b x
  have hn : T.Nonempty := by
    by_contra h
    apply (not_le_of_gt hlt)
    unfold position
    apply card_le_card
    intro b hb
    rw [mem_filter_univ] at hb ⊢
    exact Classical.byContradiction fun h' => h ⟨b, (mem_filter_univ b).2 ⟨hb, h'⟩⟩
  obtain ⟨u, hu, hmax⟩ := T.exists_max_image (position s) hn
  obtain ⟨hsu, hru⟩ := (mem_filter_univ u).1 hu
  have hne : u ≠ x := by rintro rfl; exact hru (refl_of r _)
  refine ⟨u, position_add_one_le hsu hne, hru, fun b hb hb' => ?_⟩
  by_contra h
  have hbx : s b x := by
    rcases total_of s b x with h' | h'
    · exact h'
    · have hne' : x ≠ b := by rintro rfl; exact h (refl_of r _)
      have := position_add_one_le h' hne'
      omega
  exact (not_le_of_gt hb) (hmax b ((mem_filter_univ b).2 ⟨hbx, h⟩))

theorem displacement_bound (hs : s ∈ linearExtensions r) {u : X}
    (hu : position s u < position s x) (hn : ¬ r u x)
    (hm : ∀ b, position s u < position s b → position s b ≤ position s x → r b x) :
    position s x - position s u ≤ downFactor r x := by
  classical
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  have hux : s u x := by
    rcases total_of s u x with h | h
    · exact h
    have hne : x ≠ u := by rintro rfl; exact lt_irrefl _ hu
    have := position_add_one_le h hne
    omega
  have hxu : ¬ r x u := fun h => hn ((antisymm_of s hux (hsub _ _ h)).symm ▸ refl_of r x)
  let D := univ.filter fun b => s b x
  let E := univ.filter fun b => s b u
  have hsub' : E ⊆ D := by
    intro b hb
    simp only [D, E, mem_filter_univ] at hb ⊢
    exact trans_of s hb hux
  unfold downFactor
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Finset.le_sup (b := u) ?_)
  · change #D - #E ≤ #{a | r a x ∧ ¬ r u a ∧ ¬ r a u}
    rw [← card_sdiff_of_subset hsub']
    apply card_le_card
    intro a ha
    simp only [mem_sdiff, D, E, mem_filter_univ] at ha
    rw [mem_filter_univ]
    have h₁ : position s u < position s a :=
      position_add_one_le ((total_of s a u).resolve_left ha.2)
        (by rintro rfl; exact ha.2 (refl_of s _))
    have h₂ : position s a ≤ position s x := by
      by_cases h : a = x
      · exact le_of_eq (congrArg _ h)
      · exact Nat.le_of_succ_le (position_add_one_le ha.1 h)
    have hr := hm a h₁ h₂
    exact ⟨hr, fun h => hn (trans_of r h hr), fun h => ha.2 (hsub _ _ h)⟩
  · rw [mem_filter_univ]
    exact ⟨hxu, hn⟩

theorem slide_step (hx : position r x ≤ k) (hs : s ∈ linearExtensions r)
    (hk : position s x = k + 1) :
    ∃ p ∈ ({t ∈ linearExtensions r | position t x = k} ×ˢ Icc 1 (downFactor r x)),
      ∀ b, position p.1 b = slide (k + 1 - p.2) (k + 1) (position s b) := by
  obtain ⟨u, hu, hn, hm⟩ := last_incomparable hs (show position r x < position s x by omega)
  have hd := displacement_bound hs hu hn hm
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  have hi := (mem_Icc.1 (position_mem_Icc (s := s) u)).1
  have hle := (mem_Icc.1 (position_mem_Icc (s := s) x)).2
  obtain ⟨t, ht, he, ht'⟩ := realize_slide s hi hu hle
  refine ⟨(t, k + 1 - position s u), mem_product.2 ⟨mem_filter.2
    ⟨mem_linearExtensions.2 ⟨ht, ?_⟩, ?_⟩, mem_Icc.2 ?_⟩, ?_⟩
  · intro a b hab
    apply ht'
    have hle' : position s a ≤ position s b := by
      by_cases h : a = b
      · exact le_of_eq (congrArg _ h)
      · exact Nat.le_of_succ_le (position_add_one_le (hsub _ _ hab) h)
    refine slide_le hu.le hle' fun ha hb hb' => ?_
    have h := position_injective s ha
    exact hn (trans_of r (h ▸ hab) (hm b hb hb'))
  · change position t x = k
    rw [he]
    unfold slide
    split_ifs <;> omega
  · change 1 ≤ k + 1 - position s u ∧ k + 1 - position s u ≤ downFactor r x
    omega
  · intro b
    change position t b = slide (k + 1 - (k + 1 - position s u)) (k + 1) (position s b)
    rw [show k + 1 - (k + 1 - position s u) = position s u by omega, ← hk]
    exact he b

end CrossProduct

private theorem bounds_of_positionCount_pos (hp : 0 < positionCount r x k) :
    position r x ≤ k ∧ k ≤ Fintype.card X := by
  obtain ⟨s, hs⟩ := card_pos.1 hp
  obtain ⟨hs, hk⟩ := mem_filter.1 hs
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  rw [← hk]
  exact ⟨position_mono_rel hsub _, (mem_Icc.1 (position_mem_Icc (s := s) x)).2⟩

variable [IsPartialOrder X r]

open CrossProduct in
/-- Lemma 5.1, first bound, in cross-multiplied form. -/
theorem positionCount_le_prev_factor (hp : 0 < positionCount r x k) :
    positionCount r x (k + 1) ≤ positionCount r x k * downFactor r x := by
  classical
  have hx := (bounds_of_positionCount_pos hp).1
  let S := {s ∈ linearExtensions r | position s x = k + 1}
  let T := {t ∈ linearExtensions r | position t x = k} ×ˢ Icc 1 (downFactor r x)
  have hmap : ∀ s ∈ S, ∃ p ∈ T,
      ∀ b, position p.1 b = slide (k + 1 - p.2) (k + 1) (position s b) := by
    intro s hs
    exact slide_step hx (mem_filter.1 hs).1 (mem_filter.1 hs).2
  choose! f hf he using hmap
  have hinj : Set.InjOn f (S : Set (X → X → Prop)) := by
    intro s hs t ht h
    have := (mem_linearExtensions.1 (mem_filter.1 hs).1).1
    have := (mem_linearExtensions.1 (mem_filter.1 ht).1).1
    apply eq_of_position_eq
    intro a
    have h' := he s hs a
    rw [h, he t ht] at h'
    exact slide_injective (Nat.sub_le _ _) h'.symm
  have h : #S ≤ #T := card_le_card_of_injOn f hf hinj
  simpa only [positionCount, S, T, card_product, Nat.card_Icc, Nat.add_sub_cancel] using h

/-- Lemma 5.1, second bound, obtained by order reversal. -/
theorem positionCount_le_next_factor (hp : 0 < positionCount r x (k + 1)) :
    positionCount r x k ≤ positionCount r x (k + 1) * downFactor (swap r) x := by
  have hle := (bounds_of_positionCount_pos hp).2
  have : IsPartialOrder X (swap r) := partial_swap
  have h₁ := positionCount_dual r x (k := k + 1) (l := Fintype.card X - k) (by omega)
  have h₂ := positionCount_dual r x (k := k) (l := Fintype.card X - k + 1) (by omega)
  rw [← h₁] at hp
  rw [← h₁, ← h₂]
  exact positionCount_le_prev_factor hp

/-- Corollary 5.2, the bound using the number of positions before the mark. -/
theorem positionCount_le_prev (hp : 0 < positionCount r x k) :
    positionCount r x (k + 1) ≤ positionCount r x k * k :=
  (positionCount_le_prev_factor hp).trans
    (Nat.mul_le_mul_left _ ((downFactor_le_position r x).trans (bounds_of_positionCount_pos hp).1))

/-- Corollary 5.2, the bound using the number of positions after the mark. -/
theorem positionCount_le_next (hp : 0 < positionCount r x (k + 1)) :
    positionCount r x k ≤ positionCount r x (k + 1) * (Fintype.card X - k) := by
  have hle := (bounds_of_positionCount_pos hp).2
  have : IsPartialOrder X (swap r) := partial_swap
  have h := positionCount_dual r x (k := k + 1) (l := Fintype.card X - k) (by omega)
  have hd := (bounds_of_positionCount_pos (show 0 < positionCount (swap r) x (Fintype.card X - k)
    by rwa [h])).1
  exact (positionCount_le_next_factor hp).trans
    (Nat.mul_le_mul_left _ ((downFactor_le_position (swap r) x).trans hd))

/-- The Stanley ratio upper bound (7.1) whenever its denominator is nonzero. -/
theorem positionCount_sq_le (hp : 0 < positionCount r x (k - 1))
    (hn : 0 < positionCount r x (k + 1)) :
    positionCount r x k ^ 2 ≤ (k - 1) * (Fintype.card X - k) *
      (positionCount r x (k - 1) * positionCount r x (k + 1)) := by
  have hk : 1 ≤ k := by
    have h₁ := (bounds_of_positionCount_pos hp).1
    have h₂ : 1 ≤ downFactor r x := le_max_left _ _
    have h₃ := downFactor_le_position r x
    omega
  have h := positionCount_le_prev hp
  rw [Nat.sub_add_cancel hk] at h
  rw [sq, mul_comm ((k - 1) * _), mul_mul_mul_comm]
  exact Nat.mul_le_mul h (positionCount_le_next hn)

end TopComb.PosetSorting

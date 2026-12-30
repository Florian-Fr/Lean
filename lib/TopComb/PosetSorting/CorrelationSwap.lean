module

public import TopComb.PosetSorting.CorrelationRanks
import Mathlib.Logic.Equiv.Basic

/-!
# Symmetry of the first two minimal labels

Read the first two elements of a linear extension. If the second is minimal in the
original order, exchange the two. Otherwise leave the extension fixed and use its
first label twice. This involution reverses the pair of labels represented by
`rankAt s 1` and `nextMin r s`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] [Nonempty X] {r s : X → X → Prop} {A : Finset X}

/-- If the second point is not minimal, its only possible strict predecessor is the first
point. Thus a set containing the first point contains the second minimal label exactly
when it meets the principal ideal of the second point. -/
theorem nextMin_mem_iff [IsPartialOrder X r] (hn : 2 ≤ Fintype.card X)
    (hs : s ∈ linearExtensions r) (hfirst : rankAt s 1 ∈ A) :
    nextMin r s ∈ A ↔ ∃ a ∈ A, r a (rankAt s 2) := by
  unfold nextMin
  split
  · rename_i hm
    refine ⟨fun h => ⟨_, h, refl_of r _⟩, ?_⟩
    rintro ⟨a, ha, h⟩
    exact hm a h ▸ ha
  · rename_i hm
    obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
    unfold IsMin at hm
    push Not at hm
    obtain ⟨b, hb, hne⟩ := hm
    have h₂ := position_rankAt (s := s) (i := 2) (mem_Icc.2 ⟨by decide, hn⟩)
    have h₁ := (mem_Icc.1 (position_mem_Icc (s := s) b)).1
    have hlt := position_add_one_le (hsub _ _ hb) hne
    have he : rankAt s 1 = b := by
      rw [← show position s b = 1 by omega, rankAt_position]
    exact ⟨fun _ => ⟨b, he ▸ hfirst, hb⟩, fun _ => hfirst⟩

/-- For a set of minimal elements missed at rank one, the second minimal label hits
the set exactly when the second point does. -/
theorem nextMin_mem_iff_of_notMem (hA : ∀ a ∈ A, IsMin r a) (hfirst : rankAt s 1 ∉ A) :
    nextMin r s ∈ A ↔ rankAt s 2 ∈ A := by
  unfold nextMin
  split
  · rfl
  · rename_i h
    exact iff_of_false hfirst (fun ha => h (hA _ ha))

namespace FirstTwo

private def relabel (e : X ≃ X) (s : X → X → Prop) : X → X → Prop :=
  fun a b => s (e a) (e b)

omit [Nonempty X] in
private theorem position_relabel (e : X ≃ X) (s : X → X → Prop) (a : X) :
    position (relabel e s) a = position s (e a) := by
  unfold position
  refine card_bij (fun b _ => e b) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro b hb
    rw [mem_filter_univ] at hb ⊢
    exact hb
  · intro c hc
    obtain ⟨b, rfl⟩ := e.surjective c
    refine ⟨b, ?_, rfl⟩
    rw [mem_filter_univ] at hc ⊢
    exact hc

private def exchange (s : X → X → Prop) : X → X → Prop :=
  relabel (Equiv.swap (rankAt s 1) (rankAt s 2)) s

private theorem exchange_ranks (hn : 2 ≤ Fintype.card X) (s : X → X → Prop) [IsLinearOrder X s] :
    rankAt (exchange s) 1 = rankAt s 2 ∧ rankAt (exchange s) 2 = rankAt s 1 := by
  have : IsLinearOrder X (exchange s) :=
    (Equiv.swap (rankAt s 1) (rankAt s 2)).injective.isLinearOrder_onFun s
  have h₁ : 1 ∈ Icc 1 (Fintype.card X) := mem_Icc.2 ⟨le_rfl, by omega⟩
  have h₂ : 2 ∈ Icc 1 (Fintype.card X) := mem_Icc.2 ⟨by decide, hn⟩
  constructor
  · apply position_injective (exchange s)
    rw [position_rankAt h₁]
    unfold exchange
    rw [position_relabel, Equiv.swap_apply_right, position_rankAt h₁]
  · apply position_injective (exchange s)
    rw [position_rankAt h₂]
    unfold exchange
    rw [position_relabel, Equiv.swap_apply_left, position_rankAt h₂]

private theorem exchange_twice (hn : 2 ≤ Fintype.card X) (s : X → X → Prop)
    [IsLinearOrder X s] : exchange (exchange s) = s := by
  obtain ⟨h₁, h₂⟩ := exchange_ranks hn s
  unfold exchange at h₁ h₂ ⊢
  rw [h₁, h₂, Equiv.swap_comm (rankAt s 2)]
  funext a b
  simp only [relabel, Equiv.swap_apply_self]

private theorem exchange_mem [IsPartialOrder X r] (hn : 2 ≤ Fintype.card X)
    (hs : s ∈ linearExtensions r) (h₂ : IsMin r (rankAt s 2)) :
    exchange s ∈ linearExtensions r := by
  have h₁ := rankAt_one_min hs
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  let e := Equiv.swap (rankAt s 1) (rankAt s 2)
  refine mem_linearExtensions.2 ⟨e.injective.isLinearOrder_onFun s, ?_⟩
  intro a b hab
  change s (e a) (e b)
  by_cases h : a = b
  · rw [h]
    exact hsub _ _ (refl_of r _)
  have hb₁ : b ≠ rankAt s 1 := by rintro rfl; exact h (h₁ a hab)
  have hb₂ : b ≠ rankAt s 2 := by rintro rfl; exact h (h₂ a hab)
  have hb : 2 < position s b := by
    have hp := (mem_Icc.1 (position_mem_Icc (s := s) b)).1
    have he := rankAt_position (s := s) b
    have hne₁ : position s b ≠ 1 := fun h => hb₁ (by rw [h] at he; exact he.symm)
    have hne₂ : position s b ≠ 2 := fun h => hb₂ (by rw [h] at he; exact he.symm)
    omega
  have hsmall (c : X) (hc : position s c ≤ 2) : s c b := by
    rcases total_of s c b with h | h
    · exact h
    have hne : b ≠ c := by rintro rfl; omega
    have := position_add_one_le h hne
    omega
  unfold e
  rw [Equiv.swap_apply_of_ne_of_ne hb₁ hb₂]
  by_cases ha₁ : a = rankAt s 1
  · rw [ha₁, Equiv.swap_apply_left]
    exact hsmall _ (position_rankAt (mem_Icc.2 ⟨by decide, hn⟩)).le
  by_cases ha₂ : a = rankAt s 2
  · rw [ha₂, Equiv.swap_apply_right]
    exact hsmall _ ((position_rankAt (mem_Icc.2 ⟨le_rfl, Fintype.card_pos⟩)).le.trans (by decide))
  rw [Equiv.swap_apply_of_ne_of_ne ha₁ ha₂]
  exact hsub _ _ hab

private def switch (r s : X → X → Prop) :=
  if IsMin r (rankAt s 2) then exchange s else s

private theorem switch_spec [IsPartialOrder X r] (hn : 2 ≤ Fintype.card X)
    (hs : s ∈ linearExtensions r) :
    switch r s ∈ linearExtensions r ∧ switch r (switch r s) = s ∧
      nextMin r (switch r s) = rankAt s 1 ∧ rankAt (switch r s) 1 = nextMin r s := by
  have := (mem_linearExtensions.1 hs).1
  by_cases h : IsMin r (rankAt s 2)
  · obtain ⟨h₁, h₂⟩ := exchange_ranks hn s
    have hm := rankAt_one_min hs
    simp only [switch, nextMin, h, ↓reduceIte, h₁, h₂, hm, exchange_twice hn s,
      and_self, and_true]
    exact exchange_mem hn hs h
  · simp only [switch, nextMin, h, ↓reduceIte, and_self, and_true]
    exact hs

end FirstTwo

open FirstTwo in
/-- Under the uniform distribution on extensions the pair of minimal labels is symmetric. -/
theorem sum_nextMin_swap (r : X → X → Prop) [IsPartialOrder X r] (hn : 2 ≤ Fintype.card X)
    (f : X → X → ℝ) :
    ∑ s ∈ linearExtensions r, f (rankAt s 1) (nextMin r s) =
      ∑ s ∈ linearExtensions r, f (nextMin r s) (rankAt s 1) := by
  refine sum_bij' (fun s _ => switch r s) (fun s _ => switch r s)
    (fun _ hs => (switch_spec hn hs).1) (fun _ hs => (switch_spec hn hs).1)
    (fun _ hs => (switch_spec hn hs).2.1) (fun _ hs => (switch_spec hn hs).2.1) ?_
  intro s hs
  obtain ⟨_, _, h₁, h₂⟩ := switch_spec hn hs
  rw [h₁, h₂]

end TopComb.PosetSorting

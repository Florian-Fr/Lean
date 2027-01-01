module

public import TopComb.MarkedPuzzle.Allowed

/-!
# Transporting vacancies through a permitted region

Ignoring the labels allows the vacancy indicators of any two
sites joined by a path to be exchanged.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop} {S T : Set α}
    {f g : Fin n ↪ α} {a b c x : α}

/-- Exchange two vacancy indicators by legal moves. -/
def Transfer (E : α → α → Prop) (n : ℕ) (a b : α) :=
  ∀ f : Fin n ↪ α, ∃ g, Slide E f g ∧ ∀ z, Free g z ↔ Free f (swap a b z)

theorem Transfer.refl (x : α) : Transfer E n x x :=
  fun f => ⟨f,.refl _,by simp⟩

theorem Transfer.symm (h : Transfer E n a b) : Transfer E n b a := by
  unfold Transfer
  rw [swap_comm]
  exact h

theorem Transfer.trans (p : Transfer E n a b) (q : Transfer E n b c) : Transfer E n a c := by
  by_cases h : a = c
  · subst c
    exact .refl _
  by_cases hb : b = c
  · subst c
    exact p
  intro f
  obtain ⟨g,pg,hg⟩ := p f
  obtain ⟨l,pl,hl⟩ := q g
  obtain ⟨m,pm,hm⟩ := p l
  refine ⟨m,(pg.trans pl).trans pm,fun u => ?_⟩
  rw [hm,hl,hg,triple h hb]

theorem Transfer.adjacent (e : E a b) : Transfer E n a b := by
  intro f
  by_cases h : Free f a ∨ Free f b
  · exact ⟨flipAt a b f,.step e h,free_iff _ _ _⟩
  refine ⟨f,.refl _,fun u => ?_⟩
  obtain ⟨hn,hm⟩ := not_or.mp h
  by_cases hu : u = a
  · simp [hu,hn,hm]
  by_cases hv : u = b
  · simp [hv,hn,hm]
  rw [swap_apply_of_ne_of_ne hu hv]

theorem transfer_equiv : Equivalence (Transfer E n) :=
  ⟨Transfer.refl,fun h => h.symm,fun h k => h.trans k⟩

/-- Within the region any two vacancy indicators may be exchanged. -/
def Linked (E : α → α → Prop) (n : ℕ) (S : Set α) :=
  ∀ a ∈ S, ∀ b ∈ S, Transfer (Within E S) n a b

theorem Linked.empty [Fintype α] (h : Linked E n S) (hn : n+2 ≤ Fintype.card α)
    (hf : Covered S f) (hx : x ∈ S) :
    ∃ g, Slide (Within E S) f g ∧ Free g x := by
  obtain ⟨u,hu,_⟩ := vacancy hn f x
  obtain ⟨g,hg,he⟩ := h u (hf _ hu) x hx f
  exact ⟨g,hg,(he _).mpr (by rw [swap_apply_right]; exact hu)⟩

theorem Linked.fill (h : Linked E n S) (hx : x ∈ S) {i : Fin n} (hi : f i ∈ S) :
    ∃ g, Slide (Within E S) f g ∧ ¬Free g x := by
  obtain ⟨g,hg,he⟩ := h x hx (f i) hi f
  refine ⟨g,hg,fun e => ?_⟩
  have hc := (he _).mp e
  rw [swap_apply_left] at hc
  exact hc i rfl

end TopComb.MarkedPuzzle

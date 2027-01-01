module

public import TopComb.MarkedPuzzle.Lift

/-!
# Lifting connectivity from a subboard

If the exterior is filled, the two vacancies required for a
permutation lie in the smaller board.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop} {S T : Set α}
    {f g : Fin n ↪ α} {a b c x : α}

open scoped Classical

variable {β : Type} (e : β ↪ α) (f : Fin n ↪ α)

variable [Fintype α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem room (hn : n+2 ≤ Fintype.card α) (hf : Covered (Set.range e) f)
    (u : Fin (count e f) ↪ β) (he : frame e f u = f) :
    count e f + 2 ≤ Fintype.card β := by
  have hp : 0 < Fintype.card α := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
  obtain ⟨a,ha,_⟩ := vacancy hn f x
  obtain ⟨b,hb,hba⟩ := vacancy hn f a
  obtain ⟨v,rfl⟩ := hf a ha
  obtain ⟨z,rfl⟩ := hf b hb
  have hv := (frame_free e f u v).mp (he.symm ▸ ha)
  have hz := (frame_free e f u z).mp (he.symm ▸ hb)
  let L := Finset.univ.image u
  have hs (t) (ht : Free u t) : t ∉ L := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact ht i hi
  have hc := Finset.card_le_univ (insert z (insert v L))
  have hl : L.card = count e f := by
    unfold L
    rw [Finset.card_image_of_injective _ u.injective,
      Finset.card_univ,Fintype.card_fin]
  have h' : z ∉ insert v L :=
    fun h => (mem_insert.mp h).elim (fun h => hba (congrArg e h)) (hs z hz)
  rw [card_insert_of_notMem h',card_insert_of_notMem (hs v hv),hl] at hc
  exact hc

theorem inherit_flexible {G : β → β → Prop} (he : ∀ x y, G x y → E (e x) (e y))
    (hn : n+2 ≤ Fintype.card α)
    (h : ∀ k, k+2 ≤ Fintype.card β → ∀ u v : Fin k ↪ β, Slide G u v) :
    Flexible E n (Set.range e) := by
  intro f g hf hg
  obtain ⟨u,hu⟩ := frame_fixed e f (g := f) (fun _ _ => rfl) (fun _ h => h)
  obtain ⟨v,hv⟩ := frame_fixed e f hg (fun _ => hg.preserves hf)
  have hw := frame_slide e f he (h _ (room e f hn hf u hu) u v)
  rw [hu,hv] at hw
  exact hw

end TopComb.MarkedPuzzle

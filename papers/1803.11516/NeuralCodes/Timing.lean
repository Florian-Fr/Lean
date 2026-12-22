module

public import NeuralCodes.Wires

/-!
# An order for collapsing the gates of a satisfied formula

A true literal enables its disjunction. A first disjunction with both inputs false is postponed
until both literals have been released. The second disjunction of each satisfied clause can
therefore be collapsed before the final gate. Rank five is reserved for the variable complexes.
-/

@[expose] public section

namespace NeuralCodes.SAT

variable {m n : ℕ}

/-- The rank of a gate in the collapse order determined by an assignment. -/
def time (φ : Formula m n) (x : Fin m → Bool) : Gate m n → ℕ
  | .lit i b => if x i = b then 1 else 6
  | .orGate j f => if f then (if early φ x j then 2 else 7) else 3
  | .finish => 4

theorem time_pos (φ : Formula m n) (x : Fin m → Bool) (g : Gate m n) :
    0 < time φ x g := by
  cases g <;> simp only [time] <;> first | decide | split_ifs <;> decide

theorem not_keep_cut (φ : Formula m n) (x : Fin m → Bool) (g : Gate m n) :
    ¬ Keep φ x (cut φ x g) := by
  cases g <;> simp [cut, Keep]

variable {φ : Formula m n} {x : Fin m → Bool}

private theorem source_time (hx : ∀ j, ∃ k, x (φ j k).1 = (φ j k).2) (j : Fin n) (f : Bool) :
    time φ x (source φ j f (pick φ x j f)) < time φ x (.orGate j f) := by
  cases f
  · by_cases he : early φ x j
    · simp [source, pick, he, time]
    obtain ⟨k, hk⟩ := hx j
    have h₂ : x (φ j 2).1 = (φ j 2).2 := by
      simp [early] at he
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with h | h | h
      · exact (he.1 (h ▸ hk)).elim
      · exact (he.2 (h ▸ hk)).elim
      exact h ▸ hk
    simp [source, pick, he, reader, time, h₂]
  · by_cases h₀ : x (φ j 0).1 = (φ j 0).2
    · simp [source, pick, reader, time, early, h₀]
    by_cases h₁ : x (φ j 1).1 = (φ j 1).2 <;>
      simp [source, pick, reader, time, early, h₀, h₁]

/-- Every other gate on a chosen port occurs strictly earlier. -/
theorem time_cut (hx : ∀ j, ∃ k, x (φ j k).1 = (φ j k).2) {g g' : Gate m n}
    (hne : g ≠ g') (hu : Uses φ g' (cut φ x g)) : time φ x g' < time φ x g := by
  cases g with
  | lit i b => exact (hne (Eq.symm hu)).elim
  | orGate j f =>
    rcases hu with h | h
    · exact (hne h.symm).elim
    rw [h]
    exact source_time hx j f
  | finish =>
    rcases hu with h | ⟨j, h⟩
    · exact (hne h.symm).elim
    rw [h]
    simp [time]

private theorem discarded {w : Wire m n} (hn : ¬ Keep φ x w) :
    (∃ i, w = .base i) ∨ ∃ g, w = cut φ x g := by
  cases w with
  | base i => exact Or.inl ⟨i, rfl⟩
  | sig i b => exact Or.inr ⟨.lit i b, rfl⟩
  | input j f b =>
    have hb : b = pick φ x j f := not_not.mp hn
    exact Or.inr ⟨.orGate j f, by rw [hb, cut]⟩
  | stop => exact Or.inr ⟨.finish, rfl⟩
  | _ => exact (hn trivial).elim

/-- Every uncut boundary wire belongs to the residual graph or to a later component. -/
theorem kept_or_later (hx : ∀ j, ∃ k, x (φ j k).1 = (φ j k).2) {g : Gate m n}
    {w : Wire m n} (hu : Uses φ g w) (hne : w ≠ cut φ x g) :
    Keep φ x w ∨ (∃ i, w = .base i ∧ time φ x g < 5) ∨
      ∃ g', time φ x g < time φ x g' ∧ Uses φ g' w := by
  by_cases hk : Keep φ x w
  · exact Or.inl hk
  rcases discarded hk with ⟨i, rfl⟩ | ⟨g', rfl⟩
  · have hg : g = .finish := hu
    exact Or.inr (Or.inl ⟨i, rfl, by simp [hg, time]⟩)
  · have hgg : g' ≠ g := fun h => hne (h ▸ rfl)
    exact Or.inr (Or.inr ⟨g', time_cut hx hgg hu, (cut_port φ x g').uses φ⟩)

end NeuralCodes.SAT

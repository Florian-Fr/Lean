module

public import NeuralCodes.WalkCounts
import NeuralCodes.CircuitSize

/-!
# Gate routes of uniform length

The block indexing preserves the unordered edge at each position. Thus the local
multiplicity conditions give the route properties for the concatenated walk.
-/

@[expose] public section

namespace NeuralCodes.SAT

variable {s : ℕ} [NeZero s]

theorem uniformWalk_edges (φ : Formula s s) (g : Gate s s) (e : Finset (Vertex s s)) :
    (∃ i, ({uniformWalk φ g i, uniformWalk φ g (i + 1)} : Finset _) = e) ↔
      ∃ w, Uses φ g w ∧ e = edge w := by
  rw [← slot_edges, ← (slotIndex (s := s)).exists_congr_right]
  simp only [uniformWalk_edge]

theorem uniformWalk_unique (φ : Formula s s) (g : Gate s s) (e : Finset (Vertex s s)) :
    (∃! i, ({uniformWalk φ g i, uniformWalk φ g (i + 1)} : Finset _) = e) ↔
      ∃ w, Port g w ∧ e = edge w := by
  rw [← slot_unique φ, ← (slotIndex (s := s)).existsUnique_congr_right]
  simp only [uniformWalk_edge]

/-- The same length and position layout works for all gates, independently of
the literals read by any one gate. -/
def uniformRoute (φ : Formula s s) (g : Gate s s) : Route φ g where
  len := 8 * s + 9
  walk := uniformWalk φ g
  size := by omega
  adj := by
    intro i he
    obtain ⟨w, -, hw⟩ := (uniformWalk_edges φ g _).mp ⟨i, rfl⟩
    have hc := edge_card w
    rw [← hw, he] at hc
    simp at hc
  edges := uniformWalk_edges φ g
  unique := uniformWalk_unique φ g
  bound := by
    rw [Nat.card_eq_fintype_card, card_wires]
    omega

@[simp]
theorem uniformRoute_len (φ : Formula s s) (g : Gate s s) :
    (uniformRoute φ g).len = 8 * s + 9 := rfl

theorem uniformRoute_slot (φ : Formula s s) (g : Gate s s) (t : Slot s) :
    (uniformRoute φ g).walk (slotIndex t) = slotVertex φ g t :=
  uniformWalk_slot φ g t

@[simp]
theorem uniformRoute_block (φ : Formula s s) (g : Gate s s) (j : Fin s) (r : Fin 8) :
    (uniformRoute φ g).walk (slotIndex (.inl (j, r))) = blockVertex φ g j r :=
  uniformRoute_slot φ g _

@[simp]
theorem uniformRoute_end (φ : Formula s s) (g : Gate s s) (r : Fin 9) :
    (uniformRoute φ g).walk (slotIndex (.inr r)) = endVertex g r :=
  uniformRoute_slot φ g _

end NeuralCodes.SAT

module

public import TopComb.Tverberg.Constraints.Partition
public import TopComb.Prescribable.Exact

@[expose] public section

/-! # Colored partitions under simplex face inclusions -/

noncomputable section

open Finset

namespace TopComb

variable {r d M N c : ℕ}

/-- Pulling a coloring back along an injection cannot increase a color class. -/
theorem color_class_card_comp_embedding_le (e : Fin (M + 1) ↪ Fin (N + 1))
    (col : Fin (N + 1) → Fin c) (t : Fin c) :
    (univ.filter fun v => col (e v) = t).card ≤
      (univ.filter fun v => col v = t).card := by
  classical
  rw [← card_map (f := e)]
  apply card_le_card
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩

/-- A rainbow face for a pulled-back coloring remains rainbow after inclusion. -/
theorem rainbow_map_of_comp_embedding (e : Fin (M + 1) ↪ Fin (N + 1))
    (col : Fin (N + 1) → Fin c) {σ : Finset (Fin (M + 1))}
    (h : Set.InjOn (col ∘ e) (σ : Set (Fin (M + 1)))) :
    Set.InjOn col (σ.map e : Set (Fin (N + 1))) := by
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
  exact congrArg e (h ha' hb' hab)

/-- Include a Tverberg partition of a face in the ambient simplex. -/
theorem IsTvPartition.push (e : Fin (M + 1) ↪ Fin (N + 1))
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (M + 1))}
    (h : IsTvPartition (f ∘ pushVert e) σ) :
    IsTvPartition f (fun i => (σ i).map e) := by
  refine ⟨fun i => (h.1 i).map, fun i j hij => ?_, h.2.2.push e⟩
  rw [disjoint_map]
  exact h.2.1 i j hij

end TopComb

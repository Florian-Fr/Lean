module

public import TopComb.TopologicalPach.Pach

/-! # Counting transversals for the topological overlap theorem, arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset Expansion SetChain
open scoped Classical

variable {d n : ℕ} [NeZero n]

theorem facets_nonempty (d n : ℕ) [NeZero n] :
    (facesFin (multipartite (Fin (d+1)) (Fin n)) (d+1)).Nonempty := by
  let a : Fin (d+1) → Fin n := fun _ => 0
  exact ⟨transversal a, mem_facesFin.mpr ⟨(transversal_mem a).2, card_transversal a⟩⟩

private theorem exists_eq {s : Finset (Vert d n)} (hs : s ∈ complex d n) (hc : #s = d+1) :
    ∃ a, transversal a = s := by
  obtain ⟨a, ha⟩ := extends_to_transversal hs
  exact ⟨a, (eq_of_subset_of_card_le ha (by rw [card_transversal, hc])).symm⟩

theorem card_facets (d n : ℕ) [NeZero n] :
    #((univ : Finset (Finset (Vert d n))).filter fun s => s ∈ complex d n ∧ #s = d+1) =
      n^(d+1) := by
  have he : (univ : Finset (Finset (Vert d n))).filter
      (fun s => s ∈ complex d n ∧ #s = d+1) = univ.image transversal := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => exists_eq h.1 h.2, by
      rintro ⟨a, rfl⟩
      exact ⟨transversal_mem a, card_transversal a⟩⟩
  rw [he, card_image_of_injective _ transversal_injective]
  simp

theorem card_hit (f : (complex d n).Realization → Fin d → ℝ) (p : Fin d → ℝ) :
    #((univ : Finset (Finset (Vert d n))).filter fun s =>
      (s ∈ complex d n ∧ #s = d+1) ∧ ∃ x, x.val.support ⊆ s ∧ f x = p) = #(hit f p) := by
  rw [← card_image_of_injective (hit f p) transversal_injective]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, mem_image, hit]
  constructor
  · rintro ⟨⟨hs,hc⟩,h⟩
    obtain ⟨a,rfl⟩ := exists_eq hs hc
    exact ⟨a, h, rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨⟨transversal_mem a, card_transversal a⟩, h⟩

end TopComb.TopologicalPach

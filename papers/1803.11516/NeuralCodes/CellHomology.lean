module

public import TopComb.Simplicial.Homology.Bridge
public import TopComb.Connectivity.Polyhedron
import TopComb.Simplicial.Homology.BlockJoin

/-!
# Chains on the active vertices of a numbered complex

Restricting the vertex set to the labels that occur in faces preserves vanishing of
reduced integral homology. The inclusion is an order embedding, so it preserves the
orientations used in the alternating boundary.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb TopComb.SetChain

/-- Reduced integral homology vanishes in degree `k` on the vertex subtype exactly when
it vanishes on the same faces viewed as finite sets of natural numbers. -/
theorem hZero_active (K : PreAbstractSimplicialComplex ℕ) (k : ℕ) :
    HZero ℤ (cxFaces (PreCx.toCx K)) k ↔ HZero ℤ {s | s = ∅ ∨ s ∈ K} k := by
  classical
  let p := fun a : ℕ => ({a} : Finset ℕ) ∈ K
  let e := OrderEmbedding.subtype p
  let S := cxFaces (PreCx.toCx K)
  let T := {s : Finset ℕ | s = ∅ ∨ s ∈ K}
  have hf (n : ℕ) : Finset.map e.toEmbedding '' faces S n = faces T n := by
    ext t
    constructor
    · rintro ⟨s, ⟨hs, hn⟩, rfl⟩
      refine ⟨?_, (Finset.card_map _).trans hn⟩
      rcases hs with rfl | hs
      · exact Or.inl (Finset.map_empty _)
      · exact Or.inr hs
    · rintro ⟨rfl | ht, hn⟩
      · exact ⟨∅, ⟨Or.inl rfl, hn⟩, Finset.map_empty _⟩
      · have h : ∀ a ∈ t, p a := fun a ha =>
          (K.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 ha)
            (Finset.singleton_nonempty a)
        have he : (t.subtype p).map e.toEmbedding = t := Finset.subtype_map_of_mem h
        refine ⟨t.subtype p, ⟨Or.inr ?_, ?_⟩, he⟩
        · change (t.subtype p).map e.toEmbedding ∈ K
          rwa [he]
        · rw [← Finset.card_map e.toEmbedding, he, hn]
  have hs (n : ℕ) (z : Finset ℕ →₀ ℤ) :
      supp ℤ T n z ↔ ∃ x, supp ℤ S n x ∧ cmap ℤ e x = z := by
    unfold supp
    rw [← hf, ← Finsupp.lmapDomain_supported, Submodule.mem_map]
    rfl
  have hi : Function.Injective (cmap ℤ e) :=
    Finsupp.mapDomain_injective (Finset.map_injective _)
  constructor
  · intro h z hz hb
    obtain ⟨x, hx, rfl⟩ := (hs _ _).1 hz
    obtain ⟨y, hy, hyx⟩ := h x hx (hi (by rw [← bd_cmap, hb, map_zero]))
    exact ⟨cmap ℤ e y, (hs _ _).2 ⟨y, hy, rfl⟩, by rw [bd_cmap, hyx]⟩
  · intro h x hx hb
    obtain ⟨z, hz, hzx⟩ := h (cmap ℤ e x) ((hs _ _).2 ⟨x, hx, rfl⟩)
      (by rw [bd_cmap, hb, map_zero])
    obtain ⟨y, hy, rfl⟩ := (hs _ _).1 hz
    exact ⟨y, hy, hi (by rw [← bd_cmap, hzx])⟩

end NeuralCodes.Cells

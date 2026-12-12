module

public import TopComb.Embedding.Spaces

@[expose] public section

/-!
# Almost-embeddings and disjoint faces

The support formulation of almost-embedding is equivalent to separation of every pair of
points in vertex-disjoint faces, as in arXiv:2010.11996, Section 1.
-/

namespace TopComb.Embedding

/-- The support and face formulations of almost-embedding agree. -/
theorem mem_aemb_iff_disjoint_faces {N d : ℕ} (K : Cx N)
    (f : C(K.space, EuclideanSpace ℝ (Fin d))) : f ∈ AEmb K d ↔
    ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ →
      ∀ x y : K.space, x.val ∈ face σ → y.val ∈ face τ → f x ≠ f y := by
  constructor
  · intro h σ _ τ _ hστ x y hx hy
    exact h x y (hστ.mono hx.2 hy.2)
  · intro h x y hxy
    exact h (supp x.val) x.property.2.2 (supp y.val) y.property.2.2 hxy x y
      ⟨⟨x.property.1, x.property.2.1⟩, Finset.Subset.refl _⟩
      ⟨⟨y.property.1, y.property.2.1⟩, Finset.Subset.refl _⟩

end TopComb.Embedding

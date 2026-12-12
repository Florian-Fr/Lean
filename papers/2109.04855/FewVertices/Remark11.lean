module

public import FewVertices.SevenVertexEmbedding
public import FewVertices.SevenVertexObstruction

@[expose] public section

/-! # The seven-vertex example in Remark 11 -/

namespace FewVertices

/-- **Remark 11, edges.** The listed complex has all edges between distinct labels. -/
theorem remark11_completeGraph :
    ∀ i j : Fin 7, i ≠ j → {i,j} ∈ sevenVertexComplex.faces := by
  change ∀ i j : Fin 7, i ≠ j → ({i,j} : Finset (Fin 7)).Nonempty ∧
    ∃ t ∈ remark11Facets, ({i,j} : Finset (Fin 7)) ⊆ t
  decide +kernel

/-- **Remark 11.** The seven-vertex complex embeds into three-space, while no placement in
four-space makes all its tetrahedra strict supporting faces. -/
theorem remark11 :
    EmbedsIn sevenVertexComplex 3 ∧
      ∀ p : Fin 7 → Point 4,
        ¬ ∀ F ∈ remark11Facets, ∃ L : Point 4 →ₗ[ℝ] ℝ, ∃ b : ℝ,
          (∀ i ∈ F, L (p i)+b=0) ∧ ∀ i ∉ F, 0 < L (p i)+b :=
  ⟨remark11_embedsLinearly.embedsIn, remark11_not_strictly_supported⟩

end FewVertices

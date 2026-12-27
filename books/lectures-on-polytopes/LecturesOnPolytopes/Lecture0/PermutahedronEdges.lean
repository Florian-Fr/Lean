module

public import LecturesOnPolytopes.Lecture0.Permutahedra
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.PermutohedronEdges
public import TopComb.Polytopes.SimpleTightSystems

/-!
# Lecture 0: the edges of the permutahedron, simplicity

G. M. Ziegler, *Lectures on Polytopes*, Example 0.10, pp. 17–18, and Exercise 0.3.

The vertex `permutahedronVertex σ` of the permutahedron has the coordinates `σ i + 1`. The book
denotes it by the word that lists the coordinates in the order of their values, that is, by the
permutation `σ⁻¹`. The exchange of two adjacent letters of this word is the exchange of two
consecutive values of `σ`.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnPolytopes

/-- The edges of `permutahedron d` in terms of the edges of its translate `permutohedron d`. -/
theorem isEdge_permutahedron_iff {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    IsEdge (permutahedron d) (segment ℝ (permutahedronVertex σ) (permutahedronVertex τ)) ↔
      IsEdge (permutohedron d) (segment ℝ (permPoint σ) (permPoint τ)) := by
  have hseg : segment ℝ (permutahedronVertex σ) (permutahedronVertex τ) =
      translation 1 '' segment ℝ (permPoint σ) (permPoint τ) := by
    rw [image_segment, translation_permPoint, translation_permPoint]
  have hinj := translation_injective (1 : Fin d → ℝ)
  have hdim := affineDim_image_of_injective _ hinj (segment ℝ (permPoint σ) (permPoint τ))
  have hP := isPolytope_permutohedron d
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨?_, ⟨_, left_mem_segment ℝ _ _⟩, ?_⟩
    · rw [hseg, permutahedron_eq_image] at h1
      have h4 := isFace_inter_preimage hP _ h1
      rwa [preimage_image_eq _ hinj, inter_eq_right.2] at h4
      exact hP.convex.segment_subset (permPoint_mem σ) (permPoint_mem τ)
    · rw [← hdim, ← hseg]
      exact h3
  · rintro ⟨h1, -, h3⟩
    refine ⟨?_, ⟨_, left_mem_segment ℝ _ _⟩, ?_⟩
    · rw [hseg, permutahedron_eq_image]
      exact isFace_image_of_injective hP h1 _ hinj
    · rw [hseg, hdim]
      exact h3

/-- **Example 0.10, the edges of the permutahedron** (p. 17). Two vertices of the permutahedron are
joined by an edge if and only if the permutations differ by an adjacent transposition: one point
arises from the other by the exchange of two consecutive values, and for the words `σ⁻¹`, `τ⁻¹` this
is the exchange of two adjacent letters. -/
theorem example_0_10_edges {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    (IsEdge (permutahedron d) (segment ℝ (permutahedronVertex σ) (permutahedronVertex τ)) ↔
      ∃ i j : Fin d, (j : ℕ) = i + 1 ∧ τ = Equiv.swap i j * σ) ∧
    (IsEdge (permutahedron d) (segment ℝ (permutahedronVertex σ) (permutahedronVertex τ)) ↔
      ∃ i j : Fin d, (j : ℕ) = i + 1 ∧ τ⁻¹ = σ⁻¹ * Equiv.swap i j) := by
  have h := (isEdge_permutahedron_iff σ τ).trans (isEdge_segment_permPoint_iff σ τ)
  refine ⟨h, h.trans (exists₂_congr fun i j => and_congr_right fun _ => ?_)⟩
  rw [inv_eq_iff_eq_inv, mul_inv_rev, inv_inv, Equiv.swap_inv]

/-- **Example 0.10, the permutahedron is simple** (p. 17, Exercise 0.3). -/
theorem example_0_10_simple (d : ℕ) : IsSimple (permutahedron d) := by
  have hinj := translation_injective (1 : Fin d → ℝ)
  have hiso : AffinelyIsomorphic (permutohedron d) (permutahedron d) := by
    rw [permutahedron_eq_image]
    exact affinelyIsomorphic_image hinj.injOn
  obtain ⟨e⟩ := hiso.nonempty_orderIso (isPolytope_permutohedron d).convex
  exact (isSimple_iff_of_orderIso (isPolytope_permutohedron d) (isPolytope_permutahedron d) e).1
    (isSimple_permutohedron d)

/-- **The associahedron is simple** (p. 18). -/
theorem page_18_associahedron_simple {m : ℕ} (hm : 1 ≤ m) : IsSimple (associahedron m) :=
  isSimple_associahedron hm

end LecturesOnPolytopes

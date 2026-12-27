module

public import TopComb.Convex.SupportingParallelotope

/-!
# Chapter 13: A parallelotope around a convex body

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, bibliography, p. 321.
-/

public section

open MeasureTheory Set TopComb

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

/-- **The parallelotope algorithm** (p. 321). Let `K` be a compact convex set in `ℝ^n`, `n ≥ 1`,
with interior points. One can choose vectors `v_1, …, v_n ≠ 0` and points `p_i, q_i ∈ K` such that
`⟨v_i, x⟩` has its minimum on `K` at `p_i` and its maximum at `q_i`, and `v_i` is orthogonal to `q_j
- p_j` for all `j < i`. For all such choices the vectors `v_i` are linearly independent, so that the
`n` pairs of supporting hyperplanes bound a parallelotope `P`, and with the convex hull `Q` of the
`2n` contact points one has `Q ⊆ K ⊆ P` and `vol(P) ≤ n! vol(Q)`. -/
theorem page_321_parallelotope {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hi : (interior K).Nonempty) :
    (∃ v p q : Fin n → EuclideanSpace ℝ (Fin n), SupportingRun K v p q) ∧
    ∀ v p q : Fin n → EuclideanSpace ℝ (Fin n), SupportingRun K v p q →
      LinearIndependent ℝ v ∧
      convexHull ℝ (range p ∪ range q) ⊆ K ∧
      K ⊆ {x | ∀ i, ⟪v i, p i⟫ ≤ ⟪v i, x⟫ ∧ ⟪v i, x⟫ ≤ ⟪v i, q i⟫} ∧
      volume {x | ∀ i, ⟪v i, p i⟫ ≤ ⟪v i, x⟫ ∧ ⟪v i, x⟫ ≤ ⟪v i, q i⟫} ≤
        n.factorial * volume (convexHull ℝ (range p ∪ range q)) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨exists_supportingRun hKc (hi.mono interior_subset) (by simp), fun v p q h ↦
    ⟨h.linearIndependent hi, h.convexHull_subset hK, h.subset_parallelotope,
      h.volume_parallelotope_le hi (by simp)⟩⟩

end LecturesOnDiscreteGeometry

module

public import TopComb.OrientedMatroid.VectorConfigurations

/-!
# Chapter 6: Oriented matroids of sequences of vectors

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, p. 137.
-/

public section

open Set Module TopComb TopComb.OrientedMatroid TopComb.VectorConfiguration

namespace LecturesOnDiscreteGeometry

/-- **The oriented matroids of a sequence of vectors** (p. 137). Let `v` be a sequence of `n`
vectors that spans `ℝ^r`. The sign vectors of the values `(f(v_1), …, f(v_n))` of the linear
functions `f` are the covectors of an oriented matroid of rank `r`, and the sign vectors of the
linear dependences of `v` are the covectors of an oriented matroid of rank `n - r`. -/
theorem page_137_vector_configurations {n r : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin r))
    (hv : Submodule.span ℝ (range v) = ⊤) :
    (∃ M : OrientedMatroid (Fin n), M.rank = r ∧ M.covectors =
      {X | ∃ f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ, ∀ i, X i = SignType.sign (f (v i))}) ∧
    ∃ M : OrientedMatroid (Fin n), M.rank + r = n ∧ M.covectors =
      {X | ∃ c : Fin n → ℝ, ∑ i, c i • v i = 0 ∧ ∀ i, X i = SignType.sign (c i)} := by
  have h : (ofVectors ℝ v).rank = r := by
    rw [rank_ofVectors, hv, finrank_top, finrank_euclideanSpace_fin]
  refine ⟨⟨ofVectors ℝ v, h, ?_⟩, ⟨(ofVectors ℝ v).dual, ?_, ?_⟩⟩
  · ext X
    simp only [mem_covectors_ofVectors, mem_ofPred_eq, eq_comm]
  · have h1 := rank_add_rank_dual (ofVectors ℝ v)
    rw [h, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    omega
  · ext X
    simp only [covectors_dual, mem_vectors_ofVectors, mem_ofPred_eq, eq_comm]

end LecturesOnDiscreteGeometry

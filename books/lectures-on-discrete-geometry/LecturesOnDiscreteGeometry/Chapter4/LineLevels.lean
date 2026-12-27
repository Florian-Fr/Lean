module

public import TopComb.Arrangement.FaceCounts.FaceComponents
public import TopComb.Arrangement.Levels.LastCoordinate
public import TopComb.Arrangement.Levels.LevelSurface

/-!
# Chapter 4: Levels in arrangements of lines

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.7, p. 73.

The `n` lines are the zero sets of affine forms `f_i` on the plane. They are not vertical: the
linear part of `f_i` is not zero at the second unit vector `Vertical.up 1`. The set `faces f`
consists of the sign vectors of the faces, `faceSet f σ` is the face with the sign vector `σ`, and
`faceDim f σ` is its dimension; the edges are the faces of dimension `1`.
`level f (Vertical.up 1) x` is the number of the lines that lie strictly below `x`, and
`faceLevel f (Vertical.up 1) σ` is the common level of the points of a face.
-/

public section

open Finset Module TopComb TopComb.AffineArrangement

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **The level of a point** (p. 73) is the number of the lines `h` such that the point lies above
`h`. It is the same for all points of a cell and for all points of an edge. The level of an edge is
at least the level of an endpoint `x`, and it exceeds the level of `x` at most by the number of the
lines through `x`. -/
theorem page_73_level (f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hu : ∀ i, (f i).linear (Vertical.up 1) ≠ 0) :
    (∀ x, level f (Vertical.up 1) x = {i | Vertical.IsAbove x (hyperplane (f i))}.ncard) ∧
    (∀ σ, ∀ x ∈ faceSet f σ, level f (Vertical.up 1) x = faceLevel f (Vertical.up 1) σ) ∧
    ∀ σ ∈ faces f, ∀ x ∈ closure (faceSet f σ),
      level f (Vertical.up 1) x ≤ faceLevel f (Vertical.up 1) σ ∧
        faceLevel f (Vertical.up 1) σ ≤ level f (Vertical.up 1) x + #{i | f i x = 0} := by
  classical
  refine ⟨fun x => ?_, fun σ x hx => level_eq_of_mem_faceSet hx, fun σ hσ x hx => ?_⟩
  · rw [Vertical.level_eq_card hu, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  · rw [closure_faceSet_eq_closedFace hσ] at hx
    exact ⟨level_le_faceLevel hx, faceLevel_le hx⟩

/-- **The level `k`** (p. 73) of an arrangement of `n` nonvertical lines in general position,
`k < n`. Every vertical line meets the union of the closures of the edges of level `k` in exactly
one point. Two different edges of level `k` with a common endpoint lie on different lines, so the
level makes a turn at the endpoint. -/
theorem page_73_level_k (f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hf : IsGeneralPosition f) (hu : ∀ i, (f i).linear (Vertical.up 1) ≠ 0) {k : ℕ} (hk : k < n) :
    (∀ x, ∃! t : ℝ, x + t • Vertical.up 1 ∈
      ⋃ σ ∈ {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f (Vertical.up 1) σ = k},
        closure (faceSet f σ)) ∧
    ∀ σ ∈ {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f (Vertical.up 1) σ = k},
      ∀ τ ∈ {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f (Vertical.up 1) σ = k}, σ ≠ τ →
        (closure (faceSet f σ) ∩ closure (faceSet f τ)).Nonempty →
          ∀ i, ¬(faceSet f σ ⊆ hyperplane (f i) ∧ faceSet f τ ⊆ hyperplane (f i)) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hu' : AffineArrangement.IsNonvertical f (Vertical.up 1) := hu
  constructor
  · have h1 : (⋃ σ ∈ {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f (Vertical.up 1) σ = k},
        closure (faceSet f σ)) = levelSurface f (Vertical.up 1) k := by
      ext x
      rw [hf.mem_levelSurface_iff hu']
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, and_assoc, hd,
        Nat.reduceEqDiff]
      refine exists_congr fun σ => and_congr_right fun hσ => ?_
      rw [closure_faceSet_eq_closedFace hσ]
    rw [h1]
    exact hu'.existsUnique_mem_levelSurface (by rwa [Fintype.card_fin])
  · rintro σ ⟨hσ, hσ1, hσk⟩ τ ⟨hτ, hτ1, hτk⟩ hne ⟨x, hxσ, hxτ⟩ i ⟨h1, h2⟩
    rw [closure_faceSet_eq_closedFace hσ] at hxσ
    rw [closure_faceSet_eq_closedFace hτ] at hxτ
    -- each edge lies on exactly one line
    have key : ∀ σ ∈ faces f, faceDim f σ = 1 → faceSet f σ ⊆ hyperplane (f i) →
        ∀ j, σ j = 0 ↔ j = i := fun σ hσ h3 h4 j => by
      have h5 := hf.faceDim_add_card hσ
      obtain ⟨y, hy⟩ := hσ
      have hi : σ i = 0 := by
        rw [← hy, signVector_eq_zero_iff]
        exact mem_hyperplane.1 (h4 hy)
      obtain ⟨m, hm⟩ := card_eq_one.1 (show #{i | σ i = 0} = 1 by omega)
      have h6 : ∀ j, σ j = 0 ↔ j = m := fun j => by
        rw [← mem_singleton (a := m), ← hm, mem_filter_univ]
      rw [h6, (h6 i).1 hi]
    have h3 := key σ hσ hσ1 h1
    have h4 := key τ hτ hτ1 h2
    refine hne (hu'.facet_eq_of_common_ridge (x := x) ?_ h3 h4 hxσ hxτ (hσk.trans hτk.symm))
    -- the common point lies on a second line
    have hxi : i ∈ zeroIndices f x :=
      mem_zeroIndices.2 (eq_zero_of_mem_closedFace hxσ ((h3 i).2 rfl))
    refine le_antisymm ((hf.card_le mem_flat_zeroIndices).trans hd.le) ?_
    by_contra! h5
    have h6 : ∀ j, j ≠ i → f j x ≠ 0 := fun j hj h0 =>
      hj (card_le_one.1 (Nat.lt_succ_iff.1 h5) j (mem_zeroIndices.2 h0) i hxi)
    refine hne (funext fun j => ?_)
    by_cases hj : j = i
    · rw [(h3 j).2 hj, (h4 j).2 hj]
    · rw [← mem_closedFace_iff.1 hxσ j (h6 j hj), ← mem_closedFace_iff.1 hxτ j (h6 j hj)]

/-- **The number of edges of all levels** (p. 73). For `n` lines in general position the levels
`0, …, n - 1` have `n ^ 2` edges altogether. For arbitrary lines this number is at most `n ^ 2`. -/
theorem page_73_edges (f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    (IsGeneralPosition f → ∑ k ∈ range n,
      {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f (Vertical.up 1) σ = k}.ncard = n ^ 2) ∧
    ∑ k ∈ range n,
      {σ ∈ faces f | faceDim f σ = 1 ∧ faceLevel f (Vertical.up 1) σ = k}.ncard ≤ n ^ 2 := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  constructor
  · intro hf
    simpa only [Fintype.card_fin] using hf.sum_ncard_edges_level hd (Vertical.up 1)
  · simpa only [Fintype.card_fin] using sum_ncard_edges_level_le hd f (Vertical.up 1)

end LecturesOnDiscreteGeometry

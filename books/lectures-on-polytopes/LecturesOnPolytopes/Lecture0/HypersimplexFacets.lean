module

public import TopComb.Polytopes.Hypersimplices

/-!
# Lecture 0: vertices and facets of the hypersimplices

G. M. Ziegler, *Lectures on Polytopes*, Example 0.11, pp. 19–20.

`hypersimplex (Fin d) k` is the set of the vectors in `ℝ^d` with coordinates between `0` and `1` and
with coordinate sum `k`; the book writes `Δ_(d-1)(k)`. By
`LecturesOnPolytopes.example_0_11` it is the convex hull of the `0/1`-vectors with `k` ones.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

/-- **Example 0.11, dimension and vertices** (pp. 19–20). For `1 ≤ k ≤ d - 1` the hypersimplex is a
polytope of dimension `d - 1`. Its vertices are the `0/1`-vectors with `k` ones, and their number is
`binom d k`. -/
theorem example_0_11_vertices {d k : ℕ} (h1 : 1 ≤ k) (hk : k + 1 ≤ d) :
    IsPolytope (hypersimplex (Fin d) k) ∧ affineDim (hypersimplex (Fin d) k) = d - 1 ∧
      (hypersimplex (Fin d) k).extremePoints ℝ =
        {v : Fin d → ℝ | (∀ i, v i = 0 ∨ v i = 1) ∧ ∑ i, v i = k} ∧
      ((hypersimplex (Fin d) k).extremePoints ℝ).ncard = d.choose k := by
  have hd : k ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  have h := affineDim_hypersimplex (ι := Fin d) h1 (by rw [Fintype.card_fin]; omega)
  have h' := ncard_extremePoints_hypersimplex hd
  rw [Fintype.card_fin] at h h'
  refine ⟨isPolytope_hypersimplex hd, h, ?_, h'⟩
  rw [extremePoints_hypersimplex hd]
  exact Set.ext fun v => mem_image_setVec_iff

/-- **Example 0.11, facets** (p. 20). For `2 ≤ k ≤ d - 2` the hypersimplex has `2 d` facets, which
are given by the equations `x i = 0` and `x i = 1`. For `k = 1` and for `k = d - 1`, where `d ≥ 2`,
it has `d` facets. -/
theorem example_0_11_facets (d : ℕ) :
    (∀ k, 2 ≤ k → k + 2 ≤ d → {H | IsFacet (hypersimplex (Fin d) k) H} =
        range (fun i => {x ∈ hypersimplex (Fin d) k | x i = 0}) ∪
          range (fun i => {x ∈ hypersimplex (Fin d) k | x i = 1}) ∧
      {H | IsFacet (hypersimplex (Fin d) k) H}.ncard = 2 * d) ∧
    (2 ≤ d → {H | IsFacet (hypersimplex (Fin d) 1) H}.ncard = d ∧
      {H | IsFacet (hypersimplex (Fin d) (d - 1)) H}.ncard = d) := by
  refine ⟨fun k h2 hk => ?_, fun hd => ?_⟩
  · have hk' : k + 2 ≤ Fintype.card (Fin d) := by rwa [Fintype.card_fin]
    have h := ncard_facets_hypersimplex h2 hk'
    rw [Fintype.card_fin] at h
    exact ⟨facets_hypersimplex h2 hk', h⟩
  · have h1 := ncard_facets_hypersimplex_one (ι := Fin d) (by rwa [Fintype.card_fin])
    have h2 := ncard_facets_hypersimplex_sub_one (ι := Fin d) (by rwa [Fintype.card_fin])
    simp only [Fintype.card_fin] at h1 h2
    exact ⟨h1, h2⟩

/-- **Example 0.11, the octahedron** (p. 20). The hypersimplex `Δ_3(2)` in `ℝ^4` is combinatorially
equivalent to the octahedron, the convex hull of the vectors `±e_i` in `ℝ^3`, that is, the face
lattices are isomorphic; the two polytopes are even affinely isomorphic. -/
theorem example_0_11_octahedron :
    Nonempty (FaceLattice (hypersimplex (Fin 4) 2) ≃o FaceLattice (convexHull ℝ
      (range (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) ∪ range fun i => -Pi.single i 1))) ∧
    AffinelyIsomorphic (hypersimplex (Fin 4) 2) (convexHull ℝ
      (range (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) ∪ range fun i => -Pi.single i 1)) := by
  have h := affinelyIsomorphic_octahedron.symm (convex_convexHull ℝ _)
  exact ⟨h.nonempty_orderIso (isPolytope_hypersimplex (by simp)).convex, h⟩

end LecturesOnPolytopes

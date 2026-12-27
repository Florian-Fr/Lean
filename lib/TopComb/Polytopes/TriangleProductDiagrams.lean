module

public import TopComb.Polytopes.NeighborlyDiagrams
public import TopComb.Polytopes.ProductOfTriangles

/-!
# The Schlegel diagram of a product of two triangles

* `TopComb.Polytopes.affinelyIsomorphic_prism_of_isFacet_triangle_prod`: every facet of the product
  of two triangles is affinely isomorphic to a prism over a triangle.
* `TopComb.Polytopes.schlegelDiagram_triangle_prod`: **every Schlegel diagram of the product of two
  triangles is a decomposition of a triangular prism into five polytopes that are combinatorially
  triangular prisms.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 0.5 and Section 5.2.
-/

public section

open Set Convex TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {E E' W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : Set E} {Q : Set E'} {T : Set W}
  (hP : IsSimplex P) (hd : affineDim P = 2) (hQ : IsSimplex Q) (hd' : affineDim Q = 2)
  (hT : IsSimplex T) (hdT : affineDim T = 2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Simplices of the same positive dimension are affinely isomorphic. -/
private theorem affinelyIsomorphic_simplex (hP : IsSimplex P) (hQ : IsSimplex Q)
    (h : affineDim P = affineDim Q) (h0 : affineDim P ≠ 0) : AffinelyIsomorphic P Q := by
  have h1 : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact h0 affineDim_empty
  have h2 : Q.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact h0 (h.trans affineDim_empty)
  exact hP.affinelyIsomorphic hQ (by rw [faceRank_of_nonempty h1, faceRank_of_nonempty h2, h])

include hP hd hQ hd' hT hdT

/-- **The facets of the product of two triangles are triangular prisms.** -/
theorem affinelyIsomorphic_prism_of_isFacet_triangle_prod {K : Set (E × E')}
    (hK : IsFacet (P ×ˢ Q) K) : AffinelyIsomorphic K (Icc (0 : ℝ) 1 ×ˢ T) := by
  obtain ⟨z, hz⟩ := hK.2.1
  have hz := hK.1.subset hz
  have hI : IsPolytope (Icc (0 : ℝ) 1) := by
    rw [← segment_eq_Icc zero_le_one, ← convexHull_pair]
    exact ⟨{0, 1}, by simp⟩
  have hI1 : affineDim (Icc (0 : ℝ) 1) = 1 := by
    rw [← segment_eq_Icc zero_le_one]
    exact affineDim_segment zero_ne_one
  have hIs : IsSimplex (Icc (0 : ℝ) 1) := isSimplex_of_affineDim_le_one hI hI1.le
  rcases (isFacet_prod_iff hP.isPolytope hQ.isPolytope ⟨_, hz.1⟩ ⟨_, hz.2⟩).1 hK with
    ⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩
  · have h1 : affineDim H = 1 := by
      have := hH.2.2.2
      omega
    exact (affinelyIsomorphic_simplex (isSimplex_of_affineDim_le_one
      (hP.isPolytope.of_isFace hH.1) h1.le) hIs (by rw [h1, hI1]) (by omega)).prod
      (affinelyIsomorphic_simplex hQ hT (by omega) (by omega))
  · have h1 : affineDim H = 1 := by
      have := hH.2.2.2
      omega
    refine AffinelyIsomorphic.trans ?_ ((affinelyIsomorphic_simplex (isSimplex_of_affineDim_le_one
      (hQ.isPolytope.of_isFace hH.1) h1.le) hIs (by rw [h1, hI1]) (by omega)).prod
      (affinelyIsomorphic_simplex hP hT (by omega) (by omega)))
    exact affinelyIsomorphic_of_invOn (LinearMap.prod (LinearMap.snd ℝ E E')
        (LinearMap.fst ℝ E E')).toAffineMap (LinearMap.prod (LinearMap.snd ℝ E' E)
        (LinearMap.fst ℝ E' E)).toAffineMap (fun x hx => ⟨hx.2, hx.1⟩) (fun x hx => ⟨hx.2, hx.1⟩)
      (fun x _ => rfl) fun x _ => rfl

/-- **The Schlegel diagram of the product of two triangles** decomposes a triangular prism into five
polytopes of dimension three, each of which is combinatorially a triangular prism. -/
theorem schlegelDiagram_triangle_prod [FiniteDimensional ℝ W] (hPQ : IsPolytope (P ×ˢ Q))
    {K : Set (E × E')} (hK : IsFacet (P ×ˢ Q) K) {y : E × E'} (hy : IsBeyond (P ×ˢ Q) K y) :
    (schlegelDiagram hPQ hK hy).IsDiagram 3 ∧ ⋃₀ (schlegelDiagram hPQ hK hy).cells = K ∧
      AffinelyIsomorphic K (Icc (0 : ℝ) 1 ×ˢ T) ∧
      {C ∈ (schlegelDiagram hPQ hK hy).cells | affineDim C = 3}.ncard = 5 ∧
      ∀ C ∈ (schlegelDiagram hPQ hK hy).cells, affineDim C = 3 →
        Nonempty (FaceLattice C ≃o FaceLattice (Icc (0 : ℝ) 1 ×ˢ T)) := by
  obtain ⟨h4, -, h6⟩ := affineDim_triangle_prod hP hd hQ hd'
  have hD : (schlegelDiagram hPQ hK hy).IsDiagram 3 := isDiagram_schlegelDiagram hPQ hK hy h4
  let φ := schlegelLatticeIso hPQ hK hy
  refine ⟨hD, sUnion_cells_schlegelDiagram hPQ hK hy,
    affinelyIsomorphic_prism_of_isFacet_triangle_prod hP hd hQ hd' hT hdT hK, ?_,
    fun C hC hdC => ?_⟩
  · have := hD.ncard_cells_add_one_of_latticeIso hPQ (by omega) φ
    omega
  · have h1 : IsFacet (P ×ˢ Q) (φ (cellElement hC)).1 :=
      isFacet_latticeIso hPQ (by omega) φ (hD.isCoatom_ofFace_iff.2 ⟨hC, hdC⟩)
    obtain ⟨e⟩ := (affinelyIsomorphic_prism_of_isFacet_triangle_prod hP hd hQ hd' hT hdT
      h1).nonempty_orderIso (hPQ.of_isFace h1.1).convex
    exact ⟨(cellFaceIso hPQ φ hC).trans e⟩

end TopComb.Polytopes

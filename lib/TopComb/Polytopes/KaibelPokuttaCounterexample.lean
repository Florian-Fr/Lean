module

public import TopComb.Polytopes.IntegralZeroOnePolytopes
public import TopComb.Polytopes.KaibelPokuttaFacets

/-!
# A simplicial 0/1-polytope with `2 d` vertices that is not a crosspolytope

G. M. Ziegler asked whether every simplicial 0/1-polytope of dimension `d` with the largest possible
number `2 d` of vertices is a crosspolytope, or equivalently centrally symmetric. The polytope of
V. Kaibel and S. Pokutta with 14 vertices in dimension 7 gives a negative answer.

* `TopComb.Polytopes.KaibelPokutta.counterexample`: the convex hull of the 14 points `vertices`.
* `TopComb.Polytopes.KaibelPokutta.counterexample_spec`: **it is a simplicial polytope of dimension
  7 with 14 vertices, not centrally symmetric, and neither affinely nor combinatorially equivalent
  to the crosspolytope**.
* `TopComb.Polytopes.KaibelPokutta.exists_simplicial_zeroOne_not_crosspolytope`: the negative answer
  to the question.
* `TopComb.Polytopes.KaibelPokutta.antipode_mem_iff`: four vertices `v` have no opposite vertex.
* `TopComb.Polytopes.KaibelPokutta.graph_counterexample_adj`: two vertices are adjacent if and only
  if they are not opposite.
* `TopComb.Polytopes.KaibelPokutta.fVector_counterexample`,
  `TopComb.Polytopes.KaibelPokutta.hVector_counterexample`: the f-vector and the h-vector.
* `TopComb.Polytopes.KaibelPokutta.affinelyIsomorphic_crosspolytope_swap`: the exchange of one
  coordinate between two vertices gives a crosspolytope.

## References

* V. Kaibel, S. Pokutta, *A Counterexample to Ziegler's Cross-Polytope Conjecture for Simplicial
  0/1-Polytopes*, arXiv:2606.31640, Section 3.
* G. M. Ziegler, *Lectures on 0/1-polytopes*, in: Polytopes — Combinatorics and Computation, DMV
  Seminar 29, Birkhäuser, 2000, 1–41.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes.KaibelPokutta

/-- **The polytope of Kaibel and Pokutta**: the convex hull of the 14 points `vertices`. -/
def counterexample : Set (Fin 7 → ℝ) := convexHull ℝ (range (integralPoint vertices))

theorem vertices_zeroOne : ∀ i k, vertices i k = 0 ∨ vertices i k = 1 := by decide +kernel

theorem vertices_injective : Function.Injective vertices := by decide +kernel

/-- The list `facetList` passes the test. -/
theorem checkFacetList_vertices : checkFacetList vertices facetList = true := by decide +kernel

/-- **The facets of the polytope** are given by the 136 entries of `facetList`. -/
theorem isSimplicialFacetSystem_vertices :
    IsSimplicialFacetSystem (integralPoint vertices) (maskFamily 14 facetList) :=
  isSimplicialFacetSystem_of_check checkFacetList_vertices

private theorem finrank_pos : 1 ≤ Module.finrank ℝ (Fin 7 → ℝ) := by
  rw [Module.finrank_fin_fun]
  norm_num

theorem isZeroOnePolytope_counterexample : IsZeroOnePolytope counterexample :=
  isZeroOnePolytope_integral vertices_zeroOne

theorem isSimplicial_counterexample : IsSimplicial counterexample :=
  isSimplicialFacetSystem_vertices.isSimplicial finrank_pos

theorem affineDim_counterexample : affineDim counterexample = 7 :=
  (isSimplicialFacetSystem_vertices.affineDim_eq finrank_pos).trans (Module.finrank_fin_fun ℝ)

/-- The vertices are the 14 points. -/
theorem extremePoints_counterexample :
    counterexample.extremePoints ℝ = range (integralPoint vertices) :=
  extremePoints_integral vertices_zeroOne

theorem ncard_extremePoints_counterexample : (counterexample.extremePoints ℝ).ncard = 14 :=
  ncard_extremePoints_integral vertices_zeroOne vertices_injective

/-- **The polytope has 136 facets.** -/
theorem ncard_facets_counterexample : {F | IsFacet counterexample F}.ncard = 136 := by
  rw [counterexample, isSimplicialFacetSystem_vertices.ncard_facets finrank_pos,
    card_maskFamily (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- **The vertices without an opposite vertex**: for exactly the four vertices `v₁ = 0010110`,
`v₅ = 0111000`, `v₆ = 1100001`, `v₁₀ = 1001111`, with the indices `0`, `4`, `5`, `9`, the point
`1 - v` is not a vertex. Theorem 3.1 of arXiv:2606.31640. -/
theorem antipode_mem_iff (i : Fin 14) :
    1 - integralPoint vertices i ∈ counterexample.extremePoints ℝ ↔
      i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 9 := by
  rw [extremePoints_counterexample, antipode_mem_range_iff]
  revert i
  decide +kernel

/-- **The polytope is not combinatorially equivalent to the crosspolytope**, since a crosspolytope
of dimension 7 has 128 facets. -/
theorem isEmpty_orderIso_crosspolytope :
    IsEmpty (FaceLattice (crosspolytope 7) ≃o FaceLattice counterexample) := by
  refine ⟨fun e => ?_⟩
  have h := faceCount_eq_of_orderIso (isPolytope_crosspolytope 7)
    isZeroOnePolytope_counterexample.isPolytope e 6
  rw [faceCount_eq_ncard_isFacet (affineDim_crosspolytope 7),
    faceCount_eq_ncard_isFacet affineDim_counterexample, ncard_facets_counterexample,
    ncard_facets_crosspolytope (by norm_num)] at h
  norm_num at h

/-- **The counterexample**: the convex hull of the 14 points `vertices` is a simplicial 0/1-polytope
of dimension 7 with `14 = 2 * 7` vertices. It is not centrally symmetric, and it is neither affinely
isomorphic nor combinatorially equivalent to the crosspolytope. Theorem 3.1 of arXiv:2606.31640. -/
theorem counterexample_spec :
    IsZeroOnePolytope counterexample ∧ IsSimplicial counterexample ∧
      affineDim counterexample = 7 ∧ (counterexample.extremePoints ℝ).ncard = 2 * 7 ∧
      ¬IsCentrallySymmetric counterexample ∧
      ¬AffinelyIsomorphic (crosspolytope 7) counterexample ∧
      IsEmpty (FaceLattice (crosspolytope 7) ≃o FaceLattice counterexample) := by
  have h1 : ¬AffinelyIsomorphic (crosspolytope 7) counterexample := fun h =>
    (h.nonempty_orderIso (convex_crosspolytope 7)).elim isEmpty_orderIso_crosspolytope.false
  refine ⟨isZeroOnePolytope_counterexample, isSimplicial_counterexample, affineDim_counterexample,
    ncard_extremePoints_counterexample, fun h => ?_, h1, isEmpty_orderIso_crosspolytope⟩
  rw [isZeroOnePolytope_counterexample.isCentrallySymmetric_iff_antipode
    isSimplicial_counterexample affineDim_counterexample ncard_extremePoints_counterexample] at h
  exact ((antipode_mem_iff 0).1 (h _ (by
    rw [extremePoints_counterexample]
    exact ⟨0, rfl⟩))).1 rfl

/-- **The negative answer to the question of Ziegler**: there are a dimension `d` and a simplicial
0/1-polytope of dimension `d` in `ℝᵈ` with `2 d` vertices that is not centrally symmetric and not
affinely isomorphic to the crosspolytope. Question 1.1 and Theorem 3.1 of arXiv:2606.31640. -/
theorem exists_simplicial_zeroOne_not_crosspolytope :
    ∃ (d : ℕ) (P : Set (Fin d → ℝ)), IsZeroOnePolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      (P.extremePoints ℝ).ncard = 2 * d ∧ ¬IsCentrallySymmetric P ∧
      ¬AffinelyIsomorphic (crosspolytope d) P :=
  let ⟨h1, h2, h3, h4, h5, h6, _⟩ := counterexample_spec
  ⟨7, counterexample, h1, h2, h3, h4, h5, h6⟩

/-! ### Combinatorial data -/

/-- **The five pairs of opposite vertices.** Remark 3.3 of arXiv:2606.31640. -/
theorem vertices_eq_antipode_iff (i j : Fin 14) :
    integralPoint vertices j = 1 - integralPoint vertices i ↔
      (i, j) ∈ [(1, 8), (8, 1), (2, 13), (13, 2), (3, 11), (11, 3), (6, 10), (10, 6), (7, 12),
        (12, 7)] := by
  rw [integralPoint_eq_antipode_iff]
  revert i j
  decide +kernel

/-- **The graph of the polytope**: two different vertices are adjacent if and only if they are not
opposite. In particular exactly five pairs of vertices are not adjacent. Remark 3.3 of
arXiv:2606.31640. -/
theorem graph_counterexample_adj {u v : counterexample.extremePoints ℝ} :
    (graph counterexample).Adj u v ↔ u ≠ v ∧ (v : Fin 7 → ℝ) ≠ 1 - (u : Fin 7 → ℝ) := by
  obtain ⟨i, hi⟩ : (u : Fin 7 → ℝ) ∈ range (integralPoint vertices) :=
    extremePoints_counterexample ▸ u.2
  obtain ⟨j, hj⟩ : (v : Fin 7 → ℝ) ∈ range (integralPoint vertices) :=
    extremePoints_counterexample ▸ v.2
  refine (isSimplicialFacetSystem_vertices.graph_adj_iff (by rw [Module.finrank_fin_fun]; norm_num)
    hi.symm hj.symm).trans ?_
  rw [Ne, Ne, Ne, Subtype.ext_iff, ← hi, ← hj,
    (integralPoint_injective vertices_injective).eq_iff, integralPoint_eq_antipode_iff]
  refine and_congr_right fun hij => ?_
  have key : ∀ i j : Fin 14, i ≠ j →
      ((∃ r ∈ facetList, r.1.testBit i = true ∧ r.1.testBit j = true) ↔
        ¬∀ k, vertices j k = 1 - vertices i k) := by decide +kernel
  rw [← key i j hij]
  constructor
  · rintro ⟨W, hW, h1, h2⟩
    obtain ⟨r, hr, rfl⟩ := mem_maskFamily.1 hW
    exact ⟨r, hr, mem_maskSet.1 h1, mem_maskSet.1 h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨_, mem_maskFamily.2 ⟨r, hr, rfl⟩, mem_maskSet.2 h1, mem_maskSet.2 h2⟩

/-- The polytope has 86 edges. -/
theorem augFaceCount_counterexample : (boundaryComplex counterexample).augFaceCount 2 = 86 := by
  rw [counterexample, augFaceCount_eq_card (by norm_num) checkFacetList_vertices 1]
  decide +kernel

/-- **The f-vector** `(f_0, …, f_6)`. Remark 3.3 of arXiv:2606.31640. -/
theorem fVector_counterexample :
    (fun k : Fin 7 => fVector counterexample (k + 1)) = ![14, 86, 292, 590, 712, 476, 136] :=
  fVector_of_affineDim_eq_seven (t := 37) isZeroOnePolytope_counterexample.isPolytope
    isSimplicial_counterexample affineDim_counterexample ncard_extremePoints_counterexample
    augFaceCount_counterexample ncard_facets_counterexample

/-- **The h-vector** `(h_0, …, h_7)`. Remark 3.3 of arXiv:2606.31640. -/
theorem hVector_counterexample :
    (fun k : Fin 8 => (boundaryComplex counterexample).hNumber 7 k) =
      ![1, 7, 23, 37, 37, 23, 7, 1] :=
  hVector_of_affineDim_eq_seven (t := 37) isZeroOnePolytope_counterexample.isPolytope
    isSimplicial_counterexample affineDim_counterexample ncard_extremePoints_counterexample
    augFaceCount_counterexample ncard_facets_counterexample

/-! ### The exchange of one coordinate -/

/-- The exchange of the fourth coordinate between `v₅ = 0111000` and `v₆ = 1100001` gives
`0110000 = 1 - v₁₀` and `1101001 = 1 - v₁`. Remark 3.2 of arXiv:2606.31640. -/
theorem swapCoordinate_vertices :
    swapCoordinate vertices 4 5 3 4 = ![0, 1, 1, 0, 0, 0, 0] ∧
      swapCoordinate vertices 4 5 3 5 = ![1, 1, 0, 1, 0, 0, 1] ∧
      (∀ k, swapCoordinate vertices 4 5 3 4 k = 1 - vertices 9 k) ∧
      ∀ k, swapCoordinate vertices 4 5 3 5 k = 1 - vertices 0 k := by decide +kernel

/-- **The exchange of one coordinate between two vertices gives a crosspolytope**: after the
exchange of the fourth coordinate between `v₅` and `v₆` the convex hull of the 14 points is affinely
isomorphic to the crosspolytope of dimension 7. Remark 3.2 of arXiv:2606.31640. -/
theorem affinelyIsomorphic_crosspolytope_swap :
    AffinelyIsomorphic (crosspolytope 7)
      (convexHull ℝ (range (integralPoint (swapCoordinate vertices 4 5 3)))) :=
  affinelyIsomorphic_crosspolytope_integral (by decide +kernel) (by decide +kernel) rfl
    (affineDim_integral 0
      ![![0, 0, 0, 0, 1, 3, -2, 0, -3, 0, 0, -2, 4, -3],
        ![0, 0, 0, 0, 2, -1, -4, 0, 1, 0, 0, 3, 1, 1],
        ![0, 0, 0, 0, 4, -2, -1, 0, -5, 0, 0, -1, 2, 2],
        ![0, 0, 0, 0, 1, 3, -2, 0, -3, 0, 0, -2, -3, 4],
        ![0, 0, 0, 0, -2, 1, -3, 0, -1, 0, 0, 4, -1, -1],
        ![0, 0, 0, 0, -3, -2, -1, 0, 2, 0, 0, -1, 2, 2],
        ![0, 0, 0, 0, -5, -1, 3, 0, 1, 0, 0, 3, 1, 1]] (D := 7) (by norm_num)
      (by decide +kernel))
    (by decide +kernel) (by norm_num)

end TopComb.Polytopes.KaibelPokutta

module

public import TopComb.SubcomplexBounds.Complete

/-!
# Bounds for subcomplexes of triangulated spheres

A graph with `n ≥ 3` vertices in the plane has at most `3 n - 6` edges. In higher dimensions the
conjecture of B. Grünbaum, G. Kalai and K. S. Sarkaria is the bound `f_d(T) ≤ (d + 2) f_{d-1}(T)`
for a complex `T` of dimension `d` in a sphere of dimension `2 d`, where `f_i` is the number of
faces of dimension `i`. G. Kalai and K. S. Sarkaria proposed to derive it from the Lefschetz
property of triangulated spheres, by algebraic shifting. K. Adiprasito proved this property and gave
a direct derivation of the bound, in *Combinatorial Lefschetz theorems beyond positivity*,
arXiv:1812.10454. S. Papadakis and V. Petrotou gave another proof of the Lefschetz property, in
characteristic two (arXiv:2012.09815). The modules in this directory prove the bound from the
Lefschetz property in characteristic two, for subcomplexes of triangulated spheres, and of homology
spheres modulo two.

## Statements

* `TopComb.SubcomplexBounds.faceCount_le_of_homeomorph_sphere`: **the bound**
  `f_d(T) ≤ (d + 2) f_{d-1}(T)` for a subcomplex `T` of a triangulation of `S^{2d}`, `d ≥ 1`;
  `TopComb.SubcomplexBounds.faceCount_le_of_isGorensteinStar`: the same for complexes that are
  Gorenstein* over a field of characteristic two.
* `TopComb.SubcomplexBounds.faceCount_le_of_map_le`: the same for a complex `T` with an injective
  simplicial map to a triangulation of `S^{2d}`.
* `TopComb.SubcomplexBounds.faceCount_le_mul_choose_of_homeomorph_sphere`: the bound
  `f_d(T) ≤ (d + 2) binom n d` in terms of the number `n` of vertices.
* `TopComb.SubcomplexBounds.faceCount_one_le_three_mul`: the case `d = 1`, graphs in `S^2`.
* `TopComb.SubcomplexBounds.augFaceCount_succ_le_of_homeomorph_sphere`: the bound
  `f_e(T) ≤ (d + 2 - e) f_{e-1}(T)` for a subcomplex `T` of a triangulation of `S^d` and `d ≤ 2 e`.
* `TopComb.SubcomplexBounds.card_le_of_homeomorph_sphere`,
  `TopComb.SubcomplexBounds.not_completeSkeleton_le`: a set of vertices of a triangulation of `S^d`
  all of whose subsets with `e + 1` elements are faces, `e ≤ d ≤ 2 e`, has at most `d + 2` elements.
  So the `d`-skeleton of the simplex with `2 d + 3` vertices is not a subcomplex of a triangulation
  of `S^{2d}`.

All these results are about subcomplexes of a triangulation. If the polyhedron of `T` is embedded in
the sphere by a piecewise linear map, a subdivision of `T` is a subcomplex of a triangulation of the
sphere, and the results apply to this subdivision. K. Adiprasito and Z. Patáková, *A
higher-dimensional version of Fáry's theorem*, arXiv:2404.12265, prove that then `T` itself is
isomorphic to a subcomplex of another triangulation. This theorem and its consequences for
embedded complexes are in `TopComb.EmbeddedComplexes.Overview`.

## The proof

Let `A(K)` be the face ring of `K` modulo `D` linear forms, and `f̃_e` the number of faces with `e`
vertices.

* `TopComb.SubcomplexBounds.finrank_gradedPiece_le_augFaceCount`: `dim A_e(K) ≤ f̃_e(K)`.
* `TopComb.SubcomplexBounds.augFaceCount_succ_le_finrank_gradedPiece`:
  `f̃_{e+1}(K) ≤ dim A_{e+1}(K) + (D - e) f̃_e(K)`. Both estimates hold for every complex, every
  field and every number of forms whose restrictions span the linear forms on the small faces.
* `TopComb.SubcomplexBounds.exists_genericForm_mul_eq`: for a Gorenstein* complex `S` of dimension
  `d ≤ 2 e` in characteristic two and `D = d + 1` generic forms, multiplication by a generic linear
  form maps `A_e(S)` onto `A_{e+1}(S)`.
* `TopComb.SubcomplexBounds.exists_mul_eq_of_le`: surjectivity passes to subcomplexes `T`. Hence
  `dim A_{e+1}(T) ≤ dim A_e(T)`.
* `TopComb.SubcomplexBounds.finrank_gradedPiece_of_complete`: the dimension of `A_e(K)` if all sets
  of at most `e` vertices are faces.

## References

* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454,
  Section 4.6.
* S. A. Papadakis, V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*,
  arXiv:2012.09815.
* K. Adiprasito, Z. Patáková, *A higher-dimensional version of Fáry's theorem*, arXiv:2404.12265.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.SubcomplexBounds

/-- **The bound of Grünbaum, Kalai and Sarkaria for simplicial embeddings** (K. Adiprasito,
arXiv:1812.10454, Corollary 4.8). If a complex `T` has a simplicial map to a triangulation `S` of
the sphere `S^{2d}`, `d ≥ 1`, that is injective on the vertices, then `f_d(T) ≤ (d + 2) f_{d-1}(T)`.
-/
theorem faceCount_le_of_map_le {κ ι : Type*} [DecidableEq ι] {T : PreAbstractSimplicialComplex κ}
    {S : PreAbstractSimplicialComplex ι} {f : κ → ι} (hf : Function.Injective f)
    (h : T.map f ≤ S) {d : ℕ} (hd : 1 ≤ d) (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d + 1))) 1) :
    T.faceCount d ≤ (d + 2) * T.faceCount (d - 1) := by
  have := faceCount_le_of_homeomorph_sphere hd hS s h
  rwa [show f = (⟨f, hf⟩ : κ ↪ ι) from rfl, FaceNumbers.faceCount_map, FaceNumbers.faceCount_map]
    at this

/-- **Example.** The complete graph `K_5` is not a subcomplex of a triangulation of `S^2`. -/
theorem not_completeGraph_five_le {S : PreAbstractSimplicialComplex ℕ} (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ completeSkeleton (Finset.range 5) 2 ≤ S :=
  not_completeSkeleton_le (d := 1) hS s (Finset.card_range 5)

end TopComb.SubcomplexBounds

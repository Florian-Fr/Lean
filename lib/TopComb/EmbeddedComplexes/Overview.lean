module

public import TopComb.EmbeddedComplexes.CrossingNumber

/-!
# Complexes embedded in spheres: Fáry's theorem and the bound of Grünbaum, Kalai and Sarkaria

By Fáry's theorem a planar graph has a drawing with straight edges, so it is a subcomplex of a
triangulation of the sphere `S^2`, without subdivision. K. Adiprasito and Z. Patáková proved the
higher-dimensional version: a finite simplicial complex with a piecewise linear embedding in `ℝ^m`
is isomorphic to a subcomplex of a combinatorial triangulation of `S^m`. The modules in this
directory prove this theorem and derive the bound `f_d ≤ (d + 2) f_{d-1}` of B. Grünbaum, G. Kalai
and K. S. Sarkaria for complexes embedded in `ℝ^{2d}`, and the crossing number inequality.

## Statements

* `TopComb.EmbeddedComplexes.isSphereSubcomplex_of_isPLOn`,
  `TopComb.EmbeddedComplexes.isSphereSubcomplex_of_plEmbeds`: **the embedding theorem**. A finite
  complex with a piecewise linear embedding in `ℝ^m` is isomorphic to a subcomplex of a
  combinatorial `m`-sphere (`TopComb.EmbeddedComplexes.IsSphereSubcomplex`). There is no condition
  on the codimension.
* `TopComb.EmbeddedComplexes.isSphereSubcomplex_iff_of_plHomeomorphic`: to be isomorphic to a
  subcomplex of a combinatorial `m`-sphere is invariant under piecewise linear homeomorphism;
  `TopComb.EmbeddedComplexes.exists_isClosedManifold_of_plHomeomorphic`: the analogous statement for
  subcomplexes of closed combinatorial manifolds.
* `TopComb.EmbeddedComplexes.stellarEquivalent_edgeContraction`,
  `TopComb.EmbeddedComplexes.isCombinatorialSphere_edgeContraction`: the contraction of an edge `av`
  with `lk a ∩ lk v = lk av` does not change the piecewise linear type (E. Nevo).
* `TopComb.EmbeddedComplexes.faceCount_le_of_isPLOn`,
  `TopComb.EmbeddedComplexes.faceCount_le_of_plEmbeds`: **the bound** `f_d ≤ (d + 2) f_{d-1}` for
  piecewise linear embeddings in `ℝ^{2d}`, `d ≥ 1`.
* `TopComb.EmbeddedComplexes.faceCount_le_of_injective`: the bound for topological embeddings in
  `ℝ^{2d}`, `d ≥ 3`; `TopComb.EmbeddedComplexes.faceCount_le_of_disjoint_images` for continuous maps
  under which disjoint `d`-faces have disjoint images.
* `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs`,
  `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs_affMap`: **the crossing number inequality**
  for continuous maps, `d ≥ 3`, and for maps that are affine on every face, `d ≥ 1`. The counted
  pairs are the unordered pairs of disjoint `d`-faces whose images have a common point.
* `TopComb.EmbeddedComplexes.faceCount_full`,
  `TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_three`,
  `TopComb.EmbeddedComplexes.le_ncard_crossingPairs_full_two`: the example of complete complexes.

## The proof of the embedding theorem

By Alexander's theorem a piecewise linear homeomorphism of polyhedra is a sequence of stellar
subdivisions and their inverses. If `T` is a subcomplex of a sphere, a stellar subdivision of `T`
extends to the sphere. For an inverse subdivision, let `T'` be the subdivision of `T` at a face `σ`
with new vertex `a`, and let `T'` be a subcomplex of a sphere `S`. Stellar subdivisions of `S` at
faces that are not in `T'` give the link condition `lk a ∩ lk v = lk av` for a vertex `v` of `σ`.
The contraction of the edge `av` to `v` maps `S` to a sphere, and `T'` to a complex that contains
`T`.

## References

* K. Adiprasito, Z. Patáková, *A higher-dimensional version of Fáry's theorem*, arXiv:2404.12265.
* E. Nevo, *Higher minors and Van Kampen's obstruction*, arXiv:math/0602531.
* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454.
* S. A. Papadakis, V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*,
  arXiv:2012.09815.
-/

@[expose] public section

namespace TopComb.EmbeddedComplexes

variable {N : ℕ}

/-- The simplex with `N + 1` vertices has `binom (N + 1) (d + 1)` faces of dimension `d`. -/
theorem faceCount_full (N d : ℕ) :
    (Cx.full N).toPre.faceCount d = (N + 1).choose (d + 1) := by
  have h : {σ : Finset (Fin (N + 1)) | σ ∈ (Cx.full N).toPre ∧ σ.card = d + 1} =
      ((Finset.univ.powersetCard (d + 1) : Finset (Finset (Fin (N + 1)))) : Set _) := by
    ext σ
    rw [Finset.mem_coe, Finset.mem_powersetCard_univ]
    exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.1 (by omega), h⟩⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, h, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_fin]

/-- **Example.** Every continuous map of the simplex with `27` vertices to `ℝ^6` maps at least
`2925` pairs of disjoint tetrahedra to sets with a common point. Here `f_3 = 17550 = 6 f_2`. -/
theorem le_ncard_crossingPairs_full_three {f : (Fin 27 → ℝ) → Fin (2 * 3) → ℝ}
    (hf : ContinuousOn f (Cx.full 26).space) : 2925 ≤ (crossingPairs (Cx.full 26) 3 f).ncard := by
  have h := faceCount_le_add_crossingPairs le_rfl hf
  rw [faceCount_full, faceCount_full, show Nat.choose (26 + 1) (3 + 1) = 17550 by decide,
    show Nat.choose (26 + 1) (3 - 1 + 1) = 2925 by decide] at h
  omega

/-- **Example.** Of any `17` points in `ℝ^4`, at least `136` pairs of disjoint triples span
triangles with a common point. Here `f_2 = 680 = 5 f_1`, and the crossing number inequality gives
`680^4 / (5^4 * 136^3) = 136`. -/
theorem le_ncard_crossingPairs_full_two (p : Fin 17 → Fin (2 * 2) → ℝ) :
    136 ≤ (crossingPairs (Cx.full 16) 2 (affMap p)).ncard := by
  have h1 : (16 + 1).choose (2 + 1) = 680 := by decide
  have h2 : (16 + 1).choose (2 - 1 + 1) = 136 := by decide
  have h := faceCount_pow_le_crossingPairs_affMap (d := 2) (by omega) (Cx.full 16) p
    (by rw [faceCount_full, faceCount_full, h1, h2])
  rw [faceCount_full, faceCount_full, h1, h2] at h
  omega

/-- **Example.** A finite simplicial complex with `n` vertices and a piecewise linear embedding in
`ℝ^4` has at most `4 binom n 2` triangles. -/
example {K : Cx N} (h : HW.PLEmbeds K 4) :
    K.toPre.faceCount 2 ≤ 4 * (K.toPre.faceCount 0).choose 2 :=
  faceCount_le_mul_choose_of_plEmbeds (d := 2) h (by omega)

end TopComb.EmbeddedComplexes

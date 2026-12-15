# Embedding dimensions of simplicial complexes on few vertices

> F. Frick, M. Hu, V. Scheel, S. Simon, *Embedding dimensions of simplicial complexes on few
> vertices*, [arXiv:2109.04855](https://arxiv.org/abs/2109.04855).

A simplicial complex on `d + 3` labels embeds into the unit `d`-sphere exactly when its forbidden
sets include a disjoint pair. Following version 2 of the paper
([arXiv:2109.04855v2](https://arxiv.org/abs/2109.04855v2)), this package formalizes this
characterization, its extremal consequences, and the Fáry-type results for spherical and
Euclidean embeddings: all numbered theorems, lemmas and corollaries, including the four quoted
theorems of van Kampen–Flores, Sarkaria, topological Radon and Erdős–Ko–Rado, the sharpness
examples after Theorems 1 and 3, Remark 11 with its description of the seven-vertex complex `Σ` as
a 3-ball with octahedral boundary, and the statements about Barnette's sphere `𝓑` (a 3-sphere
containing `Σ`, not the boundary of a convex 4-polytope, linearly embedded in `ℝ⁴`). Problem 10
is stated as a definition; it and the results the paper cites without proof are listed under "Not
formalized". Lemma 8 is formalized in a version confirmed by the author; see "Differences from the
paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FewVertices`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, spherical embeddability characterized | `thm1` | [`Characterization.lean`](FewVertices/Characterization.lean) |
| Theorem 1, sharpness examples | `thm1_tight_partition`, `thm1_tight_simplexBoundary` | [`Sharpness.lean`](FewVertices/Sharpness.lean) |
| Theorem 2 (van Kampen–Flores, cited) | `thm2`, `thm2_full` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Theorem 3, face-count criterion | `thm3` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Theorem 3, sharpness | `thm3_sharp` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Theorem 4, geodesic and linear embeddings | `thm4_sphere`, `thm4_euclid` | [`Characterization.lean`](FewVertices/Characterization.lean), [`Fary.lean`](FewVertices/Fary.lean) |
| Lemma 5, intersecting forbidden families | `lemma5` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Theorem 6 (Sarkaria, cited) | `thm6_chromatic`, `thm6_colorable`, `thm6` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Theorem 7 (topological Radon, cited) | `thm7`, `topological_radon` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Lemma 8, geodesic embedding from a matching | `lemma8` | [`Characterization.lean`](FewVertices/Characterization.lean) |
| Lemma 8, inscribed polytopes | `lemma8_inscribed`, `lemma8_inscribed_all_labels`, `lemma8_rank_zero`, `exists_inscribed_blocks` | [`MatchingPolytope.lean`](FewVertices/MatchingPolytope.lean), [`Inscribed.lean`](FewVertices/Inscribed.lean) |
| Theorem 9 (Erdős–Ko–Rado, cited) | `erdos_ko_rado_of_topological` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Problem 10, as a definition only | `Problem10` | [`Problem10.lean`](FewVertices/Problem10.lean) |
| Remark 11, seven-vertex complex `Σ` | `remark11`, `remark11_embedsLinearly`, `remark11_not_strictly_supported`, `remark11_completeGraph` | [`Remark11.lean`](FewVertices/Remark11.lean), [`SevenVertexEmbedding.lean`](FewVertices/SevenVertexEmbedding.lean), [`SevenVertexObstruction.lean`](FewVertices/SevenVertexObstruction.lean) |
| Remark 11, 3-ball with octahedral boundary | `remark11_ball`, `remark11_boundary`, `remark11_triangle_card`, `remark11_link` | [`Remark11Ball.lean`](FewVertices/Remark11Ball.lean) |
| Barnette's sphere `𝓑`, after Remark 11 | `barnette_sphere`, `sevenVertexComplex_subset_barnette`, `barnette_not_strictly_supported` | [`Barnette.lean`](FewVertices/Barnette.lean) |
| Corollary 12, spheres with a missing edge | `cor12` | [`SphereMissingEdge.lean`](FewVertices/SphereMissingEdge.lean) |
| Barnette's sphere, after Corollary 12 | `barnette_embedsLinearly`, `barnette_missing_edge` | [`Barnette.lean`](FewVertices/Barnette.lean) |

**Not formalized:** Problem 10, which asks whether Theorem 4 extends to complexes on `d+4` or `d+5`
labels, is open; it is stated as a definition (`Problem10`) over complexes on `d + k` labels. This
encoding is confirmed by the author. Brehm's nine-vertex Möbius strip without a linear embedding
into `ℝ³`, cited in Problem 10, and Mani's theorem and Barnette's polyhedral 2-complex, cited in
the introduction, are results of other papers, cited for context.
That `𝓑` and the Grünbaum–Sreedharan sphere `𝒢𝒮` are the only triangulations of the 3-sphere on
eight vertices that are not boundaries of convex 4-polytopes is Barnette's classification, cited
from the literature; it would require enumerating all triangulated 3-spheres on eight vertices. The
linear embedding of `𝒢𝒮` into `ℝ⁴` after Corollary 12 needs the facet list of `𝒢𝒮` from Grünbaum and
Sreedharan's paper, which the paper does not reproduce.
[Paper, §3](https://arxiv.org/pdf/2109.04855v2)

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| simplicial complex on `N+1` labels | `TopComb.Cx` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| complex with forbidden family `F` | `sigmaF` | [`Defs.lean`](FewVertices/Defs.lean) |
| embeddings in spheres and Euclidean spaces | `EmbedsInSphere`, `EmbedsIn` | [`Defs.lean`](FewVertices/Defs.lean) |
| linear embedding | `EmbedsLinearly` | [`Defs.lean`](FewVertices/Defs.lean), [`LinearFaces.lean`](FewVertices/LinearFaces.lean) |
| geodesic embedding | `EmbedsGeodesically` | [`Defs.lean`](FewVertices/Defs.lean) |
| complex `Σ` of Remark 11 | `sevenVertexComplex`, `remark11Facets` | [`SevenVertexDefs.lean`](FewVertices/SevenVertexDefs.lean) |
| boundary of `Σ` | `sevenVertexBoundary`, `remark11BoundaryTriangles` | [`Remark11Ball.lean`](FewVertices/Remark11Ball.lean) |
| boundary of an octahedron | `octahedron` | [`Remark11Ball.lean`](FewVertices/Remark11Ball.lean) |
| Barnette's sphere `𝓑` | `barnetteSphere`, `barnetteFacets` | [`Barnette.lean`](FewVertices/Barnette.lean) |

**Complexes.** `TopComb.Cx N` records the nonempty faces on `N+1` labels; `sigmaF F` is the
complex with forbidden family `F`. Its realization consists of nonnegative barycentric coordinates
summing to one whose support is a face. A label can therefore occur in the ambient simplex while
its singleton is absent from the complex.

**Linear embeddings.** A linear embedding (`EmbedsLinearly`) sends each face onto the convex hull
of its vertex images ([`LinearFaces.lean`](FewVertices/LinearFaces.lean)).

**Geodesic embeddings.** A geodesic embedding (`EmbedsGeodesically`) has antipode-free face images
containing the minor great-circle arc between each pair of their points.

**The complex of Remark 11.** `remark11Facets` lists the paper's eleven tetrahedra, with the label
`0` for the vertex `v`; `sevenVertexComplex` consists of their nonempty subsets.
`remark11BoundaryTriangles` consists of the triangles of `Σ` that lie in exactly one of its
tetrahedra, and `sevenVertexBoundary` of their nonempty subsets. `octahedron a a' b b' c c'` is
the boundary complex of the octahedron with antipodal pairs `{a,a'}`, `{b,b'}`, `{c,c'}`: the
nonempty sets of these six labels containing no antipodal pair.

**Barnette's sphere.** `barnetteSphere` is a complex on the labels `0, …, 7`: the labels of `Σ`
keep their names (`Fin.castSucc`), and `7` is the vertex `w`. Its facets `barnetteFacets` are the
tetrahedra of `Σ` and the sets `{w} ∪ t` for the boundary triangles `t` of `Σ`, as in the paper's
description of coning off the boundary; `barnetteFacets_eq` lists the nineteen facets.

## Differences from the paper

**Theorem 3.** The statement assumes `k ≥ 1`, as the paper implicitly does (`thm3`). Faces here
are nonempty, so a face of dimension `k−1` has `k ≥ 1` vertices. With `k = 0`, every complex has
`0 < 1 = C(d+2, 0)` faces of size `0`, so the hypothesis would hold for the full simplex, which
does not embed (`thm3_zero_counterexample`). This convention is confirmed by the author.

**Theorem 6.** The paper reads `χ(KG(F)) ≤ k` as: `F` is the union of `k` intersecting families.
`thm6` takes exactly this hypothesis. The forms with Mathlib's chromatic number and colorability,
`thm6_chromatic` and `thm6_colorable`, also assume `∅ ∉ F`. The reason is that Mathlib's graphs
have no loops, while `∅` is disjoint from itself and so lies in no intersecting family. This
convention is confirmed by the author.

**Lemma 8.** The paper says that `Σ(F)`, for a family `F` of subsets of `n` labels with matching
number `ν`, is a subcomplex of the boundary of a convex `(n−ν)`-polytope whose `n` vertices lie on
the unit sphere. `lemma8` gives the geodesic embedding into `S^(n−ν−1)`. For `n > ν`,
`lemma8_inscribed` gives an inscribed convex `(n−ν)`-polytope whose boundary contains `Σ(F)`; it
may have vertices that are not labels. Its vertices are exactly the `n` labels when some nonempty
maximum matching has no singleton blocks (`lemma8_inscribed_all_labels`). A singleton block `{v}`
removes the label `v` from the complex. If the maximum matching is empty or consists of
singletons, completing the remaining simplex to a full-dimensional polytope can require one
auxiliary vertex. For `n = ν` the realization is empty, as is the paper's `S^(−1)`
(`lemma8_rank_zero`). This version is confirmed by the author.

**Remark 11.** The paper states that `Σ` is not contained in any convex 4-polytope.
`remark11_not_strictly_supported`, the second part of `remark11`, states that no placement
`p : Fin 7 → ℝ⁴` of the seven vertices gives each of the eleven listed tetrahedra a hyperplane
through its four vertices that is strictly positive on the other three. This implies that `Σ` is
not a subcomplex of the boundary of a convex 4-polytope `P`: each tetrahedron of `Σ` would be a
facet of `P`, and each facet has a strictly supporting hyperplane, which contains the facet and
has every vertex of `P` outside the facet, in particular the other three vertices of `Σ`, strictly
on one side. The Lean statement covers every placement, including degenerate ones, and polytopes
with vertices that are not vertices of `Σ`. This convention is confirmed by the author.

**Remark 11, the 3-ball.** The paper states that `Σ` is a triangulation of a 3-ball whose
boundary is an octahedron. `remark11_ball` gives a homeomorphism from the realization of `Σ` onto
the closed unit ball of `ℝ³` that takes the realization of `sevenVertexBoundary`, spanned by the
triangles lying in exactly one tetrahedron, onto the unit sphere. `remark11_boundary` identifies
`sevenVertexBoundary` with the boundary of the octahedron with antipodal pairs `{1,6}`, `{2,3}`,
`{4,5}`, and `remark11_triangle_card` shows that every triangle of `Σ` lies in one or two
tetrahedra. The ball is a topological statement; that `Σ` is a combinatorial (PL) ball is not
stated separately. This reading is confirmed by the author.

**Barnette's sphere.** The paper describes `𝓑`, with reference to Barnette, as a triangulation of
the 3-sphere that is not the boundary complex of a convex 4-polytope. `barnette_sphere` gives a
homeomorphism from its realization onto the unit sphere of `ℝ⁴`. The second statement is
formalized in the sense of Remark 11 (`barnette_not_strictly_supported`): no placement
`p : Fin 8 → ℝ⁴` of the eight vertices gives each of the nineteen facets a hyperplane through its
four vertices that is strictly positive on the other four. Since the facet hyperplanes of a convex
4-polytope have this property, this implies that `𝓑` is not the boundary complex of a convex
4-polytope. It follows from `remark11_not_strictly_supported`, since the tetrahedra of `Σ` are
facets of `𝓑`. This encoding is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 3's criterion and Theorem 9's bound are equivalent | `topological_erdos_ko_rado_iff` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Spherical van Kampen–Flores theorem | `vanKampen_sphere_collision` | [`Sharpness.lean`](FewVertices/Sharpness.lean) |
| Problem 10 for complexes on `d+3` labels is Theorem 4 | `problem10_three` | [`Problem10.lean`](FewVertices/Problem10.lean) |
| Remark 11's complex has no inscribed 4-dimensional realization | `remark11_no_inscribed_realization` | [`SevenVertexObstruction.lean`](FewVertices/SevenVertexObstruction.lean) |
| Faces of an inscribed realization lie in the polytope's boundary | `InscribedRealization.face_subset_frontier` | [`InscribedRealization.lean`](FewVertices/InscribedRealization.lean) |
| Inscribed realizations are linear embeddings into the boundary | `InscribedRealization.affine_injOn`, `InscribedRealization.affine_mapsTo_frontier`, `InscribedRealization.embedsLinearly` | [`InscribedEmbedding.lean`](FewVertices/InscribedEmbedding.lean) |

`topological_erdos_ko_rado_iff`: given Theorem 1, the face-count criterion of Theorem 3 and the
uniform set-family bound of Theorem 9 imply each other. `vanKampen_sphere_collision`: forbidding
all `d+2`-element subsets leaves exactly the `d`-skeleton. Any two of these forbidden sets on
`2d+3` labels intersect, so Lemma 5 also forces a collision for every map from the skeleton to the
`2d`-sphere.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Tverberg/Tverberg.lean`: the prime-power topological Tverberg theorem
  (`topological_tverberg'`) and the van Kampen–Flores theorem (`van_kampen_flores`);
* `TopComb/Kneser/Family.lean`: the Kneser graph of a set family (`TopComb.kneserGraph`) and the
  equivalence of its colorings with covers by intersecting families
  (`TopComb.colorable_iff_intersecting_cover`), which `kneserGraph` and
  `colorable_iff_intersecting_cover` specialize to `Fin n`;
* `TopComb/Prescribable/Complex.lean`, `TopComb/PLTop/PolyBasic.lean`,
  `TopComb/PLApprox/Map.lean`, `TopComb/Tverberg/JoinPower.lean`: simplex realizations and
  continuous extensions.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. `REPLAY_JOBS` sets the number of parallel kernel
processes. [`verification.log`](verification.log) is the output of a run. The library has its own
check, `../../lib/scripts/verify.sh`.

## Layout

```
FewVertices.lean                      root module; to use the package, import FewVertices
FewVertices/Defs.lean                 complexes with forbidden faces, the kinds of embedding
FewVertices/LinearFaces.lean          linear realizations take faces to hulls of their vertices
FewVertices/Obstruction.lean          Theorems 2, 6 and 7, Lemma 5
FewVertices/Characterization.lean     Theorems 1 and 4 (sphere), Lemma 8 (geodesic embedding)
FewVertices/BlockProjection.lean, BlockSphere.lean, Matching.lean
                                      disjoint forbidden blocks and maximum matchings
FewVertices/Extremal.lean             Theorems 3 and 9, sharpness, the extremal equivalence
FewVertices/ExtremalCombinatorics.lean
                                      uniform layers of a complex and its non-faces
FewVertices/SphereObstruction.lean    nonembedding of a sphere in Euclidean space of its dimension
FewVertices/Sharpness.lean            examples after Theorem 1, spherical van Kampen–Flores
FewVertices/Fary.lean                 Theorem 4 (Euclidean space)
FewVertices/LeftoverVertex.lean, Schlegel.lean, Stereographic.lean
                                      the constructions for Theorem 4 (Euclidean space)
FewVertices/MatchingPolytope.lean, Inscribed*.lean, SupportingSlice.lean
                                      Lemma 8: inscribed polytopes
FewVertices/Problem10.lean            Problem 10 as a definition
FewVertices/Remark11.lean, SevenVertex*.lean
                                      Remark 11
FewVertices/Remark11Ball.lean         Remark 11: the 3-ball with octahedral boundary
FewVertices/Polyhedron.lean           polyhedra cut out by integer affine functionals
FewVertices/Barnette.lean             Barnette's sphere
FewVertices/SphereMissingEdge.lean, MissingEdgeGeometry.lean
                                      Corollary 12
Audit.lean                            statements and axiom checks
scripts/verify.sh                     verification of this package
verification.log                      output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

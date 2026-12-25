# Geodesic complexity of the octahedron, and an algorithm for cut loci on convex polyhedra

> F. Frick, P. Rajbhandari, *Geodesic complexity of the octahedron, and an algorithm for cut loci
> on convex polyhedra*, [arXiv:2508.19362](https://arxiv.org/abs/2508.19362).

This package formalizes Theorem 1.1 on the intrinsic regular octahedron and Theorem 2.1
on lower bounds for geodesic complexity. It also covers Definitions 1.1–1.8 and 2.1–2.9,
Lemmas 2.1–2.3, 2.5, 2.6 and 3.1, and the lower bounds for flat tori and the regular
tetrahedron. The remaining results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`GeodesicComplexity`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, geodesic complexity four | `theorem_1_1` | [`OctaBound.lean`](GeodesicComplexity/OctaBound.lean) |
| Definition 1.3, open covers with motion planning rules | `topologicalComplexityCount_eq` | [`TopologicalComplexity.lean`](GeodesicComplexity/TopologicalComplexity.lean) |
| Definition 2.2 for the standard simplex | `intrinsicInterior_Δ`, `relint_eq_image_intrinsicInterior` | [`Relint.lean`](GeodesicComplexity/Relint.lean) |
| Theorem 2.1, planner form | `theorem_2_1_card` | [`Theorem21.lean`](GeodesicComplexity/Theorem21.lean) |
| Theorem 2.1 | `theorem_2_1` | [`Theorem21.lean`](GeodesicComplexity/Theorem21.lean) |
| Lemma 2.1 | `lemma_2_1` | [`SimplexEmbedding.lean`](GeodesicComplexity/SimplexEmbedding.lean) |
| Lemma 2.2 | `lemma_2_2` | [`Unfolding.lean`](GeodesicComplexity/Unfolding.lean) |
| Lemma 2.3 | `lemma_2_3` | [`OctaConvex.lean`](GeodesicComplexity/OctaConvex.lean) |
| Lemma 2.5 | `lemma_2_5` | [`StarConvex.lean`](GeodesicComplexity/StarConvex.lean) |
| Definition 2.8, the Voronoi diagram covers `X` | `sUnion_voronoiDiagram`, `mem_voronoiCell_iff` | [`Voronoi.lean`](GeodesicComplexity/Voronoi.lean) |
| Lemma 2.6 | `lemma_2_6` | [`Voronoi.lean`](GeodesicComplexity/Voronoi.lean) |
| Section 3.1, geodesics of the flat torus | `FlatTorus.eq_segment`, `FlatTorus.segment_dist` | [`FlatTorus.lean`](GeodesicComplexity/FlatTorus.lean) |
| Section 3.1, hypotheses (a)–(c) of Theorem 2.1 | `TorusBound.torusFamily_nonempty`, `TorusBound.torusFamily_extends`, `TorusBound.torusFamily_face` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |
| Section 3.1, planners need `n + 1` sets | `torus_planner_card` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |
| Section 3.1, `GC((S¹)ⁿ) ≥ n` | `torus_GC` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |
| Section 3.2, tetrahedron planners need at least four sets | `tetrahedron_planner_card` | [`TetraBound.lean`](GeodesicComplexity/TetraBound.lean) |
| Section 3.2, the tetrahedron has `GC ≥ 3` | `tetrahedron_GC` | [`TetraBound.lean`](GeodesicComplexity/TetraBound.lean) |
| Lemma 3.1 | `lemma_3_1` | [`Lemma31.lean`](GeodesicComplexity/Lemma31.lean) |
| Section 3.3.2, five domains necessary | `octahedron_planner_card`, `octahedron_GC_lower` | [`OctaLower.lean`](GeodesicComplexity/OctaLower.lean) |
| Section 3.3.3, five domains sufficient | `octahedron_GC_upper` | [`OctaUpper.lean`](GeodesicComplexity/OctaUpper.lean) |

**Not formalized:** Lemma 2.4 concerns the decomposition and unfolding of geodesics on
general polyhedral surfaces. The argument for the octahedron uses coordinate reflections
specific to this surface. Lemma 2.7 requires the general cut-locus description by a Voronoi
diagram cited from Agarwal et al. Lemma 2.8 and Algorithms 1 and 2 rely on that description.
The region and coordinate computations of Appendices A–B are omitted because Theorem 1.1
uses a direct distance formula. The upper bound for the flat torus is cited from
Cohen–Pruidze. Conjectures C.1–C.4 are open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1, free path space `PX` and `π` | `PX`, `pathEnds` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 1.2, motion planning rule | `MotionPlanningRule` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 1.3, topological complexity | `TauCeti.topologicalComplexityCount` | [`SectionalCategory.lean`](../../lib/Vendor/PaperLib/Topology/Homotopy/SectionalCategory.lean) |
| Definition 1.4, geodesic | `IsGeodesic` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 1.5, `GX` and `π_GX` | `GX`, `π` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 1.6, the metric of `GX` | `GX.dist_eq_iSup` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 1.7, GMPR and extension | `GMPR`, `GMPR.Extends` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 1.8, geodesic complexity | `GC`, `IsPartition` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 2.1, affine hull | `affineSpan` | [`AffineSubspace/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/AffineSubspace/Defs.lean) |
| Definition 2.2, relative interior | `intrinsicInterior`, `relint` | [`Intrinsic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Intrinsic.lean), [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Definition 2.3, `T_k`, `S_k`, `D_{t,k′}` | `T`, `S`, `D` | [`SimplexEmbedding.lean`](GeodesicComplexity/SimplexEmbedding.lean) |
| Definition 2.4, affine independence | `AffineIndependent` | [`Independent.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Independent.lean) |
| Simplex `Δ_i` and its embeddings | `Δ`, `EmbSimplex` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Theorem 2.1 (c)(i), `F` is a face of `F′` | `IsFace`, `vertexMap` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Convex polyhedron | `Convex.IsPolytope` | [`Zonotope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/Zonotope.lean) |
| Faces and edges of a convex polyhedron | `IsPolygonFace`, `IsPolyhedronEdge` | [`Unfolding.lean`](GeodesicComplexity/Unfolding.lean) |
| Definition 2.5, graph of faces, face walk, face path | `FacesAdjacent`, `IsFaceWalk`, `IsFacePath` | [`Unfolding.lean`](GeodesicComplexity/Unfolding.lean) |
| Definition 2.6, walk unfolding and path unfolding | `IsWalkUnfolding`, `TopComb.HingeEmbedding` | [`Unfolding.lean`](GeodesicComplexity/Unfolding.lean), [`Convex/Unfolding.lean`](../../lib/TopComb/Convex/Unfolding.lean) |
| Definition 2.7, property `⋆` | `HasStar`, `edgeImage` | [`StarConvex.lean`](GeodesicComplexity/StarConvex.lean) |
| Definition 2.8, Voronoi cell and diagram | `voronoiCell`, `voronoiDiagram` | [`Voronoi.lean`](GeodesicComplexity/Voronoi.lean) |
| Definition 2.9, cut locus and total cut locus | `cutLocus`, `totalCutLocus` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Section 3.1, the flat torus `(S¹)ⁿ = ℝⁿ/ℤⁿ` | `FlatTorus`, `intLattice`, `FlatTorus.mk` | [`FlatTorus.lean`](GeodesicComplexity/FlatTorus.lean) |
| Section 3.1, the families `𝓕_i` | `TorusBound.torusFamily`, `TorusBound.torusSimplex` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |
| Section 3.3, regular octahedral surface | `Octahedron.Surface`, `Octahedron.edist_surface` | [`OctaSurface.lean`](GeodesicComplexity/OctaSurface.lean) |

**Paths and geodesics.** `PX` is `C(I, X)` with Mathlib's compact-open topology, which for a
metric space `X` is the topology of the sup metric. The maps of Definitions 1.2 and 1.7 are
continuous. A geodesic satisfies `d(γ t, γ t') = c |t − t'|` for all `t, t'` (the paper writes
`t < t'`; the condition is symmetric). `GX` is the subtype of geodesics with the sup metric of
`C(I, X)`. Geodesics, `GX`, GMPRs and `GC` are defined for every metric space; the paper
considers length spaces.

**Geodesic complexity.** `GC X : ℕ∞` is the least `k` such that `X × X` is the disjoint union of
sets `E 0, …, E k` (`Fin (k + 1) → Set (X × X)`), each locally compact as a subspace
(`LocallyCompactSpace (E i)`) and each with a GMPR, and `⊤` if there is no such `k`. Empty parts are
allowed in a partition (`IsPartition`); the least `k` is the same whether or not empty parts are
allowed. Together with `GC`, the planner form "every geodesic motion planner has at least
`k − k₀ + 1` sets", which the paper states in parentheses after Theorem 2.1, is stated for
partitions `E : Fin m → Set (X × X)` with a GMPR on each part. This encoding is confirmed by the
author.

**Simplices.** `Δ i` is the standard simplex `{t ∈ ℝ^{i+1} | t ≥ 0, ∑ t = 1}`, the library's
`TopComb.simplex (Fin (i + 1))`. An embedded simplex `EmbSimplex X i` is a topological embedding
`Δ i → X × X`. `relint F` is the image of the points of `Δ i` with all coordinates positive; by
`relint_eq_image_intrinsicInterior` this is the image of the relative interior of `Δ i` in the sense
of Definition 2.2 (Mathlib's `intrinsicInterior`, the interior in the affine span). `F` is a face of
`F'` (`IsFace F F'`) if `F = F' ∘ vertexMap v` for an injective `v : Fin (i + 1) → Fin (i + 2)`,
where `vertexMap v : Δ i → Δ (i + 1)` is the affine map that sends the `b`-th vertex to the
`v b`-th; this identifies `Δ_i` with a facet of `Δ_{i+1}`, in any order of the vertices.

**Hypotheses of Theorem 2.1.** Hypothesis (c)(ii) is used in its printed "that is" form:
`Disjoint (range Γ) (closure (π ⁻¹' relint F'))`, where the closure is taken in `GX` with the sup
metric. This reading is confirmed by the author. Hypothesis (b) says that for every geodesic
`γ` with `π γ ∈ relint F` there is a GMPR `Γ` on `range F` with `Γ.Extends {γ}`.

**Polyhedra, face walks and unfoldings.** A convex polyhedron is the convex hull of a finite
subset of `ℝ³` (`EuclideanSpace ℝ (Fin 3)`), PaperLib's `Convex.IsPolytope`. Its (polygonal)
faces are its faces in PaperLib's sense (`Convex.IsFace`, the exposed subsets: the points where a
linear functional attains its maximum on `X`) of affine dimension 2 (`Convex.affineDim`), and its
edges those of affine dimension 1. Two faces are joined in the graph of Definition 2.5
(`FacesAdjacent`) if they are different and contain a common edge. A face walk `F 0, …, F n` is a
map `Fin (n + 1) → Set ℝ³` whose terms are faces, consecutive terms joined; a face path is an
injective face walk. In a walk unfolding (Definition 2.6), each `f i : F i → ℝ²` is an isometric
embedding (`Isometry` of the subspace), and "`f|_{F_i ∪ F_{i+1}}` is a homeomorphism" is read as
a homeomorphism onto its image: `TopComb.HingeEmbedding (F i) (F (i + 1)) (f i) (f (i + 1))` says
that `f i` and `f (i + 1)` are the restrictions of one topological embedding of
`F i ∪ F (i + 1)` into `ℝ²`. A path unfolding is a walk unfolding of a face path. In property `⋆`
(Definition 2.7, `HasStar`), `P` is the segment `t ↦ lineMap (f p) (f q) t`, `t ∈ [0, 1]`, and
`f(F_i ∩ F_{i+1})` is `edgeImage F f i (i + 1)`, the image under `f i`.

**Voronoi cells.** `voronoiCell P p` is `{x | ∀ p' ∈ P, d(x, p) ≤ d(x, p')}` for a finite set
`P`; for `p ∈ P` this is the printed `{x | d(x, p) = min_{p' ∈ P} d(x, p')}`
(`mem_voronoiCell_iff`).

**Lemma 2.1.** `T k` is `{r ∈ ℝ^k | r ≥ 0, ∑ r ≤ 1}`, `S k : Set (T k)` consists of the points with
`∑ r = 1`, and `D t k'` consists of the points of `Δ (k + k' - 1)` (a subset of `ℝ^(k + k')`) whose
first `k` coordinates are `t`. The `k'` points `q(t)` are a continuous map `q : C(T k, Fin k' → E)`.
The embedding is `f : C(Δ (k + k' - 1), Z × Y)`, and the second property is stated for the points of
`E`: the second factors `(f x).2` for `x ∈ D t k'` form the convex hull of the points `q(t)`.

**The flat torus.** `FlatTorus n` is the quotient `EuclideanSpace ℝ (Fin n) ⧸ intLattice n` of
`ℝⁿ` by `ℤⁿ` with Mathlib's quotient norm: the distance of the classes of `x` and `y` is the
least Euclidean distance from `x` to a point of `y + ℤⁿ`. This is the paper's representation of
`(S¹)ⁿ` by `(ℝ/ℤ)ⁿ` with the flat metric. (Mathlib's product metric on a product of `AddCircle`s
is the sup metric, which has other geodesics.) This choice of metric is confirmed by the author.
`FlatTorus.norm_mk` computes the distance coordinatewise: `‖mk x‖ = ‖x - rnd x‖`, with
`FlatTorus.rnd` the coordinatewise rounding.

**The regular tetrahedron.** `Tetrahedron` is the quotient of the Euclidean development by
the half-turns about the vertices of the triangular tiling of side `2√3`. With the origin at a
vertex, the translation lattice is generated by `(4√3, 0)` and `(2√3, 6)`. The distance of two
classes is the least Euclidean distance from a lift of the first class to the lifts of the
second class (`Tetrahedron.exists_dist_eq`). This choice of model is confirmed by the author.

**The regular octahedron.** `Octahedron.Surface` is the set of points in Euclidean three-space
with `∑ i, |x i| = √6`. Its six vertices are `±√6 eᵢ` and its edges have length `2√3`.
`Octahedron.Chord` is the same set with the ambient Euclidean distance. The metric of
`Octahedron.Surface` is its intrinsic path metric, given by `TauCeti.intrinsicEDist` on
`Octahedron.Chord`. The two metrics induce the same topology and agree on each face.

## Differences from the paper

**Definition 2.6.** The paper writes a walk unfolding as one map on the union `F_0 ∪ … ∪ F_n`.
In the formalization it is a family of isometric embeddings `f i : F i → ℝ²`, one for each term
of the walk (`IsWalkUnfolding F f` with `f : ∀ i, F i → ℝ²`); consecutive maps glue to a
homeomorphism of `F i ∪ F (i + 1)` onto its image. Equivalently, it is one map on the disjoint
union of the terms. With one map on the union, a point common to two non-consecutive terms would
need one image. Unfolding does not give that in general: for three faces of a regular tetrahedron
at a vertex, the common edge of the first and the third face gets two images. Lemma 2.2
(`lemma_2_2`) holds for the family. This reading is confirmed by the author.

**Definition 2.7.** Property `⋆` is read in order along `P`, as Algorithm 1 tests it (`HasStar`):
there are parameters `0 = c 0 ≤ c 1 ≤ ⋯ ≤ c (n + 1) = 1` such that the piece of `P` between
`c i` and `c (i + 1)` lies in `f(F i)` and, for `i < n`, the breakpoint `c (i + 1)` lies on
`f(F i ∩ F (i + 1))`. So `P` runs through `f(F_0), …, f(F_n)` in this order, with breakpoints on
the shared edges, and conditions (a)–(c) hold with "path from … to …" taken along `P`. Lemma 2.5
(`lemma_2_5`) is stated for this property. This reading is confirmed by the author.

**Definition 2.8.** `sUnion_voronoiDiagram` states that the Voronoi diagram covers `X`. The
statement assumes `P` nonempty, as the paper implicitly does. This convention is confirmed by the
author.

**Section 3.1, the simplex families.** The paper takes `p ∈ (S¹)ⁿ`, its antipode `q`, a small
`ε > 0`, and for each set `D` of `i` coordinates and directions `M` one embedding of `Δ_i` onto
the box `B_{D,M}` with vertex `q`, mapping `i` facets to the faces of the box through `q`. The
formal families (`TorusBound.torusFamily`) take `p = 0`, `q = (1/2, …, 1/2)` and `ε = 1/4`, and
consist of the corner simplices of these boxes: for an injective `d : Fin i → Fin n` (the
coordinates of `D`, in some order) and signs `σ`, `TorusBound.torusSimplex d hd σ` maps `t ∈ Δ_i`
to `(p, q + ε ∑ⱼ ±t_{j+1} e_{d j})`, an affine simplex inside `B_{D,M}` with `q` as the image of
the vertex `t₀ = 1`. The simplex of `d` is the face (`t_{i+1} = 0`) of the simplex of `d`
extended by one more coordinate. Hypotheses (a), (b), (c) of Theorem 2.1 are verified for these
families with the paper's arguments (directions "up" and "down" in each coordinate), and the
conclusion `GC((S¹)ⁿ) ≥ n` is the same. This version is confirmed by the author.

**Section 3.2, the local configuration.** The paper uses nested families of simplices near a
fourfold tie in the Voronoi diagram. The Lean proof uses the same four nearest lifts and
takes their squared distance differences as local coordinates. Perturbing one coordinate
at a time excludes the corresponding geodesic midpoint choice, and continuity of a planner
excludes its whole domain in a neighborhood of the perturbed pair.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 2.1 for every metric space and every partition with GMPRs | `theorem_2_1_card` | [`Theorem21.lean`](GeodesicComplexity/Theorem21.lean) |
| Pruning chains of approximating sets | `exists_subchain_closure` | [`Pruning.lean`](GeodesicComplexity/Pruning.lean) |
| Motion planning rules are homotopy sections | `nonempty_motionPlanningRule_iff` | [`TopologicalComplexity.lean`](GeodesicComplexity/TopologicalComplexity.lean) |
| Lemma 2.1 for a subset of any real normed space and every `k ≥ 0` | `lemma_2_1` | [`SimplexEmbedding.lean`](GeodesicComplexity/SimplexEmbedding.lean) |
| The distance of the flat torus, coordinatewise | `FlatTorus.norm_mk`, `FlatTorus.norm_mk_eq_norm` | [`FlatTorus.lean`](GeodesicComplexity/FlatTorus.lean) |
| Unfolding along an edge, faces of compact convex sets | `TopComb.existsUnique_hingeEmbedding` | [`Convex/Unfolding.lean`](../../lib/TopComb/Convex/Unfolding.lean) |
| Unique walk unfoldings of sequences of sets | `existsUnique_walkUnfolding` | [`Unfolding.lean`](GeodesicComplexity/Unfolding.lean) |
| `⋆` on the convex hull of points with `⋆` (Algorithm 1) | `hasStar_of_mem_convexHull` | [`StarConvex.lean`](GeodesicComplexity/StarConvex.lean) |
| Intrinsic distance as a minimum over orders | `Octahedron.dist_isLeast_cost` | [`OctaUpper.lean`](GeodesicComplexity/OctaUpper.lean) |
| Polynomial sign partitions in four variables | `Octahedron.exists_sign_strata` | [`OctaStrata.lean`](GeodesicComplexity/OctaStrata.lean) |

**Generality of Theorem 2.1.** The paper states Theorem 2.1 for length spaces and partitions into
locally compact sets (Definition 1.8). `theorem_2_1_card` holds for every metric space `X` and
every partition `E : Fin m → Set (X × X)` with a GMPR on each part, locally compact or not; the
proof does not use local compactness. `theorem_2_1` deduces the printed `GC(X) ≥ k − k₀`. This
extension is confirmed by the author.

**Lemmas 2.6 and 3.1.** `lemma_2_6` holds for every point `p`, not only for `p ∈ P`.
`lemma_3_1` does not assume that `f` is continuous; only `g` is.

**Lemma 2.1.** The paper takes `Y` in a Euclidean space and `k, k' > 0`. `lemma_2_1` holds for a
subset `Y` of any real normed space and assumes only `k' > 0`.

**Unfolding along an edge.** `TopComb.existsUnique_hingeEmbedding` is the step of Lemma 2.2:
for two different exposed subsets `A`, `B` of a compact convex set in a real inner product space,
each spanning a plane, with at least two common points, every isometric embedding of `A` into a
two-dimensional real inner product space extends by exactly one isometric embedding of `B` to a
homeomorphism of `A ∪ B` onto its image. `existsUnique_walkUnfolding` derives Lemma 2.2 from it
for any finite sequence of sets.

**Algorithm 1.** The filter algorithm tests `⋆` only at the vertices of the convex polygon
`C ∩ f(F_n)`. `hasStar_of_mem_convexHull` is this step: if every point of `V ⊆ F_n` has `⋆`, so
has every point of the convex hull of `V`.

**The flat torus.** `torus_planner_card` and `torus_GC` hold for every `n`, including `n = 0`
(where they say that a planner has at least one set and `GC ≥ 0`).

**Lemma 2.3.** For any convex subset `F` of a set `S` in Euclidean three-space,
`lemma_2_3` says that the times spent in `F` form an interval whenever intrinsic distances
along the path add on ordered triples of times. This applies to every convex face of a
polyhedral surface.

**The regular octahedron.** Fold both endpoints into the nonnegative face by taking absolute
values. The intrinsic distance is the minimum of the developed lengths over the orders of
the coordinates with opposite, nonzero signs. Near opposite face centres the six orders
give four independent squared-distance differences. The lower bound
`octahedron_planner_card` applies even to partitions without a local compactness assumption.
For the upper bound, `Octahedron.exists_sign_strata` partitions four-space into five locally
closed sets on which the signs of a finite family of polynomials are locally constant. Applied
to the folded endpoint coordinates and the squared-distance comparisons, it gives five domains
for continuous choices of geodesics. See the [proof of Theorem 1.1](docs/Octahedron.md).

### Related results

The regular tetrahedron, after D. M. Davis (arXiv:2306.11059):

| Result | Lean | File |
| --- | --- | --- |
| Sections given by polynomials on sign patterns are continuous on `d + 1` locally closed sets | `exists_strata_of_section` | [`PolynomialStrata.lean`](GeodesicComplexity/PolynomialStrata.lean) |
| The geodesic complexity of the regular tetrahedron is 3 or 4 | `tetrahedron_GC_upper`, `tetrahedron_GC_eq` | [`TetraUpper.lean`](GeodesicComplexity/TetraUpper.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from TauCeti, the intrinsic metric and geodesics of proper length spaces
  (`TauCeti/Topology/MetricSpace/Intrinsic/Basic.lean` and
  `TauCeti/Topology/MetricSpace/Length/Proper.lean`),
* from Mathlib, the inverse function theorem and the Krull dimension of polynomial rings,
* from the vendored PaperLib: `PaperLib/Topology/Homotopy/SectionalCategory.lean`
  (`TauCeti.topologicalComplexityCount`, `TauCeti.hasHomotopySectionOn_freePathEndpoints_iff`),
  with provenance in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE);
* from the vendored PaperLib: `Convex.IsPolytope`, `Convex.IsFace` and `Convex.affineDim`
  (`PaperLib/Geometry/Convex/Zonotope.lean`, `PaperLib/Geometry/Convex/RegularPolytope.lean`,
  `PaperLib/Analysis/PolyhedralBanach/Polytope.lean`);
* [`TopComb/Convex/Unfolding.lean`](../../lib/TopComb/Convex/Unfolding.lean): unfolding a face
  of a convex set along a common edge (`TopComb.HingeEmbedding`,
  `TopComb.existsUnique_hingeEmbedding`, the step of Lemma 2.2), and `TopComb.isometry_lineMap`.

Nothing else from the library is used.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.

## Layout

```
GeodesicComplexity.lean                        root module; imports the files below
GeodesicComplexity/Defs.lean                   Definitions 1.1–1.8 and 2.9, simplices, relint, faces
GeodesicComplexity/TopologicalComplexity.lean  Definition 1.3 as printed
GeodesicComplexity/Relint.lean                 Definitions 2.1 and 2.2 for the standard simplex
GeodesicComplexity/Pruning.lean                pruning chains of approximating sets
GeodesicComplexity/Theorem21.lean              Theorem 2.1
GeodesicComplexity/Voronoi.lean                Definition 2.8, Lemma 2.6
GeodesicComplexity/Lemma31.lean                Lemma 3.1
GeodesicComplexity/SimplexEmbedding.lean       Definition 2.3, Lemma 2.1
GeodesicComplexity/FlatTorus.lean              the flat torus and its geodesics (Section 3.1)
GeodesicComplexity/TorusBound.lean             the simplex families of Section 3.1, GC((S¹)ⁿ) ≥ n
GeodesicComplexity/Tetrahedron.lean            quotient metric of the tetrahedron development
GeodesicComplexity/TetraGeodesics.lean         geodesic midpoints from nearest lifts
GeodesicComplexity/TetraConfiguration.lean    the four nearest lifts and local cost coordinates
GeodesicComplexity/TetraPlanner.lean          the local obstruction to continuous choice
GeodesicComplexity/TetraBound.lean            the tetrahedron lower bound of Section 3.2
GeodesicComplexity/Unfolding.lean              Definitions 2.5, 2.6, Lemma 2.2 (unfoldings)
GeodesicComplexity/StarConvex.lean             Definition 2.7, Lemma 2.5 (property ⋆)
GeodesicComplexity/OctaSurface.lean            intrinsic metric on the regular octahedron
GeodesicComplexity/OctaConvex.lean             Lemma 2.3 and face segments
GeodesicComplexity/OctaFold.lean               folding and reflection in the face plane
GeodesicComplexity/OctaOpposite.lean           paths between opposite faces
GeodesicComplexity/OctaReflection.lean         equality in the reflection bound
GeodesicComplexity/OctaRealize.lean            realization of the six orders
GeodesicComplexity/OctaTimes.lean              separation of contact times
GeodesicComplexity/OctaContacts.lean           contact orders and continuity
GeodesicComplexity/OctaChart.lean              squared-distance coordinates
GeodesicComplexity/OctaPlanner.lean            obstruction for balanced costs
GeodesicComplexity/OctaPullback.lean           the obstruction on endpoint pairs
GeodesicComplexity/OctaLower.lean              the lower bound of Section 3.3.2
GeodesicComplexity/OctaWalk.lean               developing a list of crossings
GeodesicComplexity/OctaMin.lean                an order from a shortest path
GeodesicComplexity/OctaOptimal.lean            a minimizing order for a pattern
GeodesicComplexity/OctaSegments.lean           successive edge crossings
GeodesicComplexity/OctaStrata.lean             polynomial signs in four variables
GeodesicComplexity/OctaPolynomial.lean         polynomial distance comparisons
GeodesicComplexity/OctaConcat.lean             constant-speed concatenation
GeodesicComplexity/OctaGlue.lean               combining continuous planners
GeodesicComplexity/OctaUpper.lean              distance formula and Section 3.3.3
GeodesicComplexity/OctaBound.lean              Theorem 1.1
Audit.lean                                     statements and axiom checks
scripts/verify.sh                              verification of this package
GeodesicComplexity/PolynomialStrata.lean    locally closed strata for sections given by polynomials
GeodesicComplexity/TetraUpper.lean          the upper bound for the regular tetrahedron
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

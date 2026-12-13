# Geodesic complexity of the octahedron, and an algorithm for cut loci on convex polyhedra

> F. Frick, P. Rajbhandari, *Geodesic complexity of the octahedron, and an algorithm for cut loci
> on convex polyhedra*, [arXiv:2508.19362](https://arxiv.org/abs/2508.19362).

This package formalizes Definitions 1.1–1.8, 2.1–2.4, 2.8 and 2.9, the lower bound of Theorem 2.1
with Lemmas 2.1, 2.6 and 3.1, and the lower bound for the flat torus of Section 3.1, with other
families of simplices, described under "Differences from the paper". The results not formalized
are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`GeodesicComplexity`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.3, open covers with motion planning rules | `topologicalComplexityCount_eq` | [`TopologicalComplexity.lean`](GeodesicComplexity/TopologicalComplexity.lean) |
| Definition 2.2 for the standard simplex | `intrinsicInterior_Δ`, `relint_eq_image_intrinsicInterior` | [`Relint.lean`](GeodesicComplexity/Relint.lean) |
| Theorem 2.1, planner form | `theorem_2_1_card` | [`Theorem21.lean`](GeodesicComplexity/Theorem21.lean) |
| Theorem 2.1 | `theorem_2_1` | [`Theorem21.lean`](GeodesicComplexity/Theorem21.lean) |
| Lemma 2.1 | `lemma_2_1` | [`SimplexEmbedding.lean`](GeodesicComplexity/SimplexEmbedding.lean) |
| Definition 2.8, the Voronoi diagram covers `X` | `sUnion_voronoiDiagram`, `mem_voronoiCell_iff` | [`Voronoi.lean`](GeodesicComplexity/Voronoi.lean) |
| Lemma 2.6 | `lemma_2_6` | [`Voronoi.lean`](GeodesicComplexity/Voronoi.lean) |
| Section 3.1, geodesics of the flat torus | `FlatTorus.eq_segment`, `FlatTorus.segment_dist` | [`FlatTorus.lean`](GeodesicComplexity/FlatTorus.lean) |
| Section 3.1, hypotheses (a)–(c) of Theorem 2.1 | `TorusBound.torusFamily_nonempty`, `TorusBound.torusFamily_extends`, `TorusBound.torusFamily_face` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |
| Section 3.1, planners need `n + 1` sets | `torus_planner_card` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |
| Section 3.1, `GC((S¹)ⁿ) ≥ n` | `torus_GC` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |
| Lemma 3.1 | `lemma_3_1` | [`Lemma31.lean`](GeodesicComplexity/Lemma31.lean) |

**Not formalized:** Theorem 1.1 (the octahedron has geodesic complexity four), the tetrahedron
bound of Section 3.2 and Appendices A–B, Lemmas 2.2–2.5, 2.7 and 2.8, Algorithms 1 and 2, and
Definitions 2.5–2.7. They concern the intrinsic metric of the surfaces of convex polyhedra, their
geodesics, unfoldings and cut loci, and the explicit regions and coordinates computed by the
paper's implementation; neither Mathlib nor the library has a theory of geodesics on polyhedral
surfaces. The upper bound `GC((S¹)ⁿ) = n` is cited (Cohen–Pruidze), and Conjectures
C.1–C.4 are open.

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
| Definition 2.8, Voronoi cell and diagram | `voronoiCell`, `voronoiDiagram` | [`Voronoi.lean`](GeodesicComplexity/Voronoi.lean) |
| Definition 2.9, cut locus and total cut locus | `cutLocus`, `totalCutLocus` | [`Defs.lean`](GeodesicComplexity/Defs.lean) |
| Section 3.1, the flat torus `(S¹)ⁿ = ℝⁿ/ℤⁿ` | `FlatTorus`, `intLattice`, `FlatTorus.mk` | [`FlatTorus.lean`](GeodesicComplexity/FlatTorus.lean) |
| Section 3.1, the families `𝓕_i` | `TorusBound.torusFamily`, `TorusBound.torusSimplex` | [`TorusBound.lean`](GeodesicComplexity/TorusBound.lean) |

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

**Simplices.** `Δ i` is the standard simplex `{t ∈ ℝ^{i+1} | t ≥ 0, ∑ t = 1}`, Mathlib's
`stdSimplex ℝ (Fin (i + 1))`. An embedded simplex `EmbSimplex X i` is a topological embedding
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

## Differences from the paper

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

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 2.1 for every metric space and every partition with GMPRs | `theorem_2_1_card` | [`Theorem21.lean`](GeodesicComplexity/Theorem21.lean) |
| Pruning chains of approximating sets | `exists_subchain_closure` | [`Pruning.lean`](GeodesicComplexity/Pruning.lean) |
| Motion planning rules are homotopy sections | `nonempty_motionPlanningRule_iff` | [`TopologicalComplexity.lean`](GeodesicComplexity/TopologicalComplexity.lean) |
| Lemma 2.1 for a subset of any real normed space and every `k ≥ 0` | `lemma_2_1` | [`SimplexEmbedding.lean`](GeodesicComplexity/SimplexEmbedding.lean) |
| The distance of the flat torus, coordinatewise | `FlatTorus.norm_mk`, `FlatTorus.norm_mk_eq_norm` | [`FlatTorus.lean`](GeodesicComplexity/FlatTorus.lean) |

**Generality of Theorem 2.1.** The paper states Theorem 2.1 for length spaces and partitions into
locally compact sets (Definition 1.8). `theorem_2_1_card` holds for every metric space `X` and
every partition `E : Fin m → Set (X × X)` with a GMPR on each part, locally compact or not; the
proof does not use local compactness. `theorem_2_1` deduces the printed `GC(X) ≥ k − k₀`. This
extension is confirmed by the author.

**Lemmas 2.6 and 3.1.** `lemma_2_6` holds for every point `p`, not only for `p ∈ P`.
`lemma_3_1` does not assume that `f` is continuous; only `g` is.

**Lemma 2.1.** The paper takes `Y` in a Euclidean space and `k, k' > 0`. `lemma_2_1` holds for a
subset `Y` of any real normed space and assumes only `k' > 0`.

**The flat torus.** `torus_planner_card` and `torus_GC` hold for every `n`, including `n = 0`
(where they say that a planner has at least one set and `GC ≥ 0`).

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from the vendored PaperLib: `PaperLib/Topology/Homotopy/SectionalCategory.lean`
  (`TauCeti.topologicalComplexityCount`, `TauCeti.hasHomotopySectionOn_freePathEndpoints_iff`),
  with provenance in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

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
Audit.lean                                     statements and axiom checks
scripts/verify.sh                              verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

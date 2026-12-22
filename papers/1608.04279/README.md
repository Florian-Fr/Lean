# On Reay's relaxed Tverberg conjecture and generalizations of Conway's thrackle conjecture

> M. Asada, R. Chen, F. Frick, F. Huang, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner,
> *On Reay's relaxed Tverberg conjecture and generalizations of Conway's thrackle conjecture*,
> Electronic J. Combin. 25 (3), P3.16 (2018),
> [arXiv:1608.04279](https://arxiv.org/abs/1608.04279).

This package formalizes Theorems 2.2, 2.4, 3.2, 4.3, 4.4 and 5.1, Remarks 2.3 and 2.5,
Example 4.2, the seven-gon example before Conjecture 4.1 and the remarks after Theorems 3.2
and 5.1, including the square-pyramid remark. Of the bounds cited in Theorem 2.1, it
proves the planar value `T(2,r,2) = 3r − 2`, two further bounds of (i) and Ziegler's bound (iii).
Theorem 4.4 is stated with distinct traces, as described under "Differences from the paper". The
remaining items are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ReayThrackles`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2.1(i), first bound (Reay, cited) | `theorem_2_1_i_first` | [`LowerBounds.lean`](ReayThrackles/LowerBounds.lean) |
| Theorem 2.1(i), planar value (Reay, cited) | `theorem_2_1_planar` | [`PlanarReay.lean`](ReayThrackles/PlanarReay.lean) |
| Theorem 2.1(i), third bound (Reay, cited) | `theorem_2_1_i_third` | [`LowerBounds.lean`](ReayThrackles/LowerBounds.lean) |
| Theorem 2.1(iii) (Ziegler, cited) | `theorem_2_1_iii` | [`LowerBounds.lean`](ReayThrackles/LowerBounds.lean) |
| Theorem 2.2, dimension recurrence | `theorem_2_2` | [`ReayRecurrence.lean`](ReayThrackles/ReayRecurrence.lean) |
| Theorem 2.2, numerical consequence | `theorem_2_2_particular` | [`PlanarReay.lean`](ReayThrackles/PlanarReay.lean) |
| Remark 2.3, sharp Tverberg cardinality | `T_self` | [`LowerBounds.lean`](ReayThrackles/LowerBounds.lean) |
| Theorem 2.4 | `theorem_2_4` | [`LowerBounds.lean`](ReayThrackles/LowerBounds.lean) |
| Remark 2.5 | `remark_2_5`, `T_self` | [`LowerBounds.lean`](ReayThrackles/LowerBounds.lean) |
| Theorem 3.2 | `theorem_3_2` | [`Colored.lean`](ReayThrackles/Colored.lean) |
| Theorem 3.2, remark on `k = r` | `theorem_3_2_tight` | [`Colored.lean`](ReayThrackles/Colored.lean) |
| Before Conjecture 4.1, the seven-gon example: `21` pairwise intersecting triangles on `7` vertices | `sevenGon_example`, `card_sevenGonTriangles`, `not_naiveConjecture` | [`SevenGon.lean`](ReayThrackles/SevenGon.lean) |
| Example 4.2 | `example_4_2` | [`ProjectivePlane.lean`](ReayThrackles/ProjectivePlane.lean) |
| Theorem 4.3 | `theorem_4_3` | [`Planar.lean`](ReayThrackles/Planar.lean) |
| Theorem 4.4 | `theorem_4_4` | [`Incidence.lean`](ReayThrackles/Incidence.lean) |
| Theorem 4.4, vertex-set consequence | `theorem_4_4_vertices` | [`Incidence.lean`](ReayThrackles/Incidence.lean) |
| Theorem 5.1 | `theorem_5_1` | [`Linear.lean`](ReayThrackles/Linear.lean) |
| Theorem 5.1, tightness | `theorem_5_1_tight` | [`Linear.lean`](ReayThrackles/Linear.lean) |
| Theorem 5.1, equality case | `theorem_5_1_eq` | [`Linear.lean`](ReayThrackles/Linear.lean) |
| Theorem 5.1, square-pyramid remark: it fails for contractible intersections | `pyramid_remark`, `pyramidThrackle` | [`Pyramid.lean`](ReayThrackles/Pyramid.lean) |

**Not formalized:** the bound `T(3,r,2) ≥ 3r` of Theorem 2.1(i) (Reay) and Theorem 2.1(ii)
(Perles–Sigron), which are cited and used by no formalized result; Conjectures 3.1, 4.1 and 5.2,
which are open (Conjecture 4.1 is stated as the definition `Conjecture_4_1`); the further tight
examples for Conjecture 4.1, the spatial example after Theorem 4.4 and the linear 2-thrackle with
ten facets and nine vertices after Theorem 5.1, which are given only by figures, without
coordinates; and the closing argument of Section 5 that derives `dm ≤ 2.856n` from
vertex links, which concerns continuous thrackles under additional assumptions on the map and
uses the Fulek–Pach bound for plane thrackles.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Intersecting convex hulls of every `k` parts | `KGood` | [`Reay.lean`](ReayThrackles/Reay.lean) |
| The Reay number `T(d,r,k)` | `ReayProp`, `T` | [`Reay.lean`](ReayThrackles/Reay.lean) |
| Colored obstruction | `ColoredBad`, `ColoredObstruction` | [`Colored.lean`](ReayThrackles/Colored.lean) |
| Convex thrackle hypotheses | `planarHull`, `Conj41Hyp` | [`PlanarDefs.lean`](ReayThrackles/PlanarDefs.lean) |
| Conjecture 4.1 | `Conjecture_4_1` | [`PlanarDefs.lean`](ReayThrackles/PlanarDefs.lean) |
| Linear thrackle | `LinThrackle`, `facetRidges` | [`Thrackle/LinearBasic.lean`](ReayThrackles/Thrackle/LinearBasic.lean) |
| Naive conjecture of Section 4, regular `7`-gon and its triangles with one edge | `NaiveConjecture`, `heptagonVertex`, `sevenGonTriangles`, `sevenGonHull` | [`SevenGon.lean`](ReayThrackles/SevenGon.lean) |
| Thrackle with contractible intersections (remark after Theorem 5.1), the square pyramid | `WeakLinThrackle`, `pyramidPoint`, `pyramidFacets` | [`Pyramid.lean`](ReayThrackles/Pyramid.lean) |

**Reay numbers.** A configuration is an indexed family `Fin n → Fin d → ℝ`; repeated points are
allowed. A partition is a function `Fin n → Fin r`, so parts may be empty. `T d r k` is the
infimum in `ℕ` of the cardinalities for which every configuration has a `k`-good partition.
`reayProp_T` and `reayProp_iff` show that this infimum is attained and has the stated threshold
property for `r ≥ 1`. Tverberg's theorem supplies its upper bound.

**Colored configurations.** The points are indexed by `Fin ((d + 1) * r - 1)` and a coloring
into `Fin (d + 1)` records the classes. The color-zero fiber has size `r - 1`; every other fiber
has size `r`. Injectivity of the point map expresses distinctness of the points. A rainbow set
is a set of indices on which the coloring is injective.

**Planar hulls.** `Conj41Hyp W V S` uses nonempty supports `S i ⊆ V ⊆ W` and distinct convex
hulls. Its pairwise intersection condition is `(planarHull (S i) ∩ planarHull (S j) ∩ W).ncard = 1`.
Vertices of a hull are its extreme points, and a two-dimensional hull has nonempty interior in
`EuclideanSpace ℝ (Fin 2)`.

**Linear thrackles.** `LinThrackle V d` records a finite family of `d`-element facets and a
placement of their vertices in `EuclideanSpace ℝ (Fin d)`. The placement is affinely independent
on each facet. Every pair of distinct facets has a nonempty convex-hull intersection whose affine
dimension is `d - 2`. The ridges are the union of the `(d - 1)`-element subsets of the facets;
their count is combinatorial, so equal geometric images do not identify different vertex sets.

## Differences from the paper

**Theorem 2.1.** The third bound of (i) is printed as `T(d,d+1,d) ≥ (r−1)(d+1)`.
`theorem_2_1_i_third` reads `r` as `d + 1` and states `d * (d + 1) ≤ T d (d + 1) d` for
`d ≥ 2`. This reading is confirmed by the author. Part (iii) is printed as
`T(d,r,2) ≥ r(⌊d/2⌋ + 1)` without a range for `r`; `theorem_2_1_iii` assumes `r ≥ 2`, the range
`2 ≤ k ≤ r` of Section 2 for `k = 2`; for `r = 1` there is no pair of parts.

**Theorem 2.4.** The paper writes `T(d,r,k) ≥ r((k−1)d/k + 1)`. `theorem_2_4` clears the positive
denominator `k` and states `r * ((k - 1) * d + k) ≤ k * T d r k` in natural-number arithmetic.

**Theorem 3.2.** `theorem_3_2` assumes `k ≤ r`, as the paper's convention of choosing `k` of the
`r` parts requires. For `k > r` there is no such subfamily. The configuration consists of distinct
points, which strengthens the statement. This convention is confirmed by the author.

**Conjecture 4.1 and Theorem 4.3.** Conjecture 4.1 concerns a finite `W ⊆ ℝ²`, a set `V ⊆ W` of
`n` points and distinct convex hulls `C_1, …, C_m` of subsets of `V` with `|C_i ∩ C_j ∩ W| = 1`
for `i ≠ j`, and asserts `m ≤ n`; Theorem 4.3 proves it when the vertex sets of `C_i` and `C_j`
are disjoint whenever both are 2-dimensional. `Conj41Hyp` assumes that each hull has a nonempty
generating set, as the paper implicitly does. This includes point hulls; the single empty hull
with no prescribed vertices is excluded. `theorem_4_3` reads "2-dimensional" as "with nonempty
interior" and "vertex sets" as the sets of extreme points: it requires disjoint extreme-point sets
only when both hulls have nonempty interior. This convention is confirmed by the author.

**Theorem 4.4.** The paper states: if sets `C_1, …, C_m` and a set `W` satisfy
`|C_i ∩ C_j ∩ W| = 1` for all `i ≠ j`, then `m ≤ |W|`. `theorem_4_4` assumes in addition
`m ≥ 2` and that the traces `C_i ∩ W` are pairwise distinct, and concludes `m ≤ |W|`. The
pairwise intersection condition alone permits `C i = {w, a i}` and `W = {w}` for arbitrarily
many distinct sets `a i`, so the distinct traces are needed. In the setting of Conjecture 4.1,
where the `C_i` are distinct hulls generated by subsets of `V` and `W = V`, distinct hulls have
distinct traces on `V`, so `theorem_4_4_vertices` gives the paper's consequence for `W = V`,
including families of size zero or one. This correction is confirmed by the author.

**Theorem 5.1.** The paper states that a linear `(d − 1)`-thrackle with `m` facets and `n` ridges
satisfies `dm ≤ 2n`; a `(d − 1)`-thrackle is a pure complex with a map to `ℝ^d` that embeds every
facet, such that any two facet images meet in a `(d − 2)`-ball and the intersections are stable.
`theorem_5_1` assumes `d ≥ 2`, as the paper's ridge and intersection dimensions require.
`LinThrackle` expresses the intersection of two facet images as a nonempty convex set of affine
dimension `d − 2`, the convex-polytope form of the `(d − 2)`-ball condition. The stable-intersection
condition is not a hypothesis of this statement. This reading is confirmed by the author. The paper
remarks that every embedding of the boundary of a `d`-simplex attains the bound;
`theorem_5_1_tight` gives this for the linear embedding on an affine basis of `ℝ^d`.

**Seven-gon example.** The regular `7`-gon has the vertices `(cos(2πk/7), sin(2πk/7))`,
`k = 0, …, 6` (`heptagonVertex`), and its edges are `{k, k + 1}` modulo `7`. The naive conjecture
is read with distinct polygons, the convex hulls of subsets of an `n`-point set `V`
(`NaiveConjecture`), since repeating one polygon would otherwise give a trivial counterexample.

**Square-pyramid remark.** The weaker definition replaces condition (ii) of `LinThrackle`, an
intersection of affine dimension `d − 2`, by a contractible intersection (`WeakLinThrackle`); as for
Theorem 5.1, stability is not a condition. "All triangles of the pyramid" is read as its four
triangular faces, the base being a square. The pyramid has the base `(0,0,0), (2,0,0), (2,2,0),
(0,2,0)` and the apex `(1,1,1)`; "a ball of dimension at most two" is stated as a contractible
intersection whose affine span has dimension at most two.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Reay threshold and monotonicity | `reayProp_iff`, `T_mono_k` | [`Reay.lean`](ReayThrackles/Reay.lean) |
| Theorem 2.2 in every dimension `d` | `theorem_2_2` | [`ReayRecurrence.lean`](ReayThrackles/ReayRecurrence.lean) |
| Iterated dimension recurrence from the plane | `T_ge_planar_add` | [`PlanarReay.lean`](ReayThrackles/PlanarReay.lean) |
| Three-ray obstruction below the planar threshold | `not_reayProp_planar` | [`PlanarReay.lean`](ReayThrackles/PlanarReay.lean) |
| Theorem 2.4 and Remark 2.5 including `d = 0` | `theorem_2_4`, `remark_2_5` | [`LowerBounds.lean`](ReayThrackles/LowerBounds.lean) |
| Nonuniform Fisher inequality for distinct traces | `TopComb.card_le_of_distinct_traces` | [`Fisher.lean`](../../lib/TopComb/Combinatorics/Fisher.lean) |
| Finite planar configurations in convex position | `TopComb.exists_convex_position_plane` | [`Parabola.lean`](../../lib/TopComb/Convex/Parabola.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `PaperLib.Geometry.Convex.Tverberg`, with `Convex.tverberg_partition`;
* `TopComb.LinAlg.PerlesSigron`, with `TopComb.exists_strongGenPos`, and
  `TopComb.LinAlg.AffineCodimensionBound`, for strong general position and codimension counting;
* `TopComb.Convex.HyperplaneFace`, for convex hulls on a supporting hyperplane in the dimension
  inductions;
* `TopComb.Combinatorics.Fisher` and `TopComb.Convex.Trace`, for the distinct-trace incidence
  inequality;
* `TopComb.Convex.Parabola` and `TopComb.Combinatorics.ProjectivePlane`, for tight examples;
* Mathlib's finite incidence configurations, convex hulls, extreme points, Krein–Milman theorem,
  affine independence and affine bases, quotient vector spaces and finite-dimensional linear
  algebra.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library audits
`Audit/Reay.lean` and `Audit/ThrackleIncidence.lean` and replays the six library modules listed
above. [`verification.log`](verification.log) is the output of a run.

## Layout

```
ReayThrackles/Reay.lean             Reay numbers and their threshold property
ReayThrackles/ReayRecurrence.lean   dimension recurrence
ReayThrackles/ThreeRays/            three-ray configuration in the plane
ReayThrackles/PlanarReay.lean       planar Reay value and the numerical consequence
ReayThrackles/LowerBounds.lean      codimension bound, exact values, bounds of Theorem 2.1
ReayThrackles/Colored.lean          colored obstruction with distinct points
ReayThrackles/PlanarDefs.lean       convex thrackle hypotheses
ReayThrackles/Incidence.lean        distinct-trace bound and common-vertex reduction
ReayThrackles/ProjectivePlane.lean  tight examples from projective planes
ReayThrackles/Thrackle/Planar*.lean planar determinants, hulls and support-vertex selection
ReayThrackles/Planar.lean           planar convex thrackle bound
ReayThrackles/Thrackle/Linear*.lean linear thrackles, ridge counting and facet separation
ReayThrackles/Linear.lean           linear thrackle bound, tightness and equality case
ReayThrackles/SevenGon.lean         seven-gon example, failure of the naive conjecture
ReayThrackles/Pyramid.lean          square-pyramid remark after Theorem 5.1
Audit.lean                          statements and axiom checks
scripts/verify.sh                   verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.

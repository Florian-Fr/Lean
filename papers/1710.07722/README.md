# Colorful coverings of polytopes and piercing numbers of colorful d-intervals

> F. Frick, S. Zerbib, *Colorful coverings of polytopes and piercing numbers of colorful
> d-intervals*, Combinatorica 39 (2019), [arXiv:1710.07722](https://arxiv.org/abs/1710.07722).

This package formalizes every numbered result of the paper: the colorful polytopal KKMS theorem
(Theorem 1.1) with Theorems 2.1 and 2.2, Bárány's colorful Carathéodory theorem (Theorem 3.1) and
Remark 3.2, the piercing bounds for `d`-intervals and colorful `d`-intervals (Theorems 1.2, 1.3),
and Füredi's bound with Lemma 4.2 (Theorem 4.1, Lemma 4.2).

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ColorfulKomiya`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, colorful polytopal KKMS theorem | `theorem_1_1` | [`Theorem11.lean`](ColorfulKomiya/Theorem11.lean) |
| Theorem 1.1 for open sets (remark after its proof) | `theorem_1_1_isOpen` | [`Theorem11.lean`](ColorfulKomiya/Theorem11.lean) |
| Theorem 1.2, first half (Tardos, Kaiser, cited) | `theorem_1_2` | [`General.lean`](ColorfulKomiya/General.lean) |
| Theorem 1.2, separated half (Tardos, Kaiser, cited) | `theorem_1_2_sep` | [`Separated.lean`](ColorfulKomiya/Separated.lean) |
| Theorem 1.3(1) | `theorem_1_3_1` | [`General.lean`](ColorfulKomiya/General.lean) |
| Theorem 1.3(2) | `theorem_1_3_2` | [`Separated.lean`](ColorfulKomiya/Separated.lean) |
| Theorem 2.1 (Komiya) | `theorem_2_1` | [`Komiya.lean`](ColorfulKomiya/Komiya.lean) |
| Theorem 2.1 for open sets (remark after its proof) | `theorem_2_1_isOpen` | [`Komiya.lean`](ColorfulKomiya/Komiya.lean) |
| Theorem 2.2, polytopal Sperner–Shapley theorem | `theorem_2_2` | [`Komiya.lean`](ColorfulKomiya/Komiya.lean) |
| Theorem 3.1, Bárány's colorful Carathéodory theorem | `theorem_3_1` | [`ColorfulCaratheodory.lean`](ColorfulKomiya/ColorfulCaratheodory.lean) |
| Remark 3.2, Carathéodory's theorem as the case `X_i = X` | `remark_3_2` | [`ColorfulCaratheodory.lean`](ColorfulKomiya/ColorfulCaratheodory.lean) |
| Theorem 4.1, rank half (Füredi, cited) | `theorem_4_1` | [`General.lean`](ColorfulKomiya/General.lean) |
| Theorem 4.1, partite half (Füredi, cited) | `theorem_4_1_partite` | [`Matchings.lean`](ColorfulKomiya/Matchings.lean) |
| Lemma 4.2 | `lemma_4_2` | [`Matchings.lean`](ColorfulKomiya/Matchings.lean) |

**Not formalized:** Nothing; every numbered result is formalized.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `ℝ^k` | `E k` | [`Defs.lean`](ColorfulKomiya/Defs.lean) |
| polytope | `Convex.IsPolytope` | [`Zonotope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/Zonotope.lean) |
| face | `Convex.IsFace` | [`RegularPolytope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/RegularPolytope.lean) |
| dimension, `supp(v)` | `Convex.affineDim`, `Convex.minimalFace` | [`PolyhedralBanach/Polytope.lean`](../../lib/Vendor/PaperLib/Analysis/PolyhedralBanach/Polytope.lean) |
| nonempty faces of `P` | `Face P` (`TopComb.Polytope.NonemptyFace P`) | [`Defs.lean`](ColorfulKomiya/Defs.lean) |
| cone `C_σ` of a face | `cone σ` | [`Defs.lean`](ColorfulKomiya/Defs.lean) |
| triangulation of `P` | `TopComb.Triangulates T P` | [`PLMfd/Polyhedron.lean`](../../lib/TopComb/PLMfd/Polyhedron.lean) |
| points `y_σ^{(i)}` and sets `A_σ^{(i)}` of the proof of Theorem 3.1 | `Barany.baranyPoint`, `Barany.baranySet` | [`Barany.lean`](ColorfulKomiya/Barany.lean) |
| properties of the polytope `P` of the proof of Theorem 3.1, with the stricter condition of Remark 3.2; its existence | `Barany.IsBaranyPolytope`, `Barany.exists_isBaranyPolytope` | [`Barany.lean`](ColorfulKomiya/Barany.lean) |
| `d`-interval | `IsDInterval` | [`DIntervals.lean`](ColorfulKomiya/DIntervals.lean) |
| separated `d`-interval | `IsSepDInterval` | [`DIntervals.lean`](ColorfulKomiya/DIntervals.lean) |
| `τ(F) ≤ k` | `Pierces` | [`DIntervals.lean`](ColorfulKomiya/DIntervals.lean) |
| `p_x(j)`, the intervals `(p_x(j - 1), p_x(j))` | `psum`, `slot` | [`DIntervals.lean`](ColorfulKomiya/DIntervals.lean) |
| sets `A^i_T` on `Δ_k` | `simplexSet`, `SimplexWitness` | [`DIntervals.lean`](ColorfulKomiya/DIntervals.lean) |
| sets `A^i_T` on `(Δ_k)^d` | `prodSet`, `ProdWitness` | [`DIntervals.lean`](ColorfulKomiya/DIntervals.lean) |
| `(Δ_k)^d`, its vertices, the sets `A^i_T` on its faces | `prodSimplex`, `vtx`, `faceSet` | [`ProductSimplex.lean`](ColorfulKomiya/ProductSimplex.lean) |
| `Δ_k`, its faces `Δ^T`, the sets `A^i_T` on its faces | `simplexP`, `faceOf`, `simplexFaceSet` | [`SimplexFaces.lean`](ColorfulKomiya/SimplexFaces.lean) |
| perfect fractional matching | `IsPerfectFracMatching` | [`Matchings.lean`](ColorfulKomiya/Matchings.lean) |
| fractional matching, its weight | `Hypergraph.IsFracMatching'`, `Hypergraph.fracMatchingWeight` | [`FractionalMatching.lean`](../../lib/Vendor/PaperLib/Combinatorics/Hypergraph/FractionalMatching.lean) |
| matching number `ν(H)` | `Hypergraph.matchingNum` | [`Transversal.lean`](../../lib/Vendor/PaperLib/Combinatorics/Hypergraph/Transversal.lean) |
| `d`-partite hypergraph | `Hypergraph.IsPartite` | [`PartiteMatching.lean`](../../lib/Vendor/PaperLib/Combinatorics/Hypergraph/PartiteMatching.lean) |
| hypergraph of rank `d` | `Hypergraph.HasNonemptyEdges` and `∀ e ∈ E(H), e.ncard ≤ d` | [`General.lean`](ColorfulKomiya/General.lean) |

**Faces and families.** Faces are exposed faces (`Convex.IsFace`). The points `y_σ` and sets
`A_σ` of Theorems 1.1, 2.1 and 2.2 are functions on `Face P`, the finite type of nonempty faces of
`P`, `P` itself included. In Theorem 1.1 the paper gives points and sets for the proper faces
only; `theorem_1_1` takes families on all of `Face P`, with no condition on the points of `P` and
with the sets of `P` empty (`hAP`), so that the covering condition at `σ = P` reads
`P ⊆ ⋃_{τ ≠ P} A_τ^{(j)}` as in the paper, and its conclusion states that the faces found are
proper. The colors `1, …, k + 1` are `Fin (k + 1)`. Theorems 2.1 and 2.2 refer to the point `y_P`
of the face `P`, which is `NonemptyFace.top hne` for the hypothesis `hne : P.Nonempty`. A set is
open in `P` when its preimage in the subtype `P` is open. A Sperner–Shapley labeling is a map
`f : E k → Face P` with `f v ⊆ supp(v)` for the vertices `v` of `T`; its values at other points
are not used.

**`d`-intervals.** A `d`-interval (`IsDInterval d h`) is a nonempty union of at most `d` pairwise
disjoint closed bounded intervals, single points allowed. A hypergraph of `d`-intervals is a
finite family `F : Finset (Set ℝ)`, and `τ(F) > k` is `¬ Pierces k F`: no set of at most `k`
reals meets every member of `F`. The collection `M` of Theorem 1.3 with `|M ∩ F_i| ≤ 1` is
encoded by an injective color assignment: members `h_0, …, h_{m-1}` with `h_j ∈ F_{c(j)}` for
pairwise distinct `c(j)`, pairwise disjoint as sets, so that a set lying in two families is
counted once. This encoding is confirmed by the author.

**Separated `d`-intervals.** `IsSepDInterval d h` says `h = [a_0, b_0] ∪ ⋯ ∪ [a_{d-1}, b_{d-1}]`
with `t < a_t ≤ b_t < t + 1`; the component `[a_t, b_t]` is the paper's `h^{t+1} ⊂ (t, t + 1)`.

**Matching numbers.** Hypergraphs in Section 4 are Mathlib's `Hypergraph V` on a finite type `V`,
with the fractional matchings, weights, matching number and partiteness of the vendored PaperLib
modules. `ν*(H)` is the largest weight of a fractional matching, so Lemma 4.2 (`lemma_4_2`)
bounds the weight of the given perfect fractional matching from below, and Theorem 4.1
(`theorem_4_1_partite`) bounds the weight of every fractional matching by `(d − 1) ν(H)`. Lemma 4.2
assumes that every edge has at most `d` vertices. In Theorem 1.2, `ν(H)` enters as a bound `ν` on
the size of every family of pairwise disjoint members of `F`.

**The sets `A^i_T`.** Indices are `0`-based: `psum x j = x_0 + ⋯ + x_{j-1}` and
`slot x j = (psum x j, psum x (j + 1))` for `j ∈ Fin (k + 1)`. The sets `simplexSet G T`
(`T ⊆ [k+1]`) and `prodSet G T` (`T ∈ [k+1]^d`) are subsets of the ambient coordinate spaces; for
a hypergraph of `d`-intervals in `(0, 1)` (after the rescaling `exists_affine_image_subset_Ioo`)
and of separated `d`-intervals they satisfy the covering conditions (`exists_mem_simplexSet`,
`exists_mem_prodSet`), the face conditions (`subset_of_mem_simplexSet`, `pos_of_mem_prodSet`),
`A_T = ∅` for `|T| > d` (`card_le_of_mem_simplexSet`), and are open (`isOpen_simplexSet`,
`isOpen_prodSet`). The polytope `(Δ_k)^d` is `prodSimplex d k` in the Euclidean space
`ℝ^{[d] × [k+1]}`, and the family indexed by its nonempty faces is `faceSet`: the set
`(Δ_k)^d ∩ A^i_T` for the vertex `{v(T)}` and `∅` for every other face. Likewise `Δ_k` is
`simplexP k` in `ℝ^{k+1}`, and `simplexFaceSet` is `Δ_k ∩ A^i_T` for the face `Δ^T = faceOf T`
and `∅` for every other face; `exists_balanced_simplex` is the step of the proof of Theorem 1.3(1)
that applies the colorful KKMS theorem to this family, with the barycenters `b(T)` as the points
`y_σ`.

## Differences from the paper

**Theorem 1.1, the cone of a face.** The paper defines `C_σ` as the union of the rays from `0`
that meet `σ`. When `0` lies on the boundary of `P`, a proper face `σ` contains `0`, every ray
meets it, and `C_σ = ℝ^k`; with that reading the statement does not hold: for
`P = [0, 1] ⊂ ℝ`, `y_{0}^{(j)} = 5`, `y_{1}^{(j)} = 1` and any admissible sets, no convex
combination of the chosen points is `0`. `theorem_1_1` reads `C_σ` as the positive hull
`{t • x | t ≥ 0, x ∈ σ}` (`cone`), which is the paper's cone for faces not containing `0`, in
particular for every proper face when `0` is an interior point of `P`, and keeps the hypothesis
`0 ∈ P`. This reading is confirmed by the author.

**Theorem 1.2.** The separated half (`theorem_1_2_sep`) assumes `d ≥ 2`, as the paper implicitly
does (Theorem 4.1, used in its proof, is stated for `d ≥ 2`); for `d = 1` the printed bound
`(d² − d) ν(H)` is `0`. This convention is confirmed by the author.

**Theorem 1.3(2).** The printed statement sets `F = ⋃_{i=1}^{k+1} F_i` and assumes `τ(F_i) > kd`
for `i ∈ [k+1]`; the formalization uses the intended `F = ⋃_{i=1}^{kd+1} F_i` with `τ(F_i) > kd`
for all `i ∈ [kd+1]` (`theorem_1_3_2`), as in the proof, and assumes `d ≥ 2`, as Theorem 4.1
does. This reading is confirmed by the author.

**Theorem 4.1.** `theorem_4_1` assumes that `H` has no empty edge (`HasNonemptyEdges`), as the
paper implicitly does; Mathlib's `Hypergraph` admits the empty edge, on which a fractional
matching is unconstrained. This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Bárány's colorful Carathéodory theorem for arbitrary subsets of ℝᵈ. A point common to their d + 1 convex hulls lies in the convex hull of a transversal. The proof reduces to Theorem 3.1. | `colorful_caratheodory_sets` | [`ArbitraryColors.lean`](ColorfulKomiya/ArbitraryColors.lean) |
| Colorful polytopal KKMS theorem, general form | `TopComb.Polytope.colorful_komiya` | [`Polytope/ColorfulKomiya.lean`](../../lib/TopComb/Polytope/ColorfulKomiya.lean) |
| The general form for sets open in `P` | `TopComb.Polytope.colorful_komiya_isOpen` | [`Polytope/ColorfulKomiya.lean`](../../lib/TopComb/Polytope/ColorfulKomiya.lean) |
| Theorem 2.2 for any target point and vertex map | `TopComb.Polytope.exists_mem_convexHull_image` | [`Polytope/ColorfulKomiya.lean`](../../lib/TopComb/Polytope/ColorfulKomiya.lean) |
| Face-preserving self-maps of polytopes are surjective | `TopComb.Polytope.surjOn_of_mem_minimalFace` | [`Polytope/Surjective.lean`](../../lib/TopComb/Polytope/Surjective.lean) |
| Carathéodory's theorem for any point of `conv X` | `remark_3_2_point` | [`ColorfulCaratheodory.lean`](ColorfulKomiya/ColorfulCaratheodory.lean) |
| Füredi's bound for every rank `r ≥ 1` | `TopComb.fracMatchingWeight_le_of_rank_le` | [`Combinatorics/Furedi.lean`](../../lib/TopComb/Combinatorics/Furedi.lean) |
| Shapley's KKMS theorem (*On balanced games without side payments*, 1973) for a closed cover of the simplex. At a common point, nonnegative coalition weights give every player total weight one. In addition, at most as many coalitions as players receive positive weight; this bound is proved here. | `closed_kkms`, `closed_kkms_balanced_subfamily`, `colorful_closed_kkms` | [`BalancedCoalitions.lean`](ColorfulKomiya/BalancedCoalitions.lean) |
| Scarf's theorem, derived from the KKMS theorem as in Shapley's paper: a balanced game without side payments has a nonempty core. | `core_nonempty_of_isBalancedGame` | [`BalancedGames.lean`](ColorfulKomiya/BalancedGames.lean) |
| Aharoni–Berger–Briggs–Segal-Halevi–Zerbib ([Theorem 6.8](https://arxiv.org/abs/2011.01053)). On a product of simplices, `bm(n,n₁,…,n_d) ≤ ad(n;n₁,…,n_d)` for positive side sizes. | `RainbowKKM.theorem_6_8` | [`AdmissibleSubfamilies.lean`](ColorfulKomiya/AdmissibleSubfamilies.lean) |
| Ichiishi's dual closed-cover condition gives a common point for a balanced subfamily. The simplex barycenter belongs to the convex hull of their barycenters. The bound of at most as many coalitions as players, and positive weights, come from the closed KKMS theorem above. | `dual_closed_kkms_balanced_subfamily`, `ichiishi_dual_kkms` | [`DualCoalitions.lean`](ColorfulKomiya/DualCoalitions.lean) |

The general form of the colorful polytopal KKMS theorem holds for a polytope `P` with
`dim P ≤ m` in any finite-dimensional real inner product space, with `m + 1` colors, points and
closed sets for every nonempty face (`P` included), points in the faces and any target point
`p ∈ P`. Theorem 1.1 is its instance with the points rescaled into the faces, `p = 0` and empty
sets for `P`, and Theorem 2.1 its instance with one color repeated. In
`exists_mem_convexHull_image` the vertices of the triangulation may be sent to any points of their
minimal faces, and the target point is any point of `P`. A continuous self-map of a polytope that
maps every point into its minimal face is onto (`surjOn_of_mem_minimalFace`). `remark_3_2_point`
is Carathéodory's theorem for any point of `conv X`, from Remark 3.2 by translation.

**Füredi's rank bound.** The paper cites Füredi's bound `ν(H) ≥ ν*(H)/(d − 1 + 1/d)` for
hypergraphs of rank `d ≥ 2` (Theorem 4.1). The library proves it for every rank `r ≥ 1` with
nonempty edges (`TopComb.fracMatchingWeight_le_of_rank_le` in
[`Furedi.lean`](../../lib/TopComb/Combinatorics/Furedi.lean)), by the fractional local-ratio
argument of Chan and Lau in the form of Parekh and Pritchard (arXiv:1604.00322, §2);
`theorem_4_1` is its case `d ≥ 2`.

**Kaiser's second bound.** `pierces_of_no_projectivePlane`
([`NoProjectivePlane.lean`](ColorfulKomiya/NoProjectivePlane.lean)) proves the sharper
bound of Kaiser's paper for `d`-intervals: if `d ≥ 3` and there is no projective plane of order `d − 1`, then
`(d² − d) ν` points suffice. `exists_disjoint_of_no_projectivePlane` is its colorful form. Both use
Füredi's theorem on fractional matchings and projective planes
(`TopComb.fracMatchingWeight_le_of_no_projectivePlane` in
[`FurediProjectivePlanes.lean`](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean)).

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* the vendored PaperLib modules on hypergraph matchings and fractional matchings, with Füredi's
  bound for partite hypergraphs `Hypergraph.IsPartite.fracMatchingWeight_le_of_matchingNum_le`
  ([`Combinatorics/Hypergraph/`](../../lib/Vendor/PaperLib/Combinatorics/Hypergraph/), with
  their imports
  [`Optimization/IntegerProgramming/`](../../lib/Vendor/PaperLib/Optimization/IntegerProgramming/)
  and the vendored cslib modules [`CslibFrontier/`](../../lib/Vendor/CslibFrontier/) and
  [`Cslib/`](../../lib/Vendor/Cslib/); see the `NOTICE` files there).

* Füredi's bound for hypergraphs of bounded rank, `TopComb.fracMatchingWeight_le_of_rank_le`
  ([`Furedi.lean`](../../lib/TopComb/Combinatorics/Furedi.lean), checked by
  [`Audit/Furedi.lean`](../../lib/Audit/Furedi.lean)), and the bound that takes projective planes
  into account ([`FurediProjectivePlanes.lean`](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean),
  checked by [`Audit/FurediProjectivePlanes.lean`](../../lib/Audit/FurediProjectivePlanes.lean)).

* [`Surjective.lean`](../../lib/TopComb/Polytope/Surjective.lean),
  [`FineTriangulation.lean`](../../lib/TopComb/Polytope/FineTriangulation.lean),
  [`DerivedColoring.lean`](../../lib/TopComb/Polytope/DerivedColoring.lean),
  [`ColorfulKomiya.lean`](../../lib/TopComb/Polytope/ColorfulKomiya.lean)
  in `lib/TopComb/Polytope/`:
  surjectivity of face-preserving maps, fine triangulations of polytopes, colored derived
  subdivisions and the colorful polytopal KKMS theorem; they use the derived subdivisions of
  [`PLMfd/Derived.lean`](../../lib/TopComb/PLMfd/Derived.lean), the triangulations of
  [`PLMfd/Polyhedron.lean`](../../lib/TopComb/PLMfd/Polyhedron.lean), the interpolation of
  [`FairDivision/Interpolation.lean`](../../lib/TopComb/FairDivision/Interpolation.lean), the
  bound `card_le_affineDim_add_one` of
  [`Polytope/Pebbles.lean`](../../lib/TopComb/Polytope/Pebbles.lean) and TauCeti's Brouwer
  fixed point theorem. `scripts/verify.sh` builds, audits
  ([`Audit/PolytopeKomiya.lean`](../../lib/Audit/PolytopeKomiya.lean)) and replays these modules.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also builds, audits and replays the
library modules listed under "Dependencies", and builds and replays the vendored hypergraph,
linear-programming and cslib modules that the package imports.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
ColorfulKomiya.lean      root module; imports the files below
ColorfulKomiya/ArbitraryColors.lean             Arbitrary color classes in colorful Carathéodory
ColorfulKomiya/Defs.lean        `ℝ^k`, cones, faces
ColorfulKomiya/Theorem11.lean   Theorem 1.1 and its version for open sets
ColorfulKomiya/Komiya.lean      Theorems 2.1 (with open sets) and 2.2
ColorfulKomiya/Barany.lean      the polytope, points and sets of the proof of Theorem 3.1
ColorfulKomiya/ColorfulCaratheodory.lean   Theorem 3.1 and Remark 3.2
ColorfulKomiya/DIntervals.lean      d-intervals, piercing, the points p_x(j), the sets A_T
ColorfulKomiya/Matchings.lean       fractional matchings, Lemma 4.2, Theorem 4.1 (partite half)
ColorfulKomiya/ProductSimplex.lean  the polytope (Δ_k)^d, its vertex faces, the sets A_T on faces
ColorfulKomiya/Separated.lean       Theorem 1.3(2), Theorem 1.2 (separated half)
ColorfulKomiya/SimplexFaces.lean    the simplex Δ_k, its faces, the sets A_T on faces
ColorfulKomiya/General.lean         Theorem 1.3(1), Theorem 1.2 (first half), Theorem 4.1 (rank)
ColorfulKomiya/NoProjectivePlane.lean  Kaiser's bound without a projective plane of order d − 1
Audit.lean               statements and axiom checks
scripts/verify.sh        verification of this package
ColorfulKomiya/BalancedCoalitions.lean          Closed KKMS covers
ColorfulKomiya/BalancedGames.lean               The core of a balanced game
ColorfulKomiya/AdmissibleSubfamilies.lean       Rainbow KKM on products
ColorfulKomiya/DualCoalitions.lean              Ichiishi's dual KKMS theorem
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

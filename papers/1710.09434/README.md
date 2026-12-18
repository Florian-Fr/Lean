# Chromatic numbers of stable Kneser hypergraphs via topological Tverberg-type theorems

> F. Frick, *Chromatic numbers of stable Kneser hypergraphs via topological Tverberg-type
> theorems*, Int. Math. Res. Not. IMRN 2020 (2020), no. 13, 4037–4061,
> [arXiv:1710.09434](https://arxiv.org/abs/1710.09434).

This package formalizes the stable and `3`-stable Kneser chromatic-number theorems, the
stable-family colorability-defect bounds, their transversal and alternating-set consequences, and
the box-complex and deleted-join results. It includes Hell's theorem for matchings, paths and
cycles, Engström's criterion, the non-prime-power remarks after Theorems 4.6 and 4.7, the comparison
of the two defects, and Lemma 5.1 for linear representation spheres and finitistic mod-`p`
cohomology spheres. The remaining statements are listed under “Not formalized”.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`StableKneser`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2.1 | `theorem_2_1` | [`Basic.lean`](StableKneser/Basic.lean) |
| Theorem 2.2 (Alon–Frankl–Lovász, cited) | `theorem_2_2` | [`Basic.lean`](StableKneser/Basic.lean) |
| Theorem 3.1 | `theorem_3_1` | [`Basic.lean`](StableKneser/Basic.lean) |
| Lemma 3.2 | `lemma_3_2`, `lemma_3_2_stretched` | [`Basic.lean`](StableKneser/Basic.lean) |
| Theorem 3.3, matching constraints (Hell, cited) | `theorem_3_3_matching` | [`Basic.lean`](StableKneser/Basic.lean) |
| Theorem 3.3, paths (Hell, cited) | `theorem_3_3_paths`, `TopComb.tverbergCx_avoidLinearForest` | [`GraphConstraints.lean`](StableKneser/GraphConstraints.lean), [`GraphTverberg.lean`](../../lib/TopComb/Tverberg/GraphTverberg.lean) |
| Theorem 3.3, cycles and paths (Hell, cited) | `theorem_3_3_cycles`, `TopComb.tverbergCx_avoidDegreeTwo` | [`GraphConstraints.lean`](StableKneser/GraphConstraints.lean), [`HellCycles.lean`](../../lib/TopComb/Tverberg/HellCycles.lean) |
| Theorem 3.4 (Blagojević–Matschke–Ziegler, cited) | `theorem_3_4` | [`Basic.lean`](StableKneser/Basic.lean) |
| Lemma 3.5 (Alishahi–Hajiabolhassan, cited) | `lemma_3_5` | [`Reduction.lean`](StableKneser/Reduction.lean) |
| Theorem 3.6 | `theorem_3_6` | [`Main.lean`](StableKneser/Main.lean) |
| Theorem 3.8 | `theorem_3_8`, `TopComb.familyChromatic_threeStable_kSets` | [`Main.lean`](StableKneser/Main.lean), [`ThreeStable.lean`](../../lib/TopComb/Kneser/ThreeStable.lean) |
| Theorem 3.10 | `theorem_3_10` | [`Main.lean`](StableKneser/Main.lean) |
| Corollary 3.11 | `corollary_3_11`, `familyChromatic_alternating_stable_kSets` | [`Main.lean`](StableKneser/Main.lean), [`Alternating.lean`](StableKneser/Alternating.lean) |
| Theorem 4.1 (Kříž, cited) | `theorem_4_1`, `theorem_4_1_chromatic` | [`Main.lean`](StableKneser/Main.lean) |
| Theorem 4.2 | `theorem_4_2`, `theorem_4_2_chromatic` | [`Main.lean`](StableKneser/Main.lean) |
| Theorem 4.3 | `theorem_4_3`, `theorem_4_3_chromatic` | [`Main.lean`](StableKneser/Main.lean) |
| Lemma 4.5 | `lemma_4_5` | [`Main.lean`](StableKneser/Main.lean) |
| Theorem 4.6 | `theorem_4_6`, `theorem_4_6_chromatic` | [`Main.lean`](StableKneser/Main.lean) |
| Remark after Theorem 4.6 | `remark_after_4_6`, `remark_after_4_6_not_bound` | [`Obstructions.lean`](StableKneser/Obstructions.lean) |
| Remark after Theorem 4.6, `tcd² − cd²` unbounded | `tcd_two_sub_cd_two`, `exists_tcd_two_sub_cd_two` | [`Defects.lean`](StableKneser/Defects.lean) |
| Remark after Theorem 4.6, a triangulated `d`-ball | `exists_ball_tcd_two_sub_cd_two` | [`DefectBall.lean`](StableKneser/DefectBall.lean) |
| Theorem 4.7 | `theorem_4_7`, `theorem_4_7_chromatic` | [`Main.lean`](StableKneser/Main.lean) |
| Remark after Theorem 4.7 | `remark_after_4_7` | [`Obstructions.lean`](StableKneser/Obstructions.lean) |
| Theorem 4.8 (Engström, cited) | `theorem_4_8`, `TopComb.tverbergCx_engstrom` | [`GraphConstraints.lean`](StableKneser/GraphConstraints.lean), [`GraphTverberg.lean`](../../lib/TopComb/Tverberg/GraphTverberg.lean) |
| Theorem 4.9 | `theorem_4_9`, `TopComb.not_familyColorable_stable_of_tcdWitness` | [`Main.lean`](StableKneser/Main.lean), [`StableDefect.lean`](../../lib/TopComb/Kneser/StableDefect.lean) |
| Corollary 4.10 | `corollary_4_10`, `TopComb.familyChromatic_stable_kSets` | [`Main.lean`](StableKneser/Main.lean), [`StableDefect.lean`](../../lib/TopComb/Kneser/StableDefect.lean) |
| Lemma 5.1 (Volovikov, cited), finitistic cohomology spheres | `lemma_5_1_cohomologySphere` | [`Volovikov.lean`](StableKneser/Volovikov.lean), [`SphereIndex.lean`](../../lib/TopComb/Volovikov/SphereIndex.lean) |
| Lemma 5.1 (Volovikov, cited), linear representation spheres | `lemma_5_1`, `TopComb.exists_eq_zero_of_representation` | [`Box.lean`](StableKneser/Box.lean), [`Volovikov/Representation.lean`](../../lib/TopComb/Volovikov/Representation.lean) |
| Theorem 5.2 | `theorem_5_2`, `theorem_5_2_not_colorable`, `theorem_5_2_chromatic` | [`Box.lean`](StableKneser/Box.lean) |
| Example 5.3, chromatic and affine assertions | `example_5_3_chromatic`, `example_5_3_affine` | [`Box.lean`](StableKneser/Box.lean) |
| Example 5.3, prime-power obstruction | `example_5_3_no_map` | [`Box.lean`](StableKneser/Box.lean) |
| Example 5.3, non-prime-power maps, `c ≥ 3` | `example_5_3_map`, `example_5_3_map_iff` | [`Box.lean`](StableKneser/Box.lean) |
| Theorem 5.4 | `theorem_5_4` | [`DeletedJoin.lean`](StableKneser/DeletedJoin.lean) |

**Not formalized:** Remarks 3.7 and 4.4,
which cite other results; and the existence of continuous maps in Example 5.3 for `r` with two
distinct prime divisors and `c = 2`, which needs an equivariant map on the deleted join beyond
Özaydin's existence theorem for free complexes (the library's maps from the deleted product,
through that theorem, need a target `W_r^{⊕d}` with `d ≥ 1`, and the lift to the deleted join adds
one dimension, so they give `c ≥ 3`; see “Example 5.3 for `c = 2`” below). Conjecture 3.9 is a
proposition only. Conjecture 4.11 is not stated, following the counterexamples of
H. R. Daneshpajouh in [arXiv:2203.03019](https://arxiv.org/abs/2203.03019).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `KG^r(F)` and its chromatic number | `TopComb.FamilyColorable`, `TopComb.familyChromatic` | [`Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| Uniform, stable, almost stable, and transversal families | `TopComb.kSets`, `TopComb.IsStable`, `TopComb.IsAlmostStable`, `TopComb.IsTransversal` | [`Stable.lean`](../../lib/TopComb/Kneser/Stable.lean) |
| Ordinary colorability defect | `TopComb.colorabilityDefect`, `TopComb.colorabilityDefectOn` | [`ColorabilityDefect.lean`](../../lib/TopComb/Kneser/ColorabilityDefect.lean) |
| Topological colorability defect | `TopComb.TcdWitness` | [`Defect.lean`](../../lib/TopComb/Kneser/Defect.lean) |
| Restriction of a family | `TopComb.restrictFamily` | [`Restriction.lean`](../../lib/TopComb/Kneser/Restriction.lean) |
| Alternating union | `alternatingClass`, `IsAlternatingStableUnion` | [`Alternating.lean`](StableKneser/Alternating.lean) |
| Box complex and hypergraph colorings | `TopComb.boxSpace`, `TopComb.HypergraphColorable`, `TopComb.hypergraphChromatic` | [`Box.lean`](../../lib/TopComb/Kneser/Box.lean) |
| `𝔖_r`-map to `W_r^{⊕c} ∖ {0}` | `TopComb.IsSrMap`, `TopComb.W`, `TopComb.Wne` | [`Defs.lean`](../../lib/TopComb/Basic/Defs.lean), [`Rep.lean`](../../lib/TopComb/Basic/Rep.lean) |
| Deleted join | `TopComb.deletedJoin` | [`DeletedJoinConstraint.lean`](../../lib/TopComb/Kneser/DeletedJoinConstraint.lean) |
| Conjecture 3.9 | `Conjecture_3_9` | [`Basic.lean`](StableKneser/Basic.lean) |
| Faces of `Δ_N` with no edge of a graph `G` | `TopComb.Cx.avoidEdges` | [`GraphTverberg.lean`](../../lib/TopComb/Tverberg/GraphTverberg.lean) |
| The constraint complex `Ind(G □ K_r)` | `TopComb.graphBoxCx`, `TopComb.IndCx.indCx`, `TopComb.IndCx.boxGraph` | [`GraphTverberg.lean`](../../lib/TopComb/Tverberg/GraphTverberg.lean), [`GraphConstraint.lean`](../../lib/TopComb/Tverberg/GraphConstraint.lean) |

**Ground sets and complexes.** A family on `n` ground elements is a set of finite subsets of
`Fin n`. A `Cx N` is a complex on `N + 1` labelled ambient vertices, represented by its nonempty
faces. Vertices unused by the complex remain available in the ambient simplex. The complex
`Cx.ofMissing F` consists of the nonempty sets containing no member of `F`.

**Chromatic bounds.** The assertion `χ ≥ ⌈a/(r - 1)⌉` is expressed by the nonexistence of
a `c`-coloring whenever `(r - 1) * c < a`, or by `a ≤ (r - 1) * familyChromatic r F`.
Exact chromatic numbers use natural-number division, `(a + r - 2) / (r - 1)`.

**Topological defect.** `TcdWitness r F w` records a complex on `N + 1 ≥ n` ambient vertices
and a continuous map to `ℝ^d` with no `r`-fold coincidence on disjoint faces, satisfying
`w + (r - 1) * (d + 1) ≤ N + 1`. The extra vertices are free vertices of the complex defined
by `F`. This represents a lower bound on the defect without choosing a maximum.

**Alternation.** The two classes in `IsAlternatingStableUnion r ℓ σ` are the even and odd
ranks of the increasing enumeration of `σ`. Each has `ℓ` elements; they are disjoint and their
union is `σ`. Stability uses cyclic distance in the original ground set.

**The box complex.** `boxSpace r H` uses nonnegative barycentric coordinates with disjoint
row supports and total mass one. Every partial transversal of the row supports must extend to
an edge of `H`; this gives the faces of the complete multipartite hypergraphs in the paper's
definition. The symmetric group permutes rows. `W r c` is the sum-zero row representation,
and `Wne r c` removes the zero vector. `IsSrMap` records continuity on the domain, membership
in the target and equivariance under the full symmetric group.

**Graph constraints.** `TverbergCx r d L` says that every continuous map `L → ℝ^d` has `r` pairwise
disjoint faces of `L` whose images meet. A disjoint union of paths is an acyclic graph
(`SimpleGraph.IsAcyclic`) of maximum degree at most two, and a vertex-disjoint union of cycles and
paths is a graph of maximum degree at most two. In Theorem 4.8, `N²(v)` is the set of vertices
`u ≠ v` not adjacent to `v` with a common neighbour.

**Connectivity.** `TopologicalSpace.IsConnBelow m X` expresses `(m - 1)`-connectivity,
with `m = 0` meaning nonemptiness. This includes the degree `-1` case in Theorem 5.2.

**Cohomology spheres.** In [`TopComb.Volovikov`](../../lib/TopComb/Volovikov/CohomologySphere.lean),
`AcyclicThrough k X n` means that ordinary singular cohomology over the field `k` has rank
one in degree zero and vanishes in degrees `1` through `n`. This is equivalent to nonemptiness
and vanishing reduced homology through `n`. The predicate `IsCohomologySphere k Y n` requires
rank one in degrees zero and `n` and vanishing elsewhere for `n > 0`. For `n = 0` the rank in
degree zero is two. A space is `TopComb.Cech.Finitistic` if every open cover has an open
refinement with finite-dimensional nerve.

## Differences from the paper

**Theorem 2.1.** The printed vertex hypothesis reads “at most
`N = (r - 1)(d + 1) + 1`”. The declaration `theorem_2_1` uses the intended lower threshold,
as in Corollary 4.7 of arXiv:1607.01003 and the application to Theorem 2.2. Its parameter `N`
is the ambient simplex dimension, so there are `N + 1` vertices. This reading is confirmed
by the author.

**Theorem 3.4.** The printed conclusion does not state that each `σ_i` meets each `C_j` in at
most one vertex; `theorem_3_4` includes this condition, as in Blagojević–Matschke–Ziegler and
in the proof of Theorem 3.10. This reading is confirmed by the author.

**Theorems 4.1–4.3, Lemma 4.5 and the chromatic forms of Theorems 4.6–4.7.** The family is
assumed not to contain the empty set, as the paper implicitly does. The declarations are
`theorem_4_1`, `theorem_4_2`, `theorem_4_3`, their chromatic variants, `lemma_4_5`,
`theorem_4_6_chromatic` and `theorem_4_7_chromatic`. This convention is confirmed by the author.

**Theorem 4.2.** The printed restriction in the product argument uses intersections `F ∩ E`.
The definition `TopComb.restrictFamily` uses members of the original family contained in `E`,
renumbered in their induced order, so that a coloring of the original family restricts to it.
This reading is confirmed by the author.

**Lemma 4.5 and Theorems 4.6–4.7.** The paper defines the topological defect as a maximum.
`lemma_4_5` constructs a witness of size equal to the ordinary defect; `theorem_4_6` and
`theorem_4_7` apply to every `TcdWitness`, without requiring a maximum to exist.
This convention is confirmed by the author.

**The comparison of the two defects.** The paper takes the missing faces of a triangulated
`d`-ball embedded in `ℝ^d`; the equality `cd² = n - 2(d + 1)` uses two disjoint facets of the
ball. `tcd_two_sub_cd_two` proves `tcd² ≥ n - (d + 1)` and `cd² = n - 2(d + 1)` for every complex
of dimension at most `d` with two disjoint faces of size `d + 1` and a continuous map to `ℝ^d`
that maps disjoint faces to disjoint sets, which covers every triangulated ball with two disjoint
facets. `exists_tcd_two_sub_cd_two` gives, for every `d ≥ 1`, two disjoint `d`-simplices placed
apart in `ℝ^d`, where the difference is `d + 1`. This reading is confirmed by the author.
`exists_ball_tcd_two_sub_cd_two` gives a triangulated `d`-ball for every `d ≥ 1`: the staircase
triangulation of `Δ^{d-1} × [0, 3]` on `4d` vertices, whose realization is homeomorphic to the
closed unit ball of the Euclidean space `ℝ^d` (`StairBall.nonempty_homeomorph_closedBall`). Its
faces have at most `d + 1` vertices, two of its facets are disjoint, and it embeds in `ℝ^d` by a
linear map, so again `tcd² ≥ 4d - (d + 1)` and `cd² = 4d - 2(d + 1)`.

**Lemma 5.1, cohomology spheres.** `lemma_5_1_cohomologySphere` uses mod-`p` singular
cohomology, a nonempty source and a finitistic paracompact Hausdorff target. This includes
compact Hausdorff targets and paracompact Hausdorff targets of finite covering dimension.
Only the target must lack a global fixed point. The cohomology groups alone cannot suffice
for arbitrary spaces. For nontrivial `G` and `n > 0`, the free space `EG × Sⁿ` has the
cohomology of `Sⁿ` and receives an equivariant map from the contractible space `EG`
([`cohomologySphere_counterexample`](../../lib/TopComb/Volovikov/InfiniteExample.lean)).
This reading is confirmed by the author.

**Lemma 5.1.** Lemma 5.1 is formalized for linear representation spheres: `lemma_5_1` takes
`Y = S(V)` for a real representation `V` of dimension `n + 1` without nonzero fixed vectors
(equivalently, without fixed points on `S(V)`), and an `n`-connected space `X` in place of
`H̃^i(X; ℤ/p) = 0` for `i ≤ n`; `X` need not be fixed-point free, and `G` is any elementary
abelian `p`-group. A `G`-map to `S(V)` is encoded as a `G`-map to `V` without zeros. This reading is
confirmed by the author.

**Example 5.3.** The printed affine and continuous-map targets are `W_r^{⊕c} ∖ {0}`;
`example_5_3_affine`, `example_5_3_no_map`, `example_5_3_map` and `example_5_3_map_iff` use the
intended `W_r^{⊕(c-1)} ∖ {0}`.
This reading is confirmed by the author. The statements assume `r ≥ 2` (for
`example_5_3_no_map` through `IsPrimePow r`); for `r = 1` the singleton edges admit no proper
coloring. The two map obstructions also assume `c ≥ 2`; for `c = 1` the box complex is empty.
This convention is confirmed by the author.

**Example 5.3 for `c = 2`.** For `c = 2` the box complex is the deleted join `[r]^{*r}` and the
target is `W_r ∖ {0} ≃ S^{r-2}`. Its free cells are the top cells with at most one empty part and
the `(r - 2)`-cells with exactly one empty part; the latter form `r` orbits, indexed by the missing
vertex `v`, and their boundaries lie in the singular part. Take the affine map `(tᵢ − 1/r)ᵢ` on
the singular part. An equivariant extension changes it on the free `(r - 2)`-cells by one degree
`a_v` for each orbit. A top cell with one empty part has exactly two free facets, in orbits
`v ≠ w`, so `|a_v| = |a_w|`; a top cell whose parts are all singletons then has degree
`±1 + ∑_v ±a_v`, which is odd for even `r`, so it does not extend. For even `r` with two distinct
prime divisors, a map therefore has to differ from the affine map on the singular part, and its
existence is not settled here.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Uniform-family defect for every ground-set size | `TopComb.colorabilityDefect_kSets` | [`UniformDefect.lean`](../../lib/TopComb/Kneser/UniformDefect.lean) |
| Topological witnesses for almost stable families | `TopComb.tcdWitness_almost_colorabilityDefect` | [`AlmostDefect.lean`](../../lib/TopComb/Kneser/AlmostDefect.lean) |
| Matching constraints in dimension zero and larger simplices | `TopComb.tverbergCx_avoidMatching` | [`HellMatching.lean`](../../lib/TopComb/Tverberg/HellMatching.lean) |
| Graph constraints for every simplex of dimension at least `(r - 1)(d + 1)` | `TopComb.tverbergCx_avoidGraph`, `TopComb.tverbergCx_avoidPaths`, `TopComb.tverbergCx_avoidDegreeTwo` | [`GraphTverberg.lean`](../../lib/TopComb/Tverberg/GraphTverberg.lean), [`HellCycles.lean`](../../lib/TopComb/Tverberg/HellCycles.lean) |
| No `𝔖_r`-map from a deleted join with graph constraints to `W_r^{⊕k} ∖ {0}` | `TopComb.not_exists_srMap_deletedJoin_avoidEdges` | [`GraphTverberg.lean`](../../lib/TopComb/Tverberg/GraphTverberg.lean) |
| Connectivity of `Ind(G □ K_q)` for paths, for graphs of maximum degree two and `q ≥ 5`, and for Engström's graphs | `TopComb.IndCx.isConnBelow_indCx_boxGraph_of_paths`, `TopComb.IndCx.isConnBelow_indCx_boxGraph_of_maxDeg_two`, `TopComb.IndCx.isConnBelow_indCx_boxGraph_of_engstrom` | [`HellPaths.lean`](../../lib/TopComb/Tverberg/HellPaths.lean), [`HellCycles.lean`](../../lib/TopComb/Tverberg/HellCycles.lean), [`Engstrom.lean`](../../lib/TopComb/Tverberg/Engstrom.lean) |
| Ambient linear map from a hypergraph coloring | `TopComb.exists_linear_boxMap_of_colorable` | [`Box.lean`](../../lib/TopComb/Kneser/Box.lean) |
| Affine deleted-join obstruction in every uniformity | `TopComb.not_exists_affine_J_map_Wne` | [`CompleteBox.lean`](../../lib/TopComb/Kneser/CompleteBox.lean) |
| Vector-space extension for finite group representations | `TopComb.exists_deletedJoinMap` | [`DeletedJoinMap.lean`](../../lib/TopComb/Kneser/DeletedJoinMap.lean) |

## Dependencies

The cohomology-sphere form of Lemma 5.1 uses
[`TopComb.Volovikov.SphereIndex`](../../lib/TopComb/Volovikov/SphereIndex.lean).
The Serre edge bound gives `i_G(X) ≥ n + 2` while `i_G(Y) = n + 1`. An equivariant
map would imply `i_G(X) ≤ i_G(Y)`. The index calculation includes dimension zero.

This package requires [`lib/`](../../lib/README.md) and
[`papers/1607.01003`](../1607.01003/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Kneser.Sarkaria` for the generalized Sarkaria implication and its chromatic bound
  (`exists_tverberg_of_kgColorable`, `le_familyChromatic_of_noCoincidence`), and
  `TopComb.ColoredTverberg.Main` for the optimal colored Tverberg theorem
  (`optimal_colored_tverberg_simplex`);
* `TopComb.Por.StretchedConverse` and `TopComb.Kneser.Stretched` for the colorful-partition
  characterization of the stretched sequence (`occurs_stretchedPts_iff`,
  `exists_isColorfulTuple_of_imagesMeet_affMap_stretched`);
* the stable-family modules of `TopComb.Kneser` for the chromatic and defect bounds
  (`familyChromatic_kSets`, `familyChromatic_two_stable_kSets`,
  `familyChromatic_almost_transversal_kSets`, `not_familyColorable_of_colorabilityDefect`,
  `not_familyColorable_of_tcdWitness`, `not_familyColorable_transversal_of_tcdWitness`,
  `stableKneserBound_mul`);
* `TopComb.Connectivity` and `TopComb.Tverberg.HellMatching` for the matching constraint
  (`tverbergCx_avoidMatching`), and `TopComb.Tverberg.GraphConstraint`,
  `TopComb.Tverberg.Engstrom`, `TopComb.Tverberg.HellPaths`, `TopComb.Tverberg.GraphTverberg` and
  `TopComb.Tverberg.HellCycles` for graph constraints (`tverbergCx_avoidGraph`,
  `tverbergCx_engstrom`, `tverbergCx_avoidLinearForest`, `tverbergCx_avoidDegreeTwo`);
* `TopComb.Kneser.StableDefect` and `TopComb.Kneser.ThreeStable` for Theorems 4.9, 3.8 and
  Corollary 4.10;
* `TopComb.Kneser.Box`, `TopComb.Kneser.CompleteBox` and `TopComb.Kneser.SphereTransfer` for
  the box complex and the deleted join (`le_hypergraphChromatic_of_box_connBelow`,
  `not_exists_affine_complete_boxMap`, `boxSpace_complete_eq_J`,
  `exists_deletedJoin_sphereMap`), with `TopComb.Volovikov.not_equivariant_of_isNConnected` for the
  prime-power representation obstruction and `TopComb.exists_eq_zero_of_representation` for Lemma
  5.1;
* `TopComb.Volovikov.Ozaydin` and `TopComb.Basic.Rep` for the continuous prime-power obstruction
  of Example 5.3 (`TopComb.not_exists_srMap_of_isPrimePow`, `TopComb.exists_srMap_SW_iff`);
* `TopComb.AKS.Ozaydin`, `TopComb.Spaces.Deleted` and `TopComb.Spaces.JoinLift` for the
  continuous maps of Example 5.3 when `r` is not a prime power, through Özaydin's existence
  theorem (`TopComb.AKS.exists_srMap_X_Wne_of_not_isPrimePow_of_one_le`, `TopComb.X_eq_PiSet`,
  `TopComb.exists_srMap_Sigma_of_Pi`);
* `IntersectionPatterns.example_4_11`, through the packages for arXiv:1502.00947 and
  arXiv:2612.02152, for the non-prime-power remarks;
* the vendored Schrijver theorem and colorful Carathéodory theorem in `PaperLib`, with
  provenance and licenses in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library audits
`Audit/Kneser.lean`, `Audit/HellCycles.lean` and `Audit/VolovikovSphere.lean`. It replays
the cohomology-sphere modules, the shared stable-family, matching,
graph-constraint, box-complex, and deleted-join modules and the vendored Schrijver closure.
The replay uses [`KernelReplay.lean`](KernelReplay.lean), which calls the installed
`leanchecker` implementation's `replayFromImports` directly for each module, avoiding repeated
search-path scans. Each module runs in a separate process; `REPLAY_JOBS` sets the number of
parallel replay processes and defaults to `1`. The driver is not imported by any mathematical
module.
[`verification.log`](verification.log) is the output of a run.

## Layout

```text
StableKneser/Basic.lean             cited results and the colorful sequence
StableKneser/Reduction.lean         the prime-factor reduction
StableKneser/Alternating.lean       alternating unions of stable sets
StableKneser/Main.lean              stable, transversal, and defect bounds
StableKneser/Obstructions.lean      the non-prime-power remarks
StableKneser/Volovikov.lean         Lemma 5.1 for cohomology spheres
StableKneser/Box.lean               Representation spheres and the box-complex theorem
StableKneser/DeletedJoin.lean       the free sphere map on a deleted join
StableKneser/GraphConstraints.lean  Hell's and Engström's graph constraints
StableKneser/Defects.lean           the comparison of the two defects
StableKneser/DefectBall.lean        a triangulated ball for the comparison of the two defects
Audit.lean                          statements and axiom checks
KernelReplay.lean                   kernel replay of one module, run by scripts/verify.sh
scripts/verify.sh                   verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). Vendored code has its provenance
and license notices in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE). The Lean code was written
by AI coding agents under the direction of Florian Frick. Its correctness is checked by machine
(build, axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

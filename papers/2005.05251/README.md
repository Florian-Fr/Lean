# The topological Tverberg problem beyond prime powers

> F. Frick, P. Soberón, *The topological Tverberg problem beyond prime powers*,
> [arXiv:2005.05251](https://arxiv.org/abs/2005.05251).

The formalization of version 2 covers Corollary 1.2, the tools of Section 2, Theorem 3.1 and Theorem 1.1
in the cases of Section 3 (`q` or `q + 1` a prime power, or `2q + 1` a prime, in particular all
`2 ≤ q ≤ 33`), the reduction of Section 4 (Lemma 4.1 to Theorem 4.5), Claims 5.2, 5.6 and
Corollary 5.3 of Section 5, and Theorems 6.1 and 6.2. Version 2 opens with an erratum by the
authors on the proof of Theorem 1.1, which is therefore formalized in the cases of Section 3 (see
"Differences from the paper"); the rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`BeyondPrimePowers`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, `q` or `q + 1` a prime power | `theorem_1_1_of_isPrimePow`, `theorem_1_1_of_isPrimePow_succ` | [`Section3.lean`](BeyondPrimePowers/Section3.lean) |
| Theorem 1.1, `2q + 1` a prime | `theorem_1_1_of_prime` | [`Section3.lean`](BeyondPrimePowers/Section3.lean) |
| Theorem 1.1, `2 ≤ q ≤ 33` | `theorem_1_1_of_le_33`, `theorem_1_1_of_isKnownCase`, `isKnownCase_of_le_33` | [`Section3.lean`](BeyondPrimePowers/Section3.lean) |
| Corollary 1.2 | `corollary_1_2` | [`Birch/Corollary12.lean`](BeyondPrimePowers/Birch/Corollary12.lean) |
| Lemma 2.1 (Matoušek, cited) | `TopComb.isConnBelow_join` | [`Connectivity/Join.lean`](../../lib/TopComb/Connectivity/Join.lean) |
| Lemma 2.2 (Björner, cited) | `TopComb.isConnBelow_poly_sup` | [`Connectivity/GlueComplex.lean`](../../lib/TopComb/Connectivity/GlueComplex.lean) |
| Theorem 2.3 (Dold, cited) | `TopComb.exists_eq_zero_of_freeRepresentation` | [`Volovikov/FreeRepresentation.lean`](../../lib/TopComb/Volovikov/FreeRepresentation.lean) |
| Corollary 2.4 | `corollary_2_4` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| Theorem 3.1 (Vučić–Živaljević, cited) | `theorem_3_1` | [`Section3.lean`](BeyondPrimePowers/Section3.lean) |
| Lemma 4.1 | `lemma_4_1` | [`JoinConnectivity.lean`](BeyondPrimePowers/JoinConnectivity.lean) |
| Remark 4.2 | `remark_4_2` | [`JoinConnectivity.lean`](BeyondPrimePowers/JoinConnectivity.lean) |
| Theorem 4.3 | `theorem_4_3` | [`Section4.lean`](BeyondPrimePowers/Section4.lean) |
| Corollary 4.4 | `corollary_4_4`, `exists_disjoint_shift` | [`Section4.lean`](BeyondPrimePowers/Section4.lean) |
| Theorem 4.5, the bound | `theorem_4_5_le` | [`Section4.lean`](BeyondPrimePowers/Section4.lean) |
| Claim 5.2 | `claim_5_2`, `linStablePre_eq_bot_or_isConnBelow` | [`Section5.lean`](BeyondPrimePowers/Section5.lean) |
| Corollary 5.3 | `corollary_5_3`, `exists_stable_superset_card` | [`Section5.lean`](BeyondPrimePowers/Section5.lean) |
| Claim 5.6 | `claim_5_6` | [`Section5.lean`](BeyondPrimePowers/Section5.lean) |
| Theorem 6.1 | `theorem_6_1_of`, `theorem_6_1` | [`Section6.lean`](BeyondPrimePowers/Section6.lean) |
| Theorem 6.2 | `theorem_6_2_of`, `theorem_6_2` | [`Section6.lean`](BeyondPrimePowers/Section6.lean) |

**Not formalized:** Theorem 1.1 for the other `q` (recorded as `Theorem11 q d`; see "Differences
from the paper"); the statement of
Theorem 4.5 that the value `q` is attained, which with Corollary 4.4 would give Theorem 1.1 for
every `q`; Theorem 5.1 and Claim 5.7, since a computation of simplicial homology over `𝔽₂` and `𝔽₃`
(outside Lean) gives `H̃₃(C_p^a) ≠ 0` for `a ≥ 5` in all computed cases (for instance `p = 13`,
`q = 2`, `a = 5`), so `C_p^a` is not `(a − 2)`-connected there (for `a ≤ 4` the computed homology
vanishes up to degree `a − 2`); Claims 5.4 and 5.5, which serve only Theorem 5.1 (by the same
computation, for `k = q − 1` and `a ≥ 5` the computed complexes `T_m^{a−1}` have `H̃₁ ≠ 0`);
Conjecture 6.3, which is open (recorded as the definition `Conjecture_6_3`); and the remarks in
prose (the optimal colored Tverberg theorem in Section 3, the remarks on Kozlov and on
Kühnel–Lassmann in Section 5, the choice of parameters after Theorem 6.1).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Property (i) of §4 | `IsShiftInvariant` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| Independent set, property (ii) of §4 | `IsIndependent` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| The join `Σ^{*(n+1)}` | `joinPow`, `TopComb.iJoin` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| `Σ^{*(n+1)}` in coordinates | `joinCoords` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| Property (iii) of §4 | `DiagonalProperty` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| The statement of Theorem 1.1 | `Theorem11` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| The statement of Corollary 1.2 | `Corollary12`, `graphSkeleton`, `threeCycle`, `Surrounds` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| Conjecture 6.3 | `Conjecture_6_3` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| The cases of §3 | `IsKnownCase` | [`Section3.lean`](BeyondPrimePowers/Section3.lean) |
| `q`-stable sets | `IsLinStable`, `IsCycStable` | [`Section5.lean`](BeyondPrimePowers/Section5.lean) |
| `L_r^a`, `L_r` and their translates | `linStablePre` | [`Section5.lean`](BeyondPrimePowers/Section5.lean) |
| `C_p^a` | `cycStablePre` | [`Section5.lean`](BeyondPrimePowers/Section5.lean) |
| `(Δ_n)^{*p}` and the map `Φ` of Theorem 4.3 | `TopComb.SimplexJoin`, `TopComb.simplexJoinTestMap` | [`Tverberg/JoinTestMap.lean`](../../lib/TopComb/Tverberg/JoinTestMap.lean) |

**Connectivity.** `IsConnBelow m X` means that `X` is `(m − 1)`-connected; in particular `m = 0`
means that `X` is nonempty. The paper's "`s`-connected" for an integer `s ≥ −1` is
`IsConnBelow (s + 1)`. The connectivity of a complex is that of its realization
(`S.Realization`), and that of a precomplex `P` on `ℕ` (Section 5) is that of its polyhedron
`TopComb.Nerve.Poly P` in the full simplex on `ℕ`.

**Complexes on `[p]`.** A complex `Σ` on `[p]` is an `AbstractSimplicialComplex (Fin p)`; its
faces are nonempty, so "the set `{j | v ∈ σⱼ}` is a face of `Σ`" reads "is a face of `Σ` or
empty". The shift `j ↦ j + 1` is `finRotate p`, and `ℤ/p` is `Subgroup.zpowers (finRotate p)`.

**Property (iii).** `DiagonalProperty S n d` is stated on `joinCoords S n`, the image of
`|Σ^{*(n+1)}|` in `Fin p → Fin (n + 1) → ℝ` under its coordinates `z j v` (the weight of the
label `j` at the vertex `v` of `Δ_n`), with `ℤ/p` acting by `TopComb.tupAct`. The two spaces are
homeomorphic, and `diagonalProperty_of_isConnBelow` derives property (iii) from the connectivity of
the realization itself. This convention is confirmed by the author.

**Section 5.** `linStablePre q a lo hi` is the complex of `q`-stable subsets of `{lo, …, hi}` that
extend to a `q`-stable subset of `{lo, …, hi}` with at least `a` elements. The paper's `L_r^a` is
`linStablePre q a 1 r`, its translate `L_r^a + s` is `linStablePre q a (1 + s) (r + s)`
(`linStablePre_add`), and `L_r` is `linStablePre q 0 1 r`. The complex `C_p^a` (`cycStablePre`)
has the vertices `1, …, p` for the elements of `ℤ/p`.

## Differences from the paper

**Theorem 1.1.** Version 2 of the paper opens with an erratum by the authors: additional details
are needed in the proof of Claim 5.4, on which Theorem 1.1 rests through Theorem 5.1, while the
reduction of Section 4 is unaffected. The formalization proves Theorem 1.1 in the cases that
Section 3 proves by other arguments: for `q` or `q + 1` a prime power
(`theorem_1_1_of_isPrimePow`, `theorem_1_1_of_isPrimePow_succ`) and for `2q + 1` a prime
(`theorem_1_1_of_prime`), in particular for all `2 ≤ q ≤ 33` (`theorem_1_1_of_le_33`; the next
values of `q` outside these cases are 34, 38, 45, 55, 57 and 62). These statements need only
`q ≥ 1` and hold for every `d`. For the other `q` the statement is recorded as `Theorem11 q d`; it
is Conjecture 5.5 of arXiv:1510.07984 (P. V. M. Blagojević, F. Frick, G. M. Ziegler). This
correction is confirmed by the author.

**Corollary 1.2.** `corollary_1_2` proves the statement `Corollary12 q` for every `q ≥ 2`. The
proof differs from the printed one, which derives the corollary from Theorem 1.1 for `d = 2`
through the reduction of Schöneborn and Ziegler: it uses winding parity in the plane and does not
use Theorem 1.1, so it covers also the `q` for which Theorem 1.1 is open. For `q = 1` the
statement holds because a point of the single `3`-cycle surrounds it. A drawing of `K_{3q}` is a
map on the `1`-skeleton `graphSkeleton (3q − 1)` of `Δ_{3q−1}`, continuous there, and the
`3`-cycle on a set `T` of three vertices is embedded if the map is injective on `threeCycle T`, the three edges of
`T`. A `3`-cycle `C` surrounds `y` (`Surrounds`) if `y` lies on `C` or in the bounded component of
the complement of `C`, that is, in the closed disc bounded by `C`: the printed proof gives a common
point of the images of these discs, and Birch's theorem for straight-line drawings is stated with
convex hulls that share a point. The `q` vertex-disjoint `3`-cycles are `q` pairwise disjoint sets
of three vertices. These readings are confirmed by the author.

**Lemma 2.1.** The paper prints `conn K ∗ L = conn K + conn L + 2`. The library statement
`TopComb.isConnBelow_join` is the inequality `conn K ∗ L ≥ conn K + conn L + 2`, for finite
complexes, which is what the paper uses. This correction is confirmed by the author.

**Lemma 2.2.** `TopComb.isConnBelow_poly_sup` is stated for the polyhedra of two subcomplexes of a
common complex and `n ≥ 0`. For `n = −1` the printed statement says that the union of two nonempty
complexes is nonempty; the Lean statement does not cover this case. This convention is confirmed by
the author.

**Theorem 2.3 and Corollary 2.4.** `TopComb.exists_eq_zero_of_freeRepresentation` holds for every
`n`-connected space with a continuous action of the group, not only for simplicial complexes, and
for representations of dimension at most `n + 1`. Likewise `corollary_2_4` holds for every
`((p − 1)n − 1)`-connected space with a continuous `ℤ/p`-action.

**Theorem 3.1.** The vertices `v₁, …, v_{(p−1)(d+1)+1}` are `0, …, (p − 1)(d + 1)`, so the pair
`v_{2j−1}, v_{2j}` is `2j, 2j + 1` for `0 ≤ j < (p − 1)(d + 1)/2`, and `σ_{i+1}` is
`σ (finRotate p i)`. This convention is confirmed by the author.

**Lemma 4.1.** The paper assumes that `Σ` is `(p/q - c)`-connected. `lemma_4_1` represents
this by a natural number `m`, `IsConnBelow m S.Realization`, and the integer inequality
`p ≤ q * (m - 1 + c)`. The hypothesis `c*q + (c - 2)*q^2*(d + 1) ≤ p` also uses integer
subtraction. Its parameters are natural numbers, with `q ≥ 1`, and its conclusion is
`IsConnBelow (p*(d + 1) + 1)` for the iterated join. This convention is confirmed by the author.

**Remark 4.2.** The paper states that `(p/q - o(p))`-connectivity suffices for sufficiently
large `p`. `remark_4_2` fixes `q`, `d` and `n`, quantifies over a real function `e` with
`e =o[Filter.atTop] (fun p : ℕ => (p : ℝ))`, and gives the conclusion eventually in `p`,
uniformly over finite complexes and natural connectivity bounds `m` satisfying
`(p : ℝ) / q - e p ≤ (m : ℝ) - 1`. This reading is confirmed by the author.

**Corollary 4.4.** The statement assumes `q < p`, as the proof of Corollary 4.4 does ("since
`p > q` is prime"). This convention is confirmed by the author.

**Theorem 4.5.** The paper states that for every sufficiently large prime `p` the maximal size of
an independent set in a `ℤ/p`-invariant `(p/q − o(p))`-connected complex on `[p]` is `q`.
`theorem_4_5_le` is the bound that its proof shows: for every `e = o(p)`, eventually in `p`, such a
complex (with the connectivity in the form of Remark 4.2) has no independent set of more than `q`
elements. That the value `q` is attained is listed under "Not formalized". This convention is
confirmed by the author.

**Claim 5.2.** `linStablePre_eq_bot_or_isConnBelow` holds for every interval `{lo, …, hi}`, and
`claim_5_2` for every `r`, not only `r ≥ q`.

**Corollary 5.3.** `corollary_5_3` assumes `q, r ≥ 1`; the paper fixes `q ≥ 2` and `r ≥ q` in
Section 5. For `⌊r/(2q−1)⌋ = 0` the printed statement is "`(−2)`-connected", which is no condition,
and the Lean statement asks that `L_r` be nonempty.

**Claim 5.6.** The paper fixes `r ≥ q` in Section 5; `claim_5_6` holds for every `a` and every
`r ≥ 1`.

**Theorems 6.1 and 6.2.** The printed statements rest on Theorem 1.1. `theorem_6_1_of` and
`theorem_6_2_of` derive them from Theorem 1.1 for `q` in the dimensions `d + c` and `d + q(d+1)`,
for every `q ≥ 2` (Theorem 6.1) and every `q` (Theorem 6.2), and `theorem_6_1`, `theorem_6_2` are
the printed statements for the `q` of Section 3 (`IsKnownCase q`, in particular `2 ≤ q ≤ 33`).
This correction is confirmed by the author.

## Beyond the paper

The proof of Corollary 1.2 uses winding parity. Finite matching bounds give component labels at
viewpoints with no surrounding packing. The majority of the vertex transports satisfies a local
triangle identity. Summing over a disk mesh then contradicts the one full turn along its boundary.

| Result | Lean | File |
| --- | --- | --- |
| Property (iii) from the connectivity of `Σ^{*(n+1)}` | `diagonalProperty_of_isConnBelow` | [`Basic.lean`](BeyondPrimePowers/Basic.lean) |
| Faces with meeting images from a `ℤ/p`-space | `TopComb.exists_imagesMeet_of_cyclic` | [`Tverberg/JoinTestMap.lean`](../../lib/TopComb/Tverberg/JoinTestMap.lean) |
| Corollary 1.2 with the common point off the entire drawing and strictly inside every triangle | `corollary_1_2_strict` | [`Birch/Corollary12.lean`](BeyondPrimePowers/Birch/Corollary12.lean) |
| Winding number of an embedded three-cycle | `Birch.Drawing.triangleIndex_eq_winding`, `Birch.Drawing.triangleIndex_odd_iff` | [`Birch/EdgeLabels.lean`](BeyondPrimePowers/Birch/EdgeLabels.lean) |
| Transport of edge labels and exclusion of an induced five-cycle in a link | `Birch.Drawing.vertexTransport_square`, `Birch.Drawing.no_link_fiveCycle` | [`Birch/EdgeLabels.lean`](BeyondPrimePowers/Birch/EdgeLabels.lean) |
| Switching a largest odd-triangle packing to obtain a matching bound | `Birch.EdgeLabel.exists_switch_no_matching` | [`Birch/MatchingCompletion.lean`](BeyondPrimePowers/Birch/MatchingCompletion.lean) |
| Component labels from a matching bound via Tutte's theorem | `Birch.EdgeLabel.exists_componentLabels` | [`Birch/ComponentLabels.lean`](BeyondPrimePowers/Birch/ComponentLabels.lean) |
| Lift and component data at a point without a surrounding packing | `Birch.Drawing.exists_viewpoint_labels` | [`Birch/WindingMatching.lean`](BeyondPrimePowers/Birch/WindingMatching.lean) |
| Birch (1959), a partition of 3n labeled planar points into n triples whose convex hulls meet | `planar_triples` | [`Birch/PlanarTriples.lean`](BeyondPrimePowers/Birch/PlanarTriples.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Connectivity`: the joins `iJoin` and their connectivity (`isConnBelow_iJoin_const`,
  `isConnBelow_join`), the gluing lemma `isConnBelow_poly_sup`, cones and polyhedra
  (`isConnBelow_poly_of_isCone`, `Nerve.Poly`);
* `TopComb.Prime.Cyclic` (Dold's theorem for `ℤ/p` acting by shift,
  `exists_eq_zero_of_cyclic_map`) and `TopComb.Volovikov.FreeRepresentation`;
* `TopComb.Tverberg.JoinTestMap`: the join test map and `exists_imagesMeet_of_cyclic`;
* `TopComb.Spaces.CycleJoin`: the configuration space `CycSpace` of Theorem 3.1 and its
  connectivity `isConnBelow_poly_cycPre_of_le`;
* `TopComb.Tverberg`: `TverbergAt`, `tverbergAt_of_isPrimePow`, `tverbergAt_of_le_isPrimePow`,
  `not_tverbergAt_of_lt` and the constraint method `exists_tverberg_of_unavoidable`;
* `TopComb.Planar` for continuous winding and the Jordan index theorem, using TauCeti's
  circle degree, radial projection of the punctured plane, and Schoenflies theorem;
* Mathlib's Hall theorem for completing a larger matching to odd triangles and its Tutte theorem
  for the component labels;
* vendored PaperLib for `IsConnBelow` and simplicial group actions (see
  [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE)), and TauCeti for abstract simplicial complexes and
  their realizations.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library audits
`Audit/JoinTestMap.lean` and `Audit/PlanarWinding.lean` and replays the corresponding
library modules. [`KernelReplay.lean`](KernelReplay.lean) calls `leanchecker`'s
`replayFromImports` for one module at a time. [`verification.log`](verification.log) is the output
of a run.

## Layout

```
BeyondPrimePowers/Basic.lean             Corollary 2.4, properties (i)–(iii), Theorem11, Corollary12
BeyondPrimePowers/JoinConnectivity.lean  Lemma 4.1 and Remark 4.2
BeyondPrimePowers/Section3.lean          Theorem 3.1, Theorem 1.1 in the cases of Section 3
BeyondPrimePowers/Section4.lean          Theorem 4.3, Corollary 4.4, Theorem 4.5
BeyondPrimePowers/Section5.lean          Claims 5.2, 5.6, Corollary 5.3
BeyondPrimePowers/Section6.lean          Theorems 6.1 and 6.2
BeyondPrimePowers/Birch/Drawing.lean      paths and embedded triangle boundaries
BeyondPrimePowers/Birch/EdgeLabels.lean   winding number and transport identities
BeyondPrimePowers/Birch/FinitePacking.lean   disjoint packings and binary edge labels
BeyondPrimePowers/Birch/SixVertices.lean     exchange cases for a triangle and three spare vertices
BeyondPrimePowers/Birch/Normalization.lean   switching and local edge choices
BeyondPrimePowers/Birch/SelectedMatching.lean  the matching selected from a largest triangle packing
BeyondPrimePowers/Birch/MatchingExchange.lean  local exchanges in a larger matching
BeyondPrimePowers/Birch/MatchingCompletion.lean  completion by Hall's theorem
BeyondPrimePowers/Birch/ComponentLabels.lean  component labels from Tutte's theorem
BeyondPrimePowers/Birch/WindingMatching.lean  application to the winding labels of a drawing
BeyondPrimePowers/Birch/LabelComparison.lean  finite majority for two component labelings
BeyondPrimePowers/Birch/LocalDrawing.lean     neighborhoods of the drawing
BeyondPrimePowers/Birch/LocalTransport.lean   majority transport in a neighborhood
BeyondPrimePowers/Birch/LocalParity.lean     triangle and cell identities for majority transport
BeyondPrimePowers/Birch/GridParity.lean      telescoping over the grid
BeyondPrimePowers/Birch/DiskMesh.lean        off-trace representatives and boundary parity
BeyondPrimePowers/Birch/Exterior.lean        angle change along the exterior loop
BeyondPrimePowers/Birch/Corollary12.lean     Corollary 1.2 and the strict form
BeyondPrimePowers.lean                   package imports
Audit.lean                               statements and axiom checks
KernelReplay.lean                        kernel replay driver for one module
scripts/verify.sh                        verification of this package
BeyondPrimePowers/Birch/PlanarTriples.lean      Birch partitions of arbitrary planar point lists
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

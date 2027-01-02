# New bounds on the boxicity of Kneser graphs

> L. S. Chandran, S. K. Sahoo, *New bounds on the boxicity of Kneser graphs*,
> [arXiv:2611.17183](https://arxiv.org/abs/2611.17183).

Only the lower-bound half of the paper is formalized: Theorem 1.2 and Corollary 1.3, with
Definitions 1.1 and 2.1, Observation 2.2 and Section 3. For `k ≥ 2` and `n ≥ 2k + 1` the
intersection dimension of the Kneser graph `K(n,k)` with respect to graphs without induced cycles of
length `4` is `n − 2k` (Theorem 1.2), and the boxicity of `K(n,k)` is at least `n − 2k`
(Corollary 1.3). The upper bounds for the boxicity in Theorems 1.4 and 1.5, the other half of the
paper, are not formalized.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`KneserBoxicity`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.2 | `theorem_1_2` | [`Main.lean`](KneserBoxicity/Main.lean) |
| Theorem 1.2, other classes of `C₄`-free graphs | `theorem_1_2_of_subset` | [`Main.lean`](KneserBoxicity/Main.lean) |
| Corollary 1.3 | `corollary_1_3`, `corollary_1_3_of_isBoxRepresentation` | [`Main.lean`](KneserBoxicity/Main.lean) |
| Section 2, `box(G) = dim_INT(G)` | `boxicity_eq` | [`Preliminaries.lean`](KneserBoxicity/Preliminaries.lean) |
| Section 2, `cov_𝒜(G)` as an intersection dimension | `coveringNumber_eq` | [`Preliminaries.lean`](KneserBoxicity/Preliminaries.lean) |
| Observation 2.2 | `observation_2_2` | [`Preliminaries.lean`](KneserBoxicity/Preliminaries.lean) |
| Lemma 3.1 | `lemma_3_1` | [`UpperBound.lean`](KneserBoxicity/UpperBound.lean) |
| Theorem 3.2 (Greene, cited) | `theorem_3_2` | [`Preliminaries.lean`](KneserBoxicity/Preliminaries.lean) |
| Lemma 3.3 | `lemma_3_3` | [`Preliminaries.lean`](KneserBoxicity/Preliminaries.lean) |
| Lemma 3.4 | `lemma_3_4` | [`LowerBound.lean`](KneserBoxicity/LowerBound.lean) |

**Not formalized:** Theorems 1.4 and 1.5 (upper bounds for the boxicity and the threshold dimension
of `K(2k + t, k)`), which use bounds for the order dimension of two levels of the Boolean lattice
from the literature, and Definition 2.3, Observations 2.4 and 2.5 and Lemma 4.1 on threshold graphs,
which lead to these two theorems. The bounds of other authors quoted in Section 1 are not formalized
either.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Kneser graph `K(n,k)` | `K` | [`Preliminaries.lean`](KneserBoxicity/Preliminaries.lean) |
| Kneser graph of a finite type | `SimpleGraph.kneserGraph` | [`Vendor/PaperLib/Combinatorics/SimpleGraph/Kneser.lean`](../../lib/Vendor/PaperLib/Combinatorics/SimpleGraph/Kneser.lean) |
| boxicity | `TopComb.Boxicity.boxicity`, `TopComb.Boxicity.IsBoxRepresentation` | [`Boxicity/Interval.lean`](../../lib/TopComb/Boxicity/Interval.lean) |
| interval graph | `TopComb.Boxicity.IsIntervalGraph` | [`Boxicity/Interval.lean`](../../lib/TopComb/Boxicity/Interval.lean) |
| `C₄`-free, `2K₂`-free | `TopComb.Boxicity.IsC4Free`, `TopComb.Boxicity.IsTwoK2Free` | [`Boxicity/Interval.lean`](../../lib/TopComb/Boxicity/Interval.lean) |
| intersection dimension (Definition 1.1) | `TopComb.Boxicity.intersectionDim` | [`Boxicity/IntersectionDimension.lean`](../../lib/TopComb/Boxicity/IntersectionDimension.lean) |
| covering number (Definition 2.1) | `TopComb.Boxicity.coveringNumber` | [`Boxicity/IntersectionDimension.lean`](../../lib/TopComb/Boxicity/IntersectionDimension.lean) |

**Boxicity.** `boxicity G` is the least `d` for which there are nonempty boxes `[a_v, b_v] ⊆ ℝ^d`,
one for each vertex, such that two different vertices are adjacent if and only if their boxes
intersect. In `ℝ^0` all boxes intersect, so complete graphs have boxicity `0`, as in the paper.
`corollary_1_3_of_isBoxRepresentation` is Corollary 1.3 for box representations: if `K(n,k)` is the
intersection graph of boxes in `ℝ^d`, then `d ≥ n − 2k`.

**Minima.** The boxicity, the intersection dimension and the covering number are infima of sets of
natural numbers, and the infimum of the empty set is `0` in Lean. The library proves that the sets
are not empty: every graph on a finite vertex set has a box representation
(`TopComb.Boxicity.exists_isBoxRepresentation`), and it is an intersection of graphs in `𝒜` if `𝒜`
contains all complete graphs without one edge (`TopComb.Boxicity.exists_eq_iInf`). The empty
intersection is the complete graph and the empty union is the graph without edges.

**Classes of graphs.** A class `𝒜` is given by the set of its graphs on the vertex set at hand. In
Observation 2.2, where two vertex sets occur, it is a family of such sets that is closed under the
deletion of vertices and under isomorphisms. The conditions of Definitions 1.1 and 2.1 on `𝒜` are
hypotheses of the statements that need them. An induced subgraph is Mathlib's
`SimpleGraph.IsIndContained`.

## Differences from the paper

**Lemma 3.4.** The statement is the printed one. The formal proof applies the theorem of Lovász to
`K(n, k + 1)`, in place of a direct application of Theorem 3.2: each set with `k + 1` elements gets
the colour of a graph that contains an edge `{A, B}` with `A ∪ B` equal to this set. The library
derives the theorem of Lovász from Theorem 3.2 and Lemma 3.3 with Greene's proof.

**Lemma 3.3.** The collection of points is a family `x_1, …, x_N`, and every hyperplane through the
origin contains `x_i` for fewer than `d` indices `i`.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Boxicity/`: boxicity, interval graphs, intersection dimension and covering number;
* `TopComb/Kneser/GeneralPositionCover.lean`: Greene's proof of Kneser's conjecture with points in
  general position on a sphere;
* `TopComb/BorsukUlamOpenClosedCovers.lean`: Greene's theorem on covers of a sphere by open or
  closed sets;
* `Vendor/PaperLib/Combinatorics/SimpleGraph/Kneser.lean`: the Kneser graph.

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
KneserBoxicity/Preliminaries.lean    definitions, Section 2, Theorem 3.2, Lemma 3.3
KneserBoxicity/UpperBound.lean       Lemma 3.1
KneserBoxicity/LowerBound.lean       Lemma 3.4
KneserBoxicity/Main.lean             Theorem 1.2, Corollary 1.3
Audit.lean                           statements and axiom checks
scripts/verify.sh                    verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

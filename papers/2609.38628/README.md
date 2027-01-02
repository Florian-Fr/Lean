# A rainbow partition theorem for trees and connected maximin share allocations of chores

> M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, Z. Lonc, P. Rzążewski, *A rainbow partition
> theorem for trees and connected maximin share allocations of chores*,
> [arXiv:2609.38628](https://arxiv.org/abs/2609.38628).

The package formalizes the rainbow partition theorem for trees in both forms, the existence of
connected maximin share allocations of chores on trees and its converse, the inward partitions and
common weights behind the proof, the sharpness results for paths and cycles, the packing
counterpart for goods with connected maximin share allocations of goods, and the characterization
of the graphs with rainbow partitions as the triangular cacti (Sections 1–7). The remaining
results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`RainbowTrees`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, rainbow partition theorem | `theorem_1_1` | [`Rainbow.lean`](RainbowTrees/Rainbow.lean) |
| Theorem 1.2, edge-color form | `theorem_1_2` | [`Rainbow.lean`](RainbowTrees/Rainbow.lean) |
| Theorem 1.3(a), connected MMS allocations | `theorem_1_3_a`, `theorem_1_3_a_strong` | [`Chores.lean`](RainbowTrees/Chores.lean) |
| Theorem 1.3(b), the converse | `theorem_1_3_b` | [`Chores.lean`](RainbowTrees/Chores.lean) |
| Theorem 1.4, inward partitions | `theorem_1_4` | [`Inward.lean`](RainbowTrees/Inward.lean) |
| Proposition 2.2, equivalence of the forms | `proposition_2_2`, `proposition_2_2_covering` | [`Rainbow.lean`](RainbowTrees/Rainbow.lean) |
| Proposition 2.4, nonempty pieces | `proposition_2_4`, `proposition_2_4_edges` | [`Rainbow.lean`](RainbowTrees/Rainbow.lean) |
| Corollary 3.1, balanced splitting | `corollary_3_1` | [`Inward.lean`](RainbowTrees/Inward.lean) |
| Corollary 3.2, integer splitting | `corollary_3_2` | [`Inward.lean`](RainbowTrees/Inward.lean) |
| Theorem 4.2, common weights | `theorem_4_2` | [`Inward.lean`](RainbowTrees/Inward.lean) |
| Lemma 4.5, compatibility of the labels | `TopComb.TreePartitions.IsTreeOrder.label_compatible` | [`TreePartitions/CommonWeights.lean`](../../lib/TopComb/TreePartitions/CommonWeights.lean) |
| Theorem 4.7 (Gale, cited) | `TopComb.FairDivision.colorful_kkm` | [`FairDivision/KKM.lean`](../../lib/TopComb/FairDivision/KKM.lean) |
| Proposition 5.1, one additional edge | `proposition_5_1`, `proposition_5_1_partitions` | [`Sharpness.lean`](RainbowTrees/Sharpness.lean) |
| Proposition 5.2, paths and words | `proposition_5_2` | [`Words.lean`](RainbowTrees/Words.lean) |
| Corollary 5.3, orderings as subsequences | `corollary_5_3` | [`Words.lean`](RainbowTrees/Words.lean) |
| Proposition 5.5, cycles | `proposition_5_5_i`, `proposition_5_5_ii`, `proposition_5_5_iii` | [`Cycles.lean`](RainbowTrees/Cycles.lean) |
| Lemma 6.1, exactly `n` bundles | `lemma_6_1`, `lemma_6_1_empty`, `lemma_6_1_allocations` | [`Chores.lean`](RainbowTrees/Chores.lean) |
| Lemma 6.3, costs of a partition | `lemma_6_3` | [`Chores.lean`](RainbowTrees/Chores.lean) |
| Proposition 6.4, packing for goods | `proposition_6_4` | [`Goods.lean`](RainbowTrees/Goods.lean) |
| Section 6.3, MMS allocations of goods on trees | `proposition_6_4_goods` | [`GoodsAllocations.lean`](RainbowTrees/GoodsAllocations.lean) |
| Lemma 7.1, graphs with a long cycle | `lemma_7_1`, `lemma_7_1_properties` | [`LongCycles.lean`](RainbowTrees/LongCycles.lean) |
| Lemma 7.2, blocks and long cycles | `lemma_7_2` | [`Cacti.lean`](RainbowTrees/Cacti.lean) |
| Lemma 7.3, properties of triangular cacti | `lemma_7_3_rainbow`, `lemma_7_3_packing` | [`Characterization.lean`](RainbowTrees/Characterization.lean) |
| Theorem 7.4, characterization | `theorem_7_4` | [`Characterization.lean`](RainbowTrees/Characterization.lean) |
| Section 7.3, chores on triangular cacti | `theorem_7_4_chores`, `IsRainbow.isMMSAllocation` | [`Characterization.lean`](RainbowTrees/Characterization.lean), [`Chores.lean`](RainbowTrees/Chores.lean) |
| Section 7.3, goods on triangular cacti | `theorem_7_4_goods` | [`GoodsAllocations.lean`](RainbowTrees/GoodsAllocations.lean) |

Lemma 4.5 is stated for one fixed linear extension of the ancestor order; see "Edges and labels"
below. The second sentence of Corollary 5.3, Theorem 1.2 for paths, is a case of `theorem_1_2`.

**Not formalized:**

* Lemma 2.1 (i) and (ii), standard facts on trees. The library contains versions of (iii) and (iv)
  without the quotient tree: `exists_edges_of_partition` and `exists_componentPartition` in
  `TopComb.TreePartitions`.
* Lemma 2.3 (normalization), which the formal proof does not use, and whose first part includes
  statements about running times.
* Lemma 4.1 as a statement. Parts (i) and (ii) correspond to `awayCost_eq_add`,
  `IsTreeOrder.not_up_top` and `IsTreeOrder.up_branch` in `TopComb.TreePartitions`; part (iii) occurs
  inside the proof of `IsTreeOrder.exists_common_weights`.
* Lemma 4.4 as a statement; it is a step inside the proof of `IsTreeOrder.label_compatible`.
* Proposition 5.4, which rests on cited words that contain all orderings.
* Theorem 8.1 and Corollary 8.2, which are statements about running times.
* The remarks, examples and open problems, and the example of Section 5.4.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| connected set | `IsConnectedSet` | [`Defs.lean`](RainbowTrees/Defs.lean) |
| connected partition | `IsConnectedPartition` | [`Defs.lean`](RainbowTrees/Defs.lean) |
| allocation | `TopComb.TreePartitions.IsAllocation` | [`TreePartitions/RainbowPartition.lean`](../../lib/TopComb/TreePartitions/RainbowPartition.lean) |
| rainbow partition subordinate to partitions | `IsRainbow` | [`Defs.lean`](RainbowTrees/Defs.lean) |
| solution of an instance | `IsSolution` | [`Defs.lean`](RainbowTrees/Defs.lean) |
| monotone and additive costs | `IsMonotoneCost`, `additiveCost` | [`Chores.lean`](RainbowTrees/Chores.lean) |
| `MMS_i(T, n)` | `mms`, `maxCost` | [`Chores.lean`](RainbowTrees/Chores.lean) |
| connected and MMS allocation | `IsConnectedAllocation`, `IsMMSAllocation` | [`Chores.lean`](RainbowTrees/Chores.lean) |
| orientation, inward set | `TopComb.TreePartitions.Orientation`, `TopComb.TreePartitions.Orientation.IsInward` | [`TreePartitions/OrientedTrees.lean`](../../lib/TopComb/TreePartitions/OrientedTrees.lean) |
| partitions `Z_j` and `G_j` | `TopComb.TreePartitions.IsSplitting` | [`TreePartitions/OrientedTrees.lean`](../../lib/TopComb/TreePartitions/OrientedTrees.lean) |
| reversal cost `φ_w(ω, y)` | `TopComb.TreePartitions.reversalCost` | [`TreePartitions/OrientedTrees.lean`](../../lib/TopComb/TreePartitions/OrientedTrees.lean) |
| `MMS` for goods | `goodsMms`, `minValue` | [`GoodsAllocations.lean`](RainbowTrees/GoodsAllocations.lean) |
| MMS allocation of goods | `IsGoodsMMSAllocation` | [`GoodsAllocations.lean`](RainbowTrees/GoodsAllocations.lean) |
| label `Λ(P, J)` | `TopComb.TreePartitions.IsLabel` | [`TreePartitions/CommonWeights.lean`](../../lib/TopComb/TreePartitions/CommonWeights.lean) |
| edges of a color on a path | `colorClass` | [`Paths.lean`](RainbowTrees/Paths.lean) |
| ordering of the alphabet | `IsOrdering` | [`Words.lean`](RainbowTrees/Words.lean) |
| rainbow partition and packing property | `RainbowPartitionProperty`, `PackingProperty` | [`Defs.lean`](RainbowTrees/Defs.lean) |
| cycle of length at least four | `HasLongCycle` | [`LongCycles.lean`](RainbowTrees/LongCycles.lean) |
| block, triangular cactus | `IsBlock`, `IsTriangularCactus` | [`Cacti.lean`](RainbowTrees/Cacti.lean) |

**Partitions.** A partition of the vertex set is an element of `Finpartition (univ : Finset V)`,
whose parts are nonempty. Sets of vertices are finite sets, and edges are elements of `Sym2 V`.

**`MMS_i(T, n)`.** `maxCost κ P` is the supremum of the costs of the parts of `P`, and `mms G κ n`
is the infimum of `maxCost κ P` over the connected partitions with at most `n` parts;
`isGreatest_maxCost` and `isLeast_mms` show that they are a maximum and a minimum.

**Goods.** `goodsMms G u n` is the supremum of the least values over the connected partitions with
exactly `n` parts, and it is zero if there is no such partition (`isGreatest_goodsMms`,
`goodsMms_eq_zero`). A valuation satisfies `IsMonotoneCost`: it is a monotone set function with the
value zero on the empty set.

**Edges and labels.** Lemma 4.5 is stated in the ancestor order of a rooted tree, in which `y ≤ x`
means that `x` lies on the path from `y` to the root `r`, and every edge is represented by its
endpoint farther from the root. A leaf-elimination order of the paper is a linear extension of
this order, with the last remaining vertex as the root; the formal statement uses the linear
extension `toLinearExtension`. For a set `F` of edges, `partTop F r y` is the vertex closest to
the root in the `F`-part of `y`, so that two vertices are in the same part if and only if their
values agree. `IsLabel J y x` states that `x` is the first edge of `J` on the way from `y` to the
root, or the largest edge of `J` if there is none; this is the label `Λ(P, J)` of the `J`-part `P`
of `y`. The designated edge `b_F(Z)` is the edge above the part `Z`, and the largest edge of `F`
for the part of the root. Accordingly `label_compatible` has three cases: the label is an edge
inside the part, the edge above it, or the largest edge of `F` for the part of the root.

**Partitions `Z_j` and `G_j`.** The grouping `{0, …, s - 1} = G_1 ∪ ⋯ ∪ G_r` is given by the map `G`
that sends an index `c` to the part `Z_j` with `c ∈ G_j`. `IsSplitting` states that the partition is
connected and has at least two parts, and that every part `Z` is the image of `|Z|` indices.

**Proposition 5.1.** In the partition form the path is a graph `T` with an isomorphism to
`pathGraph (n + 1)`.

**Cycles.** A cycle with `n` vertices is a graph with an isomorphism to `cycleGraph n`, where `n ≥
3`; in Proposition 5.5 (iii) the number of vertices is `k²` with `k ≥ 2`.

**Theorem 1.1.** `RainbowConclusion T n` consists of both assertions of Theorem 1.1; it is the
conclusion of Theorem 1.3(b).

**Words.** A word is a list `w`, and its letters are the colors of the edges of the path on
`w.length + 1` vertices. An ordering is a list without repetitions that contains all letters, and
`List.Sublist` is the relation "is a subsequence of".

**Blocks.** A block is given by its set of vertices: a maximal set that induces a connected subgraph
and from which the deletion of a vertex leaves a connected or empty set.

## Differences from the paper

**Theorems 1.4 and 4.2, Corollaries 3.1 and 3.2.** The number `s` of the vertices is written `L + 1`
with `L ≥ 1`, and the indices `1, …, s - 1` are `c.succ` for `c : Fin L`. The weights of Theorem 4.2
are a function on `Sym2 W`, of which only the values on the edges are used.

**Theorem 1.3(a).** The assertion for prescribed partitions that attain the maximin shares is
`theorem_1_3_a_strong`; its last part states that the nonempty bundles can be chosen inside the
members of these partitions as well.

**Proposition 2.2.** The printed equivalence and the implication between the partition and the
covering statement are stated for the propositions `RainbowStatement`, `EdgeColorStatement` and
`CoveringStatement`. `isRainbow_iff_isSolution` is the version for a single family of partitions.

**Section 7.2, triangular cacti.** The graph with one vertex is a triangular cactus, as the paper's
remark on trees implies: `IsTriangularCactus` admits the block with one vertex if it is the whole
graph.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| partitions of a connected graph refined in a spanning tree | `exists_refinement_spanning` | [`Cycles.lean`](RainbowTrees/Cycles.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.TreePartitions`: the order of a rooted tree, common weights and inward partitions
  (`exists_common_weights_orientation`, `exists_inward_partition`), rainbow partitions
  (`exists_rainbow_of_partitions`), packings (`exists_connected_packing`) and partitions into
  components (`exists_componentPartition`);
* `TopComb.FairDivision.KKM`: the colorful KKM theorem of Gale (`colorful_kkm`);
* `TopComb.Combinatorics.LabeledTrees`: ancestors in rooted trees (`IsAncestor`).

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
RainbowTrees/Defs.lean               connected sets and partitions, rainbow partitions, properties
RainbowTrees/Rainbow.lean            Theorems 1.1 and 1.2, Propositions 2.2 and 2.4
RainbowTrees/Inward.lean             Theorems 1.4 and 4.2, Corollaries 3.1 and 3.2
RainbowTrees/Chores.lean             Theorem 1.3, Lemmas 6.1 and 6.3
RainbowTrees/Goods.lean              Proposition 6.4
RainbowTrees/Paths.lean              paths with colored edges
RainbowTrees/Sharpness.lean          Proposition 5.1
RainbowTrees/Words.lean              Proposition 5.2 and Corollary 5.3
RainbowTrees/LongCycles.lean         sequences of vertices of cycles, Lemma 7.1
RainbowTrees/Cycles.lean             Proposition 5.5
RainbowTrees/Cacti.lean              blocks, Lemma 7.2
RainbowTrees/StarGraph.lean          the tree of a triangular cactus
RainbowTrees/Characterization.lean   Lemma 7.3 and Theorem 7.4
RainbowTrees/GoodsAllocations.lean   connected maximin share allocations of goods
Audit.lean                           statements and axiom checks
scripts/verify.sh                    verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

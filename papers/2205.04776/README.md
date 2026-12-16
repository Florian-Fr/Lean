# Colorful Words and $d$-Tverberg Complexes

> F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg Complexes*,
> [arXiv:2205.04776](https://arxiv.org/abs/2205.04776).

Version 3 of the paper ([arXiv:2205.04776v3](https://arxiv.org/abs/2205.04776v3)) is formalized: the
graph that is not weakly `d'`-Tverberg for any `d' ≤ d` (Theorems 1 and 14), the characterization of
weakly `d`-Tverberg complexes by `d`-colorful words (Theorem 4) with Lemma 13 and Pór's universality
theorem for sequences in general position (Theorem 12), Example 5, Proposition 9, Definition 10
and Theorem 11 (strong general position and full independence), Lemma 15, Propositions 16, 18
and 20, Corollaries 17 and 19, and Remark 6 (general `d`-word-representable graphs). The
questions of Section 5 are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ColorfulWords`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, a graph that is not weakly `d'`-Tverberg | `theorem_1` | [`Graph.lean`](ColorfulWords/Graph.lean) |
| Theorem 4 | `theorem_4` | [`Universal.lean`](ColorfulWords/Universal.lean) |
| Theorem 4, direction "⇒" | `theorem_4_forward` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| Theorem 4, direction "⇐" | `theorem_4_backward` | [`Universal.lean`](ColorfulWords/Universal.lean) |
| Example 5, the word `121412432432` | `example_5` | [`Example.lean`](ColorfulWords/Example.lean) |
| Remark 6, two-letter colorful words | `isColorfulWord_pair_iff`, `hasColorful_pair_iff_alt` | [`Alternation.lean`](ColorfulWords/Alternation.lean) |
| Remark 6, general `d`-word-representable graphs are the 1-skeleta of `d`-colorfully representable complexes; the notions coincide for triangle-free graphs | `remark_6`, `remark_6_cliqueFree` | [`Graph.lean`](ColorfulWords/Graph.lean) |
| Proposition 9 (Pór, cited) | `proposition_9` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| Theorem 11 | `theorem_11` | [`StrongPosition.lean`](ColorfulWords/StrongPosition.lean) |
| Theorem 12 (Pór, cited) | `theorem_12` | [`Universal.lean`](ColorfulWords/Universal.lean) |
| Lemma 13 | `lemma_13` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| Theorem 14, `G_d` is not `d'`-colorfully representable | `theorem_14`, `exists_two_le_choose_lt` | [`Graph.lean`](ColorfulWords/Graph.lean) |
| Lemma 15 | `lemma_15` | [`Stretched.lean`](ColorfulWords/Stretched.lean) |
| Proposition 16 | `proposition_16` | [`Propositions.lean`](ColorfulWords/Propositions.lean) |
| Corollary 17 | `corollary_17` | [`Universal.lean`](ColorfulWords/Universal.lean) |
| Proposition 18 | `proposition_18` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| Corollary 19 | `corollary_19` | [`Universal.lean`](ColorfulWords/Universal.lean) |
| Proposition 20, first sentence | `proposition_20` | [`Propositions.lean`](ColorfulWords/Propositions.lean) |
| Proposition 20, second sentence | `proposition_20_tverberg` | [`Universal.lean`](ColorfulWords/Universal.lean) |

**Not formalized:** the questions of Section 5, which are open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| blocks of a word | `block` | [`Defs.lean`](ColorfulWords/Defs.lean) |
| `d`-colorful word on `σ` (Definition 2) | `IsColorfulWord` | [`Defs.lean`](ColorfulWords/Defs.lean) |
| `W` contains a `d`-colorful subword on `σ` | `HasColorful` | [`Defs.lean`](ColorfulWords/Defs.lean) |
| `d`-colorfully representable (Definition 3) | `Represents`, `ColorfullyRepresentable` | [`Defs.lean`](ColorfulWords/Defs.lean) |
| the complex and the word of Example 5 | `example5Complex`, `example5Word` | [`Example.lean`](ColorfulWords/Example.lean) |
| general position | `GeneralPosition` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| strong general position (Definition 10) | `TopComb.StrongGeneralPosition` | [`Convex/StrongGeneralPosition.lean`](../../lib/TopComb/Convex/StrongGeneralPosition.lean) |
| fully independent (Section 2.1) | `TopComb.FullyIndependent` | [`Convex/StrongGeneralPosition.lean`](../../lib/TopComb/Convex/StrongGeneralPosition.lean) |
| dimension of an affine subspace (`-1` for the empty one) | `TopComb.affDim` | [`Convex/StrongGeneralPosition.lean`](../../lib/TopComb/Convex/StrongGeneralPosition.lean) |
| projective hull, projective dimension | `TopComb.projectiveHull`, `TopComb.projectiveDim` | [`Convex/StrongGeneralPosition.lean`](../../lib/TopComb/Convex/StrongGeneralPosition.lean) |
| partition induced on `P` | `PartitionInduced` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| `d`-Tverberg (Definition 7) | `IsTverberg` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| weakly `d`-Tverberg (Definition 8) | `IsWeaklyTverberg` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| Tverberg partition of a sequence | `TopComb.IsTverbergTuple` | [`Convex/Kirchberger.lean`](../../lib/TopComb/Convex/Kirchberger.lean) |
| colorful partition of a sequence | `TopComb.IsColorfulTuple` | [`Por/StretchedTuples.lean`](../../lib/TopComb/Por/StretchedTuples.lean) |
| minimal Tverberg partitions are the colorful ones | `MinimalColorful` | [`Stretched.lean`](ColorfulWords/Stretched.lean) |
| cone | `IsCone` | [`Tverberg.lean`](ColorfulWords/Tverberg.lean) |
| graph as a simplicial complex | `graphComplex` | [`Graph.lean`](ColorfulWords/Graph.lean) |
| general `d`-word-representable graph (Oliveros–Torres, Remark 6) | `WordRepresents`, `IsWordRepresentable` | [`Graph.lean`](ColorfulWords/Graph.lean) |
| `K(n)` | `KG` | [`Graph.lean`](ColorfulWords/Graph.lean) |
| the graph `G_d` | `graphG` | [`Graph.lean`](ColorfulWords/Graph.lean) |

**Words and complexes.** Letters form a type `α` with decidable equality, a word is a list
`W : List α`, and a subword is a sublist (`V <+ W`). A simplicial complex is a set system
`Δ : Set (Finset α)`. A `d`-colorful word on `σ` (`IsColorfulWord d σ W`, for `σ` nonempty) has
length `(|σ| − 1)(d + 1) + 1`, and its blocks `block |σ| k W`, `k = 0, …, d`, the `|σ|` letters
starting at position `(|σ| − 1) k`, each consist of the letters of `σ`. `Represents d Δ W` says
that a nonempty `σ` lies in `Δ` if and only if `W` contains a `d`-colorful subword on `σ`. The
complex of Example 5 is the set system of the subsets of `{1, 2}`, `{1, 4}` and `{2, 3, 4}` in
`ℕ`.

**Point sets.** Points of `ℝ^d` are `Fin d → ℝ`, and point sets are finite
(`Finset (Fin d → ℝ)`). A set is in general position if every at most `d + 1` of its points are
affinely independent. `PartitionInduced Δ P` asks for pairwise disjoint parts `P_i ⊆ P`, `i ∈ α`,
covering `P`, such that a nonempty `σ` lies in `Δ` if and only if the convex hulls of the `P_i`,
`i ∈ σ`, share a point. A sequence is `p : Fin m → Fin d → ℝ`, and a partition of it into `r`
parts is a tuple `S : Fin r → Finset (Fin m)` of index sets; `MinimalColorful d p` says that for
every `r ≥ 1` the `d`-colorful tuples are exactly the Tverberg tuples none of whose proper
sub-tuples is a Tverberg tuple.

**Strong general position and full independence.** The dimension of an affine subspace is an
integer, `-1` for the empty subspace (`TopComb.affDim`). `TopComb.StrongGeneralPosition d P`
states Definition 10 for every `r ≥ 1` and every tuple `P_1, …, P_r` of pairwise disjoint subsets
of `P`. For full independence, `ℝP^d` is modelled by the linear subspaces of `ℝ^{d+1}`: a point
`x ∈ ℝ^d` is the line through `(x, 1)`, the projective hull of `S ⊆ ℝ^d` is the span of these
vectors (`TopComb.projectiveHull`), and the dimension of a projective subspace is its linear
dimension minus one (`TopComb.projectiveDim`). `TopComb.FullyIndependent d P` is condition
`(⋆)` of Definition 10 with projective hulls in place of affine hulls.

**Cones.** A cone (`IsCone Δ`) is a set system with a vertex `c` such that `{c} ∈ Δ` and
`σ ∪ {c} ∈ Δ` for every `σ ∈ Δ`; for a simplicial complex with at least one vertex, this says
that all facets contain `c`.

**The graph `G_d`.** The vertex set is `Fin n ⊕ (Finset (Fin n) × Fin (2 ^ K(n) + 1))`: the part
`A = Fin n`, and for each `σ ⊆ A` the `2 ^ K(n) + 1` copies `(σ, j)` of a vertex adjacent to
exactly the vertices of `σ`. A graph `G` is the simplicial complex `graphComplex G` of its sets of
at most two pairwise adjacent vertices.

## Differences from the paper

**Definitions 2, 3, 7 and 8.** Complexes are compared on nonempty sets only, since Definition 2
concerns alphabets with `|σ| ≥ 1` while every nerve contains `∅`; the parts of a partition may be
empty. These conventions are confirmed by the author. The definitions apply to any set system
`Δ`, not only to simplicial complexes, and Definition 2 is stated for every `d ≥ 0`.

**Theorem 1.** `theorem_1` gives, for every `d`, a finite graph that is neither weakly
`d'`-Tverberg nor `d'`-Tverberg for `1 ≤ d' ≤ d`, the range in which Definition 2 and Theorem 4
are stated; `ℝ^0` is a single point, so every complex is `0`-Tverberg. This convention is
confirmed by the author.

**Theorem 4 and Proposition 20.** `theorem_4` and `theorem_4_backward` assume `d ≥ 1`, as
`theorem_4_forward` does (see "Theorem 1"). The second sentence of Proposition 20
(`proposition_20_tverberg`) assumes `d ≥ 1`, as the paper implicitly does: `ℝ^0` is a single
point, so every complex is weakly `0`-Tverberg, while `theorem_1` gives a graph that is not weakly
`1`-Tverberg. This convention is confirmed by the author.

**Remark 6.** The `d`-colorful words on two letters are the alternating words of length `d + 2`
(`isColorfulWord_pair_iff`, `hasColorful_pair_iff_alt`). A graph `G` on `β` is general
`d`-word-representable (`IsWordRepresentable`) if some word `W` contains every vertex and, for
`u ≠ v`, contains an alternating subword of length `d + 2` on `u, v` exactly when `uv` is an edge.
The 1-skeleton of a complex is compared with `G` on the letters of `W`: a vertex that does not
occur in `W` is not a vertex of the complex `W` represents (`singleton_mem_iff_of_represents`).
This reading is confirmed by the author. `remark_6` states the first claim as: `G` is general
`d`-word-representable if and only if some `d`-colorfully representable `Δ` has every vertex of
`G` as a vertex and the edges of `G` as its two-element faces. `remark_6_cliqueFree` states the
second: for `G` without triangles (`G.CliqueFree 3`), `G` is general `d`-word-representable if and
only if `graphComplex G` is `d`-colorfully representable.

**Theorem 12.** The paper states Theorem 12 for a fixed number `r ≥ 2` of parts, with
`N = N(d, m, r)`, for sequences in general position. `theorem_12` gives one `N` for all numbers of
parts at once, including `r = 1` (`MinimalColorful` quantifies over every `r ≥ 1`), for injective
sequences `p` whose set of points is in general position (`GeneralPosition d (image p)`). The paper
obtains Theorem 12 from Pór's Theorem 1.7, which is stated for strong general position, by
Theorem 11. The formal proof does not go through Definition 10 and Theorem 11: it follows Pór's
argument (`TopComb.exists_subseq_isColorfulTuple_iff`), with his dominance of the ratios of
consecutive coordinates in place of strong general position. This version is confirmed by the
author.

**Theorem 14.** The paper fixes `d ≥ 1` and an `n` large enough that
`2^n > binom(K(n), (d + 2)²)`. `theorem_14` holds for every `d` and every `n ≥ 2` with this
inequality (`exists_two_le_choose_lt` provides such an `n`). It assumes `n ≥ 2`, as the paper
implicitly does by taking `n` large; for `n ≤ 1` the inequality holds trivially (`K(n) = 1`).
This convention is confirmed by the author. For `d' < d` the formal proof uses a different
argument: by Proposition 20, a `d'`-colorful representation gives a `d`-colorful one. The formal
proof supplies the details of Claims 1–5; it records insertion patterns by the segments of `W`
that contain `b`, and bounds `∑_{j<(d+2)²} binom(K, j)` in Claim 3.

**Lemma 15.** The alphabet `τ ⊆ σ` is nonempty, as in Definition 2. This convention is confirmed
by the author. The formal proof uses the geometric argument sketched at the beginning of
Section 5, by way of Lemma 13 and the stretched moment curve.

**Proposition 16 and Corollaries 17 and 19.** The complex is given by a finite family `facets` of
sets: the nonempty faces of `Δ` are the nonempty subsets of members of `facets`, and `m` is the
number of members.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Proposition 16 for at most `d + 1` facets | `colorfullyRepresentable_of_facets` | [`Propositions.lean`](ColorfulWords/Propositions.lean) |
| `d`-colorfully representable is monotone in `d` | `ColorfullyRepresentable.mono` | [`Propositions.lean`](ColorfulWords/Propositions.lean) |
| Colorful subwords as intersecting convex hulls | `hasColorful_iff_iInter_nonempty` | [`Stretched.lean`](ColorfulWords/Stretched.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Convex/Kirchberger.lean`: Tverberg tuples (`TopComb.IsTverbergTuple`) and the
  multipartite Kirchberger theorem (`TopComb.exists_isTverbergTuple_card_le`), for
  Proposition 9;
* `TopComb/Por/StretchedTuples.lean`, with `Por/StretchedSeq.lean`, `Por/StretchedLeading.lean`,
  `Por/StretchedColorful.lean`, `Por/LevelGreedy.lean`, `Por/LevelPair.lean`,
  `Por/StretchedBridge.lean` and `Por/StretchedConverse.lean`: the stretched moment curve
  (`TopComb.stretchedPts`), its general position (`TopComb.affineIndependent_stretchedPts`), and
  that its minimal Tverberg tuples are exactly the colorful ones
  (`TopComb.isColorfulTuple_iff_minimal`), for Lemma 13, Theorem 4 and Lemma 15;
* `TopComb/Convex/StrongGeneralPosition.lean`: strong general position and full independence
  (`TopComb.StrongGeneralPosition`, `TopComb.FullyIndependent`), Lemma 1 of Doignon and Valette,
  which the paper cites in the proof of Theorem 11 (`TopComb.LinearFullyIndependent.insert`), and
  Theorem 11 (`TopComb.exists_subset_strongGeneralPosition_fullyIndependent`);
* `TopComb/Por/TverbergUniversal.lean`, with `Por/StablePattern.lean`, `Por/StablePair.lean`,
  `Por/Dominance.lean`, `Por/DominantTerm.lean`, `Por/DominantConverse.lean`,
  `Por/GenericLinear.lean`, `Por/Universal.lean` and the modules they import: Pór's Theorem 1.7
  for sequences in general position (`TopComb.exists_subseq_isColorfulTuple_iff`), for
  Theorem 12.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. The audit also guards the five library
theorems that the results rely on, and the replay includes the thirty-two library modules
imported by the package. The replay uses [`KernelReplay.lean`](KernelReplay.lean), which calls the
`replayFromImports` routine of the installed `leanchecker` directly, one module per process; the
kernel check is the same. [`verification.log`](verification.log) is the output of a run. All
packages share `../../.lake/packages`; do not run `lake update`.

## Layout

```
ColorfulWords/Defs.lean           Definitions 2 and 3: colorful words, colorful representations
ColorfulWords/Stretched.lean      colorful subwords and Tverberg tuples, Lemma 15
ColorfulWords/Tverberg.lean       Definitions 7 and 8, Proposition 9, Lemma 13, Theorem 4 "⇒",
                                  Proposition 18
ColorfulWords/Propositions.lean   Propositions 16 and 20
ColorfulWords/Alternation.lean    alternating words, the fact behind Remark 6
ColorfulWords/Example.lean        Example 5
ColorfulWords/Chunks.lean         chunks and insertion patterns, Claim 1 of Section 4
ColorfulWords/Graph.lean          the graph G_d, Theorems 14 and 1, Remark 6
ColorfulWords/Universal.lean      Theorem 12, Theorem 4, Corollaries 17 and 19, Proposition 20
                                  (second sentence)
ColorfulWords/StrongPosition.lean Theorem 11
Audit.lean                        statements and axiom checks
KernelReplay.lean                 kernel replay driver used by scripts/verify.sh
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.

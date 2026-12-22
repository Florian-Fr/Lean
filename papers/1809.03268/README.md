# Fair splittings by independent sets in sparse graphs

> A. Black, U. Cetin, F. Frick, A. Pacun, L. Setiabrata,
> *Fair splittings by independent sets in sparse graphs*, Israel J. Math. 236 (2020), 603–627,
> [arXiv:1809.03268](https://arxiv.org/abs/1809.03268).

Theorems 1.1, 1.2, 3.1, 3.2, 4.4, 5.1–5.5, 6.2–6.6 and 7.2 (with Conjecture 6.1 for every power
of two), Lemma 4.2, Remarks 4.1, 4.3, 4.5 and 8.1 and the example after Remark 3.3 are formalized;
the rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FairSplittings`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_complex` | [`Main.lean`](FairSplittings/Main.lean) |
| Theorem 1.2 | `theorem_1_2` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |
| Theorem 3.1, balanced cycle splitting | `theorem_3_1` | [`Cycle.lean`](FairSplittings/Cycle.lean) |
| Theorem 3.2 (Sarkaria, cited) | `theorem_3_2` | [`Cycle.lean`](FairSplittings/Cycle.lean) |
| Example after Remark 3.3 | `not_almostFair_of_twoTriangles`, `two_triangles`, `two_triangles_of_le` | [`Cycle.lean`](FairSplittings/Cycle.lean) |
| Remark 4.1 | `remark_4_1` | [`Main.lean`](FairSplittings/Main.lean) |
| Lemma 4.2 | `lemma_4_2` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |
| Remark 4.3 | `remark_4_3` | [`Remark43.lean`](FairSplittings/Remark43.lean) |
| Theorem 4.4 | `theorem_4_4` | [`Path.lean`](FairSplittings/Path.lean) |
| Remark 4.5 | `remark_4_5_tverberg`, `remark_4_5_equal` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |
| Theorem 5.1 (Engström, cited) | `theorem_5_1` | [`Obstructions.lean`](FairSplittings/Obstructions.lean) |
| Theorem 5.2 (Blagojević–Matschke–Ziegler, cited) | `theorem_5_2` | [`CliquesJoin.lean`](FairSplittings/CliquesJoin.lean) |
| Theorem 5.3(a) | `theorem_5_3_a` | [`Sparse.lean`](FairSplittings/Sparse.lean) |
| Theorem 5.3(b) | `theorem_5_3_b` | [`Cliques.lean`](FairSplittings/Cliques.lean) |
| Theorem 5.4 (Haxell, cited) | `theorem_5_4` | [`Haxell.lean`](FairSplittings/Haxell.lean) |
| Theorem 5.5 | `theorem_5_5` | [`Sparse.lean`](FairSplittings/Sparse.lean) |
| Theorem 6.2 (Bukh–Loh–Nivasch, cited) | `theorem_6_2`, `theorem_6_2_affine` | [`Stretched.lean`](FairSplittings/Stretched.lean) |
| Theorem 6.3 | `theorem_6_3`, `theorem_6_3_weak` | [`StablePath.lean`](FairSplittings/StablePath.lean) |
| Theorem 6.4 (Hell, cited) | `theorem_6_4` | [`Obstructions.lean`](FairSplittings/Obstructions.lean) |
| Theorem 6.5 | `theorem_6_5`, `theorem_6_5_weak` | [`StablePath.lean`](FairSplittings/StablePath.lean) |
| Theorem 6.6 | `theorem_6_6`, `theorem_6_6_weak` | [`Product.lean`](FairSplittings/Product.lean), [`ProductWeak.lean`](FairSplittings/ProductWeak.lean) |
| Theorem 7.2 | `theorem_7_2`, `theorem_7_2_two`, `amConjecture_two_pow` | [`Kneser.lean`](FairSplittings/Kneser.lean), [`KneserBalanced.lean`](FairSplittings/KneserBalanced.lean), [`KneserPowers.lean`](FairSplittings/KneserPowers.lean) |
| Conjecture 6.1 for powers of two | `amConjecture_two`, `amConjecture_two_pow` | [`KneserBalanced.lean`](FairSplittings/KneserBalanced.lean), [`KneserPowers.lean`](FairSplittings/KneserPowers.lean) |
| Remark 8.1 | `remark_8_1` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |

**Not formalized:** the weak-stability assertion of Theorems 6.3 and 6.5 for paths whose number
of vertices is not of the form `(q - 1)n + 1` (after adding a part of new vertices and
restricting, the sets involve `|V| - (q - 1)m` vertices, not of the form `(q - 1)n' + 1` for
which weak stability is defined); Remark 3.3 (a cited result of Alishahi and Meunier for cycles);
Remark 7.3 (its argument is indicated by analogy with the proof of Theorem 7.2; additional
details are needed for a full Lean formalization, since for `q = 4` the removal step of that
proof does not rebalance every splitting of the elongated path); Conjectures 6.1 and 7.1 in
general (stated as definitions; both are proved for every power of two).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| partition of the vertices | `part` | [`Defs.lean`](FairSplittings/Defs.lean) |
| almost fair splitting | `IsAlmostFairSplitting` | [`Defs.lean`](FairSplittings/Defs.lean) |
| balanced splitting | `IsBalanced` | [`Defs.lean`](FairSplittings/Defs.lean) |
| independence complex | `IsIndep`, `indCx` | [`Defs.lean`](FairSplittings/Defs.lean) |
| vertices at distance two, `N²(v)` | `distTwo` | [`Obstructions.lean`](FairSplittings/Obstructions.lean) |
| join of simplex skeleta | `quotaCx` | [`Defs.lean`](FairSplittings/Defs.lean) |
| symmetric constraint complex | `lemmaSigma` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |
| deleted product and deleted join | `TopComb.PiK`, `TopComb.deletedJoin` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean), [`Kneser/DeletedJoinConstraint.lean`](../../lib/TopComb/Kneser/DeletedJoinConstraint.lean) |
| affine graph augmentation | `AugmentationSafe` | [`Remark43.lean`](FairSplittings/Remark43.lean) |
| simple path | `IsSimplePath` | [`Path.lean`](FairSplittings/Path.lean) |
| disjoint clique families | `IsCliqueUnion`, `IsCliqueSubunion` | [`Cliques.lean`](FairSplittings/Cliques.lean) |
| stable sets in a path | `IsPathStable` | [`Defs.lean`](FairSplittings/Defs.lean) |
| weakly stable splitting | `IsWeaklyStable`, `TopComb.IsColorfulTuple` | [`ProductWeak.lean`](FairSplittings/ProductWeak.lean), [`Por/StretchedTuples.lean`](../../lib/TopComb/Por/StretchedTuples.lean) |
| splitting properties | `SplitProp`, `SplitPropWeak` | [`Product.lean`](FairSplittings/Product.lean), [`ProductWeak.lean`](FairSplittings/ProductWeak.lean) |
| Conjectures 6.1 and 7.1 | `AMConjecture`, `AMUnbalancedConjecture` | [`Kneser.lean`](FairSplittings/Kneser.lean) |
| Conjecture 6.1 with exactly `q - 1` uncovered vertices per part | `AMConjectureExact` | [`KneserPowers.lean`](FairSplittings/KneserPowers.lean) |
| maximum degree `Δ(G)` | `SimpleGraph.maxDegree` | Mathlib |
| independence complex as an abstract simplicial complex | `indASC` | [`Haxell.lean`](FairSplittings/Haxell.lean) |
| chromatic hypothesis of Theorem 7.2 | `PathStableChromaticFormula` | [`Kneser.lean`](FairSplittings/Kneser.lean) |
| Kneser hypergraph chromatic number | `TopComb.familyChromatic`, `TopComb.kSets` | [`Kneser/Family.lean`](../../lib/TopComb/Kneser/Family.lean), [`Kneser/Stable.lean`](../../lib/TopComb/Kneser/Stable.lean) |

**Partitions and splittings.** A finite partition is a map `c : V → Fin m`; `part c j` is its
fiber. `IsAlmostFairSplitting c S` says that the `q` sets are pairwise disjoint, each contains
at least `((part c j).card + 1) / q - 1` vertices of every part, and at most `q - 1` vertices
of each part are uncovered. The splitting sets may be empty. Natural-number subtraction gives
the vacuous lower bound zero when the corresponding integer expression is negative.

**Complexes.** The topological criteria use the vertex set `Fin (N + 1)`. The independence
complex is `Cx.ofMissing` of the edges, with nonempty faces; a conclusion permitting an empty
set states this separately. Deleted joins use nonnegative barycentric coordinates with total
mass one and pairwise disjoint row supports. Deleted products have mass one in each row.

**Paths and weak stability.** Path stability is measured by `Nat.dist` between vertex positions.
`IsSimplePath` gives an injective listing of the path vertices, with consecutive pairs as edges;
vertices outside the listing are isolated. A weakly stable tuple with a positive number of
windows is `IsColorfulTuple`; each prescribed overlapping window contains every color once.
The zero-window case consists of one selected vertex.

**Engström's condition and stable sets.** In Theorems 5.1, 5.3(a) and 5.5, `|N(v)|` is
`G.degree v` and `N²(v)` is `distTwo G v`, the vertices `u ≠ v` not adjacent to `v` with a
common neighbour. In Theorem 5.3(a) the graph with the edges of the path `P` deleted is `G \ P`.
In Theorems 6.3 and 6.5 the path is `0, 1, …, N` in this order; a set independent in the path is
`IsPathStable 2`, so the `(⌊q/6⌋ + 1)`-stable independent sets of Theorem 6.3 are
`IsPathStable (q / 6 + 1)` and `IsPathStable 2`, and `3`-stable sets are independent. The length
of a path is its number of vertices, as in the proof of Theorem 6.5.

**Chromatic hypothesis.** `PathStableChromaticFormula q` is the chromatic-number hypothesis
printed in Theorem 7.2; there `familyChromatic q` of the path-stable `k`-sets is
`χ(KG^q(n,k)_{q-stab~})`.

**Powers of two.** `AMConjectureExact q` is Conjecture 6.1 with exactly `q - 1` uncovered
vertices in every part, the form used in the product step of Alishahi and Meunier
(`amConjectureExact_mul`); it implies `AMConjecture q`. The balanced two-set splitting of
Theorem 7.2 is refined to this form by removing, from one of the two sets, a vertex of each even
part whose appended vertex is used by neither set.

## Differences from the paper

**Theorem 3.2.** `theorem_3_2` assumes `1 ≤ ∑ j, k j`, as the paper implicitly does when
writing the target dimension `2 * ((∑ j, k j) - 1)`. This convention is confirmed by the author.

**Lemma 4.2.** The printed statement assumes `t ≥ 1`. `lemma_4_2` uses `1 ≤ t ≤ q`, the
range applied in the paper. This version is confirmed by the author.

**Theorem 5.4.** The printed hypothesis `|V_j| ≥ 2Δ(G)` allows empty parts when `G` has no
edges. `theorem_5_4` assumes, as part of the notion of a partition, that every part is nonempty.
This reading is confirmed by the author.

**Theorem 6.2.** The paper states strong general position and the characterization by weak
stability. `theorem_6_2` states counting general position and the colorful-tuple characterization
for the stretched moment curve, with target `ℝ^d` and `(q - 1)(d + 1) + 1` selected vertices.
This version is confirmed by the author.

**Theorems 6.3 and 6.5.** The paper states, for paths with at least `(q - 1)(m + 2) + 1`
vertices, that the sets can moreover be chosen weakly `q`-stable. `theorem_6_3_weak` and
`theorem_6_5_weak` state this for paths with `(q - 1)n + 1` vertices. For other lengths the
formal proof adds vertices at the end of the path as a new part and restricts the splitting; the
restricted sets involve `|V| - (q - 1)m` vertices, while weak stability is defined for
`(q - 1)n' + 1` vertices. For every length, `theorem_6_3_restrict` and `theorem_6_5_restrict`
state that the sets are the restriction of a weakly `q`-stable almost fair splitting of a longer
path extending the given one. Other lengths are listed under "Not formalized". This version is
confirmed by the author.

**Theorem 6.4.** The paper states the obstruction for a path of length `(q - 1)n + 1` and
`n ≥ 1`. `theorem_6_4` holds for every simple path, possibly with further isolated vertices, on at
least `(q - 1)n + 1` vertices, and for every `n`. With at least `(q - 1)n + 1` vertices,
`theorem_6_4` covers this whether the length counts vertices or edges.

**Theorem 6.6.** In the second assertion, the printed `w₁` is the weak-stability parameter of
the first family of `q₁` sets. `theorem_6_6_weak` uses `w₁ = q₁`, matching the definition of weak
stability, and assumes `q₁ ≥ 2` (the printed `w₁ ≥ 2`). It concludes stability
`(s₂ - 1)(q₁ - 1) + 1`. This reading is confirmed by the author.

**Remark 8.1.** The remark generalizes Theorem 1.2 without repeating its hypothesis
`|V_j| ≥ q - 1`; `remark_8_1` keeps this hypothesis. This version is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Deleted-product fair-splitting criterion for any complex | `theorem_1_2_prod` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |
| Splitting with intersecting images for a given map | `exists_almostFair_of_no_map` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |
| Deleted-product graph-augmentation criterion | `remark_4_3_prod` | [`Remark43.lean`](FairSplittings/Remark43.lean) |
| Deleted-product criterion after adding a path | `theorem_4_4_prod` | [`Path.lean`](FairSplittings/Path.lean) |
| Weakly stable splitting along a vertex order in Theorem 4.4 | `theorem_4_4_ordered_prod_colorful` | [`Path.lean`](FairSplittings/Path.lean) |
| Theorem 5.2 in deleted-product form, target `S(W_q^{⊕(n-1)})` | `theorem_5_2_prod` | [`Cliques.lean`](FairSplittings/Cliques.lean) |
| Monotonicity of the obstruction in the graph | `not_exists_srMap_of_le` | [`Obstructions.lean`](FairSplittings/Obstructions.lean) |
| Theorem 5.3(a) without the bound on the number of vertices | `theorem_5_3_a_general` | [`Sparse.lean`](FairSplittings/Sparse.lean) |
| First assertions of Theorems 6.3 and 6.5 for paths of any length | `theorem_6_3_general`, `theorem_6_5_general` | [`StablePath.lean`](FairSplittings/StablePath.lean) |
| Theorems 6.3 and 6.5 for any length, as restrictions of weakly stable splittings of a longer path | `theorem_6_3_restrict`, `theorem_6_5_restrict` | [`StablePath.lean`](FairSplittings/StablePath.lean) |
| Weakly stable stable splittings for `(q - 1)n + 1` vertices and `n ≥ m + 1` | `exists_stable_six`, `exists_stable_three` | [`StablePath.lean`](FairSplittings/StablePath.lean) |
| Hell's obstruction for disjoint unions of paths given by a rank | `not_exists_srMap_of_rank` | [`Obstructions.lean`](FairSplittings/Obstructions.lean) |
| Clique obstruction with unused vertices | `not_exists_srMap_cliqueSubunion` | [`Cliques.lean`](FairSplittings/Cliques.lean) |
| Uniqueness at the counting-general-position threshold | `intersection_subsingleton_of_minimal` | [`Remark43.lean`](FairSplittings/Remark43.lean) |
| Chromatic formula for path-stable pairs | `chromatic_pathStable_two` | [`KneserChromatic.lean`](FairSplittings/KneserChromatic.lean) |
| Conjecture 7.1 for every power of two | `amUnbalancedConjecture_two_pow` | [`KneserBalanced.lean`](FairSplittings/KneserBalanced.lean) |
| Product step of Alishahi and Meunier (cited in the proof of Theorem 7.2), exact form | `amConjectureExact_mul` | [`KneserPowers.lean`](FairSplittings/KneserPowers.lean) |
| Conjecture 6.1 for powers of two with exactly `q - 1` uncovered vertices per part | `amConjectureExact_two`, `amConjectureExact_two_pow` | [`KneserPowers.lean`](FairSplittings/KneserPowers.lean) |
| Aharoni et al. ([Theorem 1.8](https://arxiv.org/abs/1611.03196)). For arbitrary parts of a cycle, one independent set meets each part of size `m` in at least `m/2 − 1` vertices. | `fair_representation_cycle` | [`CycleRepresentation.lean`](FairSplittings/CycleRepresentation.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `Tverberg/Constraints/Ambient.lean` for the constraint method on an arbitrary complex;
* `Kneser/Sarkaria.lean` for the nonembeddability theorem of joins of simplex skeleta;
* `Kneser/Stretched.lean` and `Por/StretchedTuples.lean` for the stretched moment curve;
* `Spaces/ConstraintGeneral.lean` and `Spaces/BlockConstraint.lean` for the equivariant
  zero-set constraints, together with `Spaces/JoinLift.lean` and the deleted-product test map;
* `ColoredTverberg/Core.lean` and `Necklace/Colored.lean` for the Blagojević–Matschke–Ziegler
  obstruction on the deleted product and on the rainbow deleted join;
* `Index/TopologicalHall.lean` and `Connectivity/CliqueDegree.lean` for the topological Hall
  theorem and the connectivity of independence complexes of bounded degree (Haxell);
* `Tverberg/Engstrom.lean`, `Tverberg/HellPaths.lean` and `Tverberg/GraphTverberg.lean` for the
  connectivity of `Ind(G □ K_q)` (Engström, Hell) and the equivariant obstruction on deleted
  joins, and `Kneser/StableDefect.lean` for the neighbourhood counts of the stable graph;
* `Kneser/AFL.lean` and `Kneser/Schrijver.lean` for the Kneser chromatic bounds, including the
  vendored Schrijver proof described in
  [`Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also audits and replays
`TopComb.Spaces.ConstraintGeneral` and `TopComb.Spaces.BlockConstraint`. Each replay uses the
`replayFromImports` entry point from `LeanChecker` in a separate process.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
FairSplittings/Defs.lean              partitions, splittings and independence complexes
FairSplittings/Main.lean              Theorem 1.1 and Remark 4.1
FairSplittings/Cycle.lean             Theorems 3.1, 3.2 and the two-triangle example
FairSplittings/Stretched.lean         Theorem 6.2 and colorful-tuple combinatorics
FairSplittings/Equivariant.lean       Theorem 1.2, Lemma 4.2 and Remarks 4.5, 8.1
FairSplittings/Remark43.lean          singleton intersections and Remark 4.3
FairSplittings/Path.lean              Theorem 4.4 for simple paths
FairSplittings/Cliques.lean           Theorem 5.2 in product form and Theorem 5.3(b)
FairSplittings/CliquesJoin.lean       Theorem 5.2 on the deleted join
FairSplittings/Haxell.lean            Theorem 5.4 (Haxell)
FairSplittings/Obstructions.lean      Theorems 5.1 and 6.4 (Engström, Hell)
FairSplittings/Padding.lean           adding a part of new vertices
FairSplittings/Sparse.lean            Theorems 5.3(a) and 5.5
FairSplittings/Product.lean           the first product rule in Theorem 6.6
FairSplittings/ProductWeak.lean       weak stability and the second product rule
FairSplittings/StablePath.lean        Theorems 6.3 and 6.5
FairSplittings/Kneser.lean            conjecture definitions and Theorem 7.2
FairSplittings/KneserChromatic.lean   chromatic numbers for path-stable pairs
FairSplittings/KneserBalanced.lean    the balanced two-set conclusion, Conjecture 7.1 for 2^t
FairSplittings/KneserPowers.lean      the product step, Conjecture 6.1 for 2^t
Audit.lean                            statements and axiom checks
scripts/verify.sh                     verification of this package
FairSplittings/CycleRepresentation.lean         Fair representation on cycles
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

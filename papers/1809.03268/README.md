# Fair splittings by independent sets in sparse graphs

> A. Black, U. Cetin, F. Frick, A. Pacun, L. Setiabrata,
> *Fair splittings by independent sets in sparse graphs*, Israel J. Math. 236 (2020), 603–627,
> [arXiv:1809.03268](https://arxiv.org/abs/1809.03268).

Theorems 1.1, 1.2, 3.1, 3.2, 4.4, 5.3(b), 6.2, 6.6 and 7.2 (with its balanced case for two
sets), Theorem 5.2 in a deleted-product form, Lemma 4.2, Remarks 4.1, 4.3, 4.5 and 8.1 and the
example after Remark 3.3 are formalized; the rest is listed under "Not formalized".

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
| Theorem 5.2 (Blagojević–Matschke–Ziegler, cited) | `theorem_5_2_prod` | [`Cliques.lean`](FairSplittings/Cliques.lean) |
| Theorem 5.3(b) | `theorem_5_3_b` | [`Cliques.lean`](FairSplittings/Cliques.lean) |
| Theorem 6.2 (Bukh–Loh–Nivasch, cited) | `theorem_6_2`, `theorem_6_2_affine` | [`Stretched.lean`](FairSplittings/Stretched.lean) |
| Theorem 6.6 | `theorem_6_6`, `theorem_6_6_weak` | [`Product.lean`](FairSplittings/Product.lean), [`ProductWeak.lean`](FairSplittings/ProductWeak.lean) |
| Theorem 7.2 | `theorem_7_2`, `theorem_7_2_two` | [`Kneser.lean`](FairSplittings/Kneser.lean), [`KneserBalanced.lean`](FairSplittings/KneserBalanced.lean) |
| Conjecture 6.1, two sets | `amConjecture_two` | [`KneserBalanced.lean`](FairSplittings/KneserBalanced.lean) |
| Remark 8.1 | `remark_8_1` | [`Equivariant.lean`](FairSplittings/Equivariant.lean) |

**Not formalized:** Theorem 5.1 (Engström, cited) and Theorems 5.3(a), 5.5 and 6.3, which use it,
and Theorem 6.4 (Hell, cited) and Theorem 6.5, which uses it: they need the connectivity of
deleted joins of independence complexes; Theorem 5.2 in its printed deleted-join form (the
library proves the obstruction on the deleted product); Theorem 5.4 (Haxell, cited; no other
result uses it); Remark 3.3 (a cited result of Alishahi and Meunier for cycles); Remark 7.3 (its
argument is indicated by analogy with the proof of Theorem 7.2); the powers-of-two sentence of
Theorem 7.2, that is, the balanced conclusion for `q = 2^t`, `t ≥ 2`, which uses the cited
balanced product step of Alishahi and Meunier; Conjectures 6.1 and 7.1 in general (stated as
definitions; Conjecture 6.1 is proved for two sets and Conjecture 7.1 for every power of two).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| partition of the vertices | `part` | [`Defs.lean`](FairSplittings/Defs.lean) |
| almost fair splitting | `IsAlmostFairSplitting` | [`Defs.lean`](FairSplittings/Defs.lean) |
| balanced splitting | `IsBalanced` | [`Defs.lean`](FairSplittings/Defs.lean) |
| independence complex | `IsIndep`, `indCx` | [`Defs.lean`](FairSplittings/Defs.lean) |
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

**Chromatic hypothesis.** `PathStableChromaticFormula q` is the chromatic-number hypothesis
printed in Theorem 7.2; there `familyChromatic q` of the path-stable `k`-sets is
`χ(KG^q(n,k)_{q-stab~})`.

## Differences from the paper

**Theorem 3.2.** `theorem_3_2` assumes `1 ≤ ∑ j, k j`, as the paper implicitly does when
writing the target dimension `2 * ((∑ j, k j) - 1)`. This convention is confirmed by the author.

**Lemma 4.2.** The printed statement assumes `t ≥ 1`. `lemma_4_2` uses `1 ≤ t ≤ q`, the
range applied in the paper. This version is confirmed by the author.

**Theorem 5.2.** The paper states a deleted-join obstruction with target `S(W_q^{⊕n})`.
`theorem_5_2_prod` states the deleted-product obstruction with target `S(W_q^{⊕(n-1)})`, for
`n ≥ 1`. The printed join form implies the product form (through the join lift), so the Lean
statement is weaker. This version is confirmed by the author.

**Theorem 6.2.** The paper states strong general position and the characterization by weak
stability. `theorem_6_2` states counting general position and the colorful-tuple characterization
for the stretched moment curve, with target `ℝ^d` and `(q - 1)(d + 1) + 1` selected vertices.
This version is confirmed by the author.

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
| Clique obstruction with unused vertices | `not_exists_srMap_cliqueSubunion` | [`Cliques.lean`](FairSplittings/Cliques.lean) |
| Uniqueness at the counting-general-position threshold | `intersection_subsingleton_of_minimal` | [`Remark43.lean`](FairSplittings/Remark43.lean) |
| Chromatic formula for path-stable pairs | `chromatic_pathStable_two` | [`KneserChromatic.lean`](FairSplittings/KneserChromatic.lean) |
| Conjecture 7.1 for every power of two | `amUnbalancedConjecture_two_pow` | [`KneserBalanced.lean`](FairSplittings/KneserBalanced.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `Tverberg/Constraints/Ambient.lean` for the constraint method on an arbitrary complex;
* `Kneser/Sarkaria.lean` for the nonembeddability theorem of joins of simplex skeleta;
* `Kneser/Stretched.lean` and `Por/StretchedTuples.lean` for the stretched moment curve;
* `Spaces/ConstraintGeneral.lean` and `Spaces/BlockConstraint.lean` for the equivariant
  zero-set constraints, together with `Spaces/JoinLift.lean` and the deleted-product test map;
* `ColoredTverberg/Core.lean` for the Blagojević–Matschke–Ziegler obstruction;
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
FairSplittings/Product.lean           the first product rule in Theorem 6.6
FairSplittings/ProductWeak.lean       weak stability and the second product rule
FairSplittings/Kneser.lean            conjecture definitions and Theorem 7.2
FairSplittings/KneserChromatic.lean   chromatic numbers for path-stable pairs
FairSplittings/KneserBalanced.lean    the balanced two-set conclusion, Conjecture 7.1 for 2^t
Audit.lean                            statements and axiom checks
scripts/verify.sh                     verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

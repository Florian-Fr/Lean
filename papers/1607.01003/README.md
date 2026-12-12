# Intersection patterns of finite sets and of convex sets

> F. Frick, *Intersection patterns of finite sets and of convex sets*, Proc. Amer. Math. Soc.
> 145 (2017), 2827–2842, [arXiv:1607.01003](https://arxiv.org/abs/1607.01003).

This package formalizes the constraint theorem and its graph, hypergraph, colored, and
equivariant consequences in Sections 3–4, together with Theorems 2.3 and 2.4. Theorem 2.4 uses
the total-vertex hypothesis described under "Differences from the paper". Conjecture 4.12 is
represented by a proposition; the results outside this scope are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`IntersectionPatterns`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2.3, generalized van Kampen–Flores | `theorem_2_3` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 2.4, colored Tverberg | `theorem_2_4` | [`Colored.lean`](IntersectionPatterns/Colored.lean) |
| Lemma 3.1 | `lemma_3_1` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 3.2, Kneser's conjecture | `theorem_3_2`, `theorem_3_2_family`, `theorem_3_2_graph`, `theorem_3_2_chromatic` | [`Kneser.lean`](IntersectionPatterns/Kneser.lean) |
| Lemma 4.1 | `lemma_4_1` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Lemma 4.2 | `lemma_4_2` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Lemma 4.4 | `lemma_4_4` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 4.5 | `theorem_4_5` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Corollary 4.6 | `corollary_4_6` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Corollary 4.7 | `corollary_4_7` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Remark 4.10, greedy coloring | `remark_4_10`, `remark_4_10_labeled` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Example 4.11 | `example_4_11`, `counterexampleComplex_colorable`, `counterexampleComplex_chromatic`, `not_corollary_4_7`, `not_corollary_4_7_colorability` | [`Obstructions.lean`](IntersectionPatterns/Obstructions.lean) |
| Corollary 4.13 | `corollary_4_13` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 4.14 (Mabillard–Wagner, cited) | `theorem_4_14` | [`Obstructions.lean`](IntersectionPatterns/Obstructions.lean) |
| Corollary 4.15 | `corollary_4_15`, `corollary_4_15_not_colorable` | [`Equivariant.lean`](IntersectionPatterns/Equivariant.lean) |

**Not formalized:** Theorem 4.3 (Kříž's theorem, cited; no formalized result uses it);
Example 4.8 (compares Corollary 4.7 with Theorem 4.3); Example 4.9 (needs an embedding of
`B^{t−2}×S¹` in `ℝ^{t−1}`); and Sections 5–6 (require the neighborly-polytope and moment-curve
arguments). Conjecture 4.12 is stated, not proved. The cited background Theorems 2.1, 2.2, and 2.5
are used through library theorems and have no separate numbered declarations in this package.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Intersection hypergraph `[G,r]` | `TopComb.NoDisjointFamily`, `TopComb.FamilyColorable`, `TopComb.familyChromatic` | [`Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| Kneser graph | `TopComb.kneserGraph` | [`Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| Minimal nonfaces | `TopComb.Cx.minNonfaces` | [`Complex.lean`](../../lib/TopComb/Kneser/Complex.lean) |
| Generalized Kneser hypergraph coloring | `TopComb.KGColorable` | [`Sarkaria.lean`](../../lib/TopComb/Kneser/Sarkaria.lean) |
| Complex defined by forbidden faces | `TopComb.Cx.avoid`, `TopComb.Cx.ofMissing` | [`Complex.lean`](../../lib/TopComb/Kneser/Complex.lean) |
| Ambient intersection property | `TopComb.TverbergCx`, `TopComb.CxUnavoidable` | [`Ambient.lean`](../../lib/TopComb/Tverberg/Constraints/Ambient.lean) |
| Join `C_1 * ⋯ * C_m` | `TopComb.Cx.rainbow` | [`Rainbow.lean`](../../lib/TopComb/ColoredTverberg/Rainbow.lean) |
| Tverberg number `N(r,d)` | `TopComb.tverbergNumber` | [`Number.lean`](../../lib/TopComb/Tverberg/Number.lean) |
| Example 4.11 skeleton | `counterexampleComplex` | [`Obstructions.lean`](IntersectionPatterns/Obstructions.lean) |
| Conjecture 4.12 | `Conjecture_4_12` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Deleted product | `TverbergCounterexamples.deletedProduct` | [`Defs.lean`](../1502.00947/TverbergCounterexamples/Defs.lean) |

**Complexes and maps.** `Cx N` records nonempty faces as finite subsets of `Fin (N + 1)`.
A map on its realization is an ambient function with `ContinuousOn f K.space`. Euclidean
coordinates are functions `Fin d → ℝ`. Pairwise disjoint supports express points in pairwise
disjoint faces. In Lemma 3.1, the condition `card (supp x) < n` describes the `(n - 2)`-skeleton,
including the empty `(-1)`-skeleton when `n = 1`.

**Hypergraphs and chromatic numbers.** A hypergraph is represented by its vertex family of
finite sets; a hyperedge is an `r`-tuple of pairwise disjoint members. Colorings take values in
`ℕ` below `k`, and `familyChromatic` is the least admissible `k`. It is zero for the empty
family. Every finite family of nonempty sets has a coloring for `r ≥ 2`, and the least coloring
is attained. Thus `KGColorable r k K L` is equivalent to the paper's `χ(KG^r(K,L)) ≤ k`.
Graph chromatic numbers use Mathlib's `ℕ∞`-valued `SimpleGraph.chromaticNumber`.

**Dimension and equivariance.** A dimension bound `dim K ≤ m` is encoded by requiring every
face to have at most `m + 1` vertices. The metastable inequality is `(r + 1) * m + 3 ≤ r * d`,
with `m : ℕ`. A lower bound `dim K ≥ q` is expressed by a face with at least `q + 1`
vertices. `IsSrMap tupAct tupAct (deletedProduct K) (SW r d) g` requires continuity on
the deleted product, the sphere-valued condition, and equivariance under coordinate permutations.

## Differences from the paper

**Theorem 2.4.** The printed statement assumes `|C_i| ≤ 2r - 1` and
`(r - 1)(d + k + 1) + 1 < r(k + 2)` for `k + 1` classes, without a lower bound on their total
size. `theorem_2_4` also assumes `|C_0 ∪ ⋯ ∪ C_k| ≥ (r - 1)(d + m + 1) + 1`, where `m = k + 1`
is the number of classes. This is the vertex bound used in the deduction after Corollary 4.6.
For `r = 2`, `d = k = 0`, and `|C_0| = 1`, the printed hypotheses hold, but the domain has no
two nonempty disjoint faces. This correction is confirmed by the author.

**Lemma 3.1 and Theorem 3.2.** `lemma_3_1` and the graph statements `theorem_3_2_graph` and
`theorem_3_2_chromatic` assume `n ≥ 1`, as the paper implicitly does. This convention is
confirmed by the author.

**Theorem 4.14.** The printed conclusion reads `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`; the formalization
uses the intended `= ∅`, expressed in `theorem_4_14` by `¬ ImagesMeet f σ`. This reading is
confirmed by the author.

**Theorem 4.14 and Corollary 4.15.** The dimension bounds in `theorem_4_14` and
`corollary_4_15` use a natural-number bound `m`; the negative-dimensional boundary cases
consisting only of the void complex are outside this encoding. This convention is confirmed
by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Finite-set Kneser theorem including `n = 0` | `theorem_3_2` | [`Kneser.lean`](IntersectionPatterns/Kneser.lean) |
| Prime-power Kneser-hypergraph lower bounds from general position | `kneserHypergraph_lower_bound`, `kneserHypergraph_chromatic_lower_bound` (restating `TopComb.not_familyColorable_kneserHypergraph`, `TopComb.le_familyChromatic_kneserHypergraph`) | [`Kneser.lean`](IntersectionPatterns/Kneser.lean), [`Hypergraph.lean`](../../lib/TopComb/Kneser/Hypergraph.lean) |
| Covers by families with no `r` pairwise disjoint members | `TopComb.sarkaria` | [`Sarkaria.lean`](../../lib/TopComb/Kneser/Sarkaria.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) and
[`papers/1502.00947`](../1502.00947/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Kneser` and `TopComb.Tverberg.Constraints.Ambient` for the color constraints;
* `TopComb.Tverberg.Number` for `tverbergNumber_le_iff`;
* `TopComb.PLApprox.Unconditional` for `plApproxInput` and general position;
* `TopComb.Kneser.Hypergraph` for the prime-power Kneser-hypergraph bounds;
* `TopComb.ColoredTverberg.Main` for `optimal_colored_tverberg`;
* `AdmissiblePrescribable.MWPos.LMLFinal` for `AdmissiblePrescribable.Final.mwInput`, through
  [`papers/2612.02152`](../2612.02152/README.md);
* `TverbergCounterexamples.Counterexample` for `amsw_almost_embedding` and
  `TverbergCounterexamples.Defs` for the deleted-product translations.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.
[`verification.log`](verification.log) is the output of a run.
The shared library statements are checked in [`Kneser.lean`](../../lib/Audit/Kneser.lean).

## Layout

```
IntersectionPatterns.lean               root module; imports the files below
IntersectionPatterns/Core.lean          constraints and prime-power/colored consequences
IntersectionPatterns/Colored.lean       colored Tverberg with the total-vertex hypothesis
IntersectionPatterns/Kneser.lean        Kneser graphs and hypergraph lower bounds
IntersectionPatterns/Obstructions.lean  deleted-product criterion and counterexamples
IntersectionPatterns/Equivariant.lean   Corollary 4.15 for all multiplicities
Audit.lean                              statements and axiom checks
scripts/verify.sh                       verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

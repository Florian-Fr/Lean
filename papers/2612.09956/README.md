# Fair splitting of necklaces with valued beads

> N. Alon, Z. Grabarz, J. Grytczuk, M. Więcławska, *Fair splitting of necklaces with valued beads*,
> [arXiv:2612.09956](https://arxiv.org/abs/2612.09956).

The package formalizes the splitting of a necklace with `k` colors between two thieves by `k + 1`
cuts that is fair and envy-free up to one bead, the lower bound `(t - 1)(k + 1)` for the number of
cuts, the splitting of a necklace with one color among three thieves by four cuts, and the results on
universal splittings: Gauss necklaces, the necklace `a⁶b²a²`, and necklaces with `cut(N) ≥ k + 2`.
These are the numbered theorems, propositions, lemmas and corollaries of Sections 1–5. The remaining
parts are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ValuedNecklaces`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1, criterion for bisections | `isEF1_bisection_iff` | [`Intervals.lean`](ValuedNecklaces/Intervals.lean) |
| Section 1.2, splittings without bounded cuts | `exists_isFair_isEF1` | [`Defs.lean`](ValuedNecklaces/Defs.lean) |
| Theorems 1.3 and 2.1, two thieves | `theorem_2_1`, `exists_isFair_isEF1_two` | [`TwoThieves.lean`](ValuedNecklaces/TwoThieves.lean) |
| Theorem 1.4, lower bound | `theorem_1_4` | [`LowerBound.lean`](ValuedNecklaces/LowerBound.lean) |
| Theorem 1.5, one color | `theorem_1_5` | [`ThreeThieves.lean`](ValuedNecklaces/ThreeThieves.lean) |
| Theorem 2.2 (Hobby and Rice, cited) | `TopComb.hobby_rice` | [`HobbyRice/Theorem.lean`](../../lib/TopComb/HobbyRice/Theorem.lean) |
| Corollary 2.5, one color | `corollary_2_5` | [`TwoThieves.lean`](ValuedNecklaces/TwoThieves.lean) |
| Corollary 2.6, cut and choose | `corollary_2_6` | [`TwoThieves.lean`](ValuedNecklaces/TwoThieves.lean) |
| Lemma 3.1, EF1 intervals | `lemma_3_1_a`, `lemma_3_1_b`, `lemma_3_1_c` | [`Intervals.lean`](ValuedNecklaces/Intervals.lean) |
| Lemma 3.2, Flip Lemma | `lemma_3_2` | [`Intervals.lean`](ValuedNecklaces/Intervals.lean) |
| Theorem 3.3, lower bound | `theorem_3_3` | [`LowerBound.lean`](ValuedNecklaces/LowerBound.lean) |
| Remark 3.4, envy up to `c` beads | `remark_3_4` | [`LowerBound.lean`](ValuedNecklaces/LowerBound.lean) |
| Lemma 4.1, flipping sequences | `lemma_4_1` | [`Intervals.lean`](ValuedNecklaces/Intervals.lean) |
| Corollary 4.2, one color, two cuts | `corollary_4_2` | [`Circle.lean`](ValuedNecklaces/Circle.lean) |
| Example 4.3, first part, windows | `flipSet_window`, `flipSet_windowCompl` | [`Windows.lean`](ValuedNecklaces/Windows.lean) |
| Lemma 4.4, discrete Darboux property | `lemma_4_4_a`, `lemma_4_4_b` | [`Intervals.lean`](ValuedNecklaces/Intervals.lean) |
| Section 4.3, universality | `forall_isFair_iff`, `cutNumber_le_iff`, `IsFairFlippingSequence.exists_isEF1` | [`Universal.lean`](ValuedNecklaces/Universal.lean) |
| Proposition 4.6, bracelets | `proposition_4_6` | [`Bracelets.lean`](ValuedNecklaces/Bracelets.lean) |
| Theorem 4.7, Gauss necklaces | `theorem_4_7`, `theorem_4_7_exists` | [`Gauss.lean`](ValuedNecklaces/Gauss.lean) |
| Proposition 4.9, the necklace `a⁶b²a²` | `proposition_4_9`, `isFairFlippingSequence_table` | [`Example.lean`](ValuedNecklaces/Example.lean) |
| Proposition 4.10, appending two beads | `proposition_4_10`, `proposition_4_10_exists` | [`Appending.lean`](ValuedNecklaces/Appending.lean) |
| Proposition 4.12, walks | `proposition_4_12` | [`Universal.lean`](ValuedNecklaces/Universal.lean) |
| Theorem 5.1, three thieves | `theorem_5_1` | [`ThreeThieves.lean`](ValuedNecklaces/ThreeThieves.lean) |
| Corollary 5.3, windows of a segment | `corollary_5_3_a`, `corollary_5_3_b` | [`Windows.lean`](ValuedNecklaces/Windows.lean) |
| Lemma 5.4, Shift Lemma | `lemma_5_4` | [`Windows.lean`](ValuedNecklaces/Windows.lean) |
| Lemma 5.6, good indices | `lemma_5_6` | [`ThreeThieves.lean`](ValuedNecklaces/ThreeThieves.lean) |
| Lemma 5.7, three indices | `lemma_5_7` | [`ThreeThieves.lean`](ValuedNecklaces/ThreeThieves.lean) |
| Lemma 5.8, consecutive indices | `lemma_5_8` | [`ThreeThieves.lean`](ValuedNecklaces/ThreeThieves.lean) |

**Not formalized:** Conjecture 1.2 beyond the cases of Theorems 1.3 and 1.5, among them the case
`t = 4`, `k = 1`, which the paper announces and sketches in Section 6; Conjecture 4.13 and Questions
4.11, 6.1 and 6.2, which are open; the second part of Example 4.3 on half-arcs, the other examples,
and the remarks except Remark 3.4; the statements on running times in Corollary 4.2 and in the
remarks; in Section 4.3 the parameter `f(N)` with `cut(N) ≥ f(N)`, the value `cut(N) = 2` for one
color and `m ≥ 2`, and the values of `cut(N)` found by computer (Table 3); in Section 4.7 the walk of
length 6 for `a⁶b²a²`, with its consequence on three cuts, and the experiments on walks; and the
sketches and experiments of Section 6.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| bundle, fair splitting | `bundle`, `IsFair` | [`Defs.lean`](ValuedNecklaces/Defs.lean) |
| number of cuts | `TopComb.Necklace.numCuts` | [`Necklace/NumberOfCuts.lean`](../../lib/TopComb/Necklace/NumberOfCuts.lean) |
| `M(B)`, `v°(B)`, EF1 | `TopComb.FairDivision.maxValue`, `TopComb.FairDivision.lowValue`, `TopComb.FairDivision.IsEF1` | [`FairDivision/EnvyFreeUpToOne.lean`](../../lib/TopComb/FairDivision/EnvyFreeUpToOne.lean) |
| `d(N, v)` | `maxDiff` | [`TwoThieves.lean`](ValuedNecklaces/TwoThieves.lean) |
| necklaces `N_{t,k}` and `N_{t,k,m}` | `lowerColor`, `lowerValue` | [`LowerBound.lean`](ValuedNecklaces/LowerBound.lean) |
| `M_c(B)`, EF`_c` | `topValue`, `IsEFc` | [`LowerBound.lean`](ValuedNecklaces/LowerBound.lean) |
| bisections that differ by a flip | `TopComb.FairDivision.IsFlip` | [`FairDivision/EnvyFreeUpToOne.lean`](../../lib/TopComb/FairDivision/EnvyFreeUpToOne.lean) |
| flipping sequence | `TopComb.FairDivision.IsFlipMatching`, `TopComb.FairDivision.flipSet` | [`FairDivision/FlippingSequences.lean`](../../lib/TopComb/FairDivision/FlippingSequences.lean) |
| numbers `L` and `H` | `lowLevel`, `highLevel` | [`Intervals.lean`](ValuedNecklaces/Intervals.lean) |
| `cut(N)` | `IsFairFlippingSequence`, `cutNumber` | [`Universal.lean`](ValuedNecklaces/Universal.lean) |
| family `𝓕_{N,r}` | `IsPart` | [`Bracelets.lean`](ValuedNecklaces/Bracelets.lean) |
| necklaces `a⁶b²a²` and `Ncc` | `sixTwoTwo`, `appendPair` | [`Example.lean`](ValuedNecklaces/Example.lean), [`Appending.lean`](ValuedNecklaces/Appending.lean) |
| flip graph `𝒢_r(N)` | `flipGraph` | [`Universal.lean`](ValuedNecklaces/Universal.lean) |
| windows, `L(P)`, `H(P)` | `window`, `windowCompl`, `segLow`, `segHigh` | [`Windows.lean`](ValuedNecklaces/Windows.lean) |
| too large, too small, good | `IsTooLarge`, `IsTooSmall`, `IsGood` | [`ThreeThieves.lean`](ValuedNecklaces/ThreeThieves.lean) |

**Necklaces and splittings.** A necklace with `n` beads is a map `b : Fin n → κ` to the set of
colors, and the beads are `0, …, n - 1`. A splitting among `t` thieves is a map
`p : Fin n → Fin t`, and `bundle p i` is the set of beads with the value `i`. The `k` colors are the
elements of `Fin k`; a color need not occur unless this is stated.

**Values.** The values are a function `v` to the real numbers with `0 ≤ v`. `topValue v c B` is the
largest value of a subset of `B` with at most `c` elements, which for nonnegative values is the sum
of the `c` largest values.

**Flipping sequences.** `IsFlipMatching m a b` states that `a 0, …, a (m - 1)`, `b 0, …, b (m - 1)`
are different. The bisection `(A_i, B_i)` is `(flipSet m a b i, flipSet m b a i)`. For a necklace,
`side A` is the bisection with the first part `A`, and `IsFairFlippingSequence b r m x y` states that
`x` and `y` give a flipping sequence of all `2 m` beads in which every bisection is fair and has at
most `r` cuts.

**The flip graph.** The vertices of `flipGraph b r` are the fair bisections `p` with at most `r` cuts,
as maps to `Fin 2`. Two vertices are adjacent if one arises from the other by the exchange of two
beads of one color that lie in different parts.

**Gauss necklaces.** The hypothesis of Theorem 4.7 is that every element of the finite set `κ` of
colors is the color of exactly two beads, and `k` is the number of elements of `κ`.

**The parameter `cut(N)`.** `cutNumber b` is the infimum of a set of natural numbers. For a nonempty
necklace in which every color occurs an even number of times this set is not empty, and
`cutNumber_le_iff` states that the infimum is attained. In particular it is attained in Theorem 4.7,
if the necklace is not empty. For the empty necklace the value is `0`.

**Bracelets.** In Proposition 4.6 the bracelet is a sequence of beads `z 0, z 1, …` with the period
`2 m` such that `z 0, …, z (2 m - 1)` are different. The circular intervals are
`{z j, …, z (j + m - 1)}`.

**Sequences on a circle.** In Corollary 5.3 and Lemmas 5.4 and 5.6–5.8 the terms are indexed by the
natural numbers. A sequence on the integers modulo `N` is a sequence with the period `N`, and a
segment of at most `N` consecutive indices is a set `{p, …, p + 2 m - 1}` of natural numbers.

## Differences from the paper

**Definition 1.1.** The criterion `isEF1_bisection_iff` for a bisection `(A, B)` with `v(A) ≥ v(B)`
assumes that `A` is not empty, as the paper implicitly does; for a set without beads there is no
bead `x ∈ A`.

**Theorem 2.1.** The statement assumes that the necklace has a bead, as the paper implicitly does;
without beads there are no beads `x` and `y`. `exists_isFair_isEF1_two` is the consequence on fair
bisections that are envy-free up to one bead, for all necklaces.

**Theorem 2.2.** The library states the theorem for integrable densities on the interval `[0, 1]`,
with the signs `(-1) ^ g x` of a monotone function `g` with values at most `r` in place of the cut
points.

**Corollary 2.6.** The valuation of the second thief is an arbitrary function on the sets of beads;
monotonicity is not assumed.

**Lemma 3.1 (a).** The sets are not required to be disjoint.

**Theorems 1.4 and 3.3.** `theorem_3_3` is the statement for the necklace `N_{t,k}`. `theorem_1_4`
also contains that every color occurs and that its number of beads is divisible by `t`.

**Corollary 4.2.** The statement also contains that the first part consists of the `m` beads from `g`
to `g + m - 1`, for some `g ≤ m`.

**Propositions 4.6 and 4.10.** The statements assume that the necklace has a bead, as the paper
implicitly does. The even numbers of beads of each color are the standing assumption of Section 4.3.

**Proposition 4.10.** The second assertion contains that each of the `k` colors occurs, an even
number of times.

**Theorems 1.5 and 5.1.** `theorem_1_5` assumes `m ≥ 1`, as Theorem 5.1 does. The divisions are
splittings with the number of cuts of Definition 1.1. Theorem 5.1 prints four cut points, which may
coincide, so that it corresponds to at most four cuts.

**Lemmas 5.4, 5.7 and 5.8.** Lemmas 5.4 and 5.8 assume `m ≥ 1`, as the paper implicitly does. Of the
statements on circular sequences only Lemma 5.7 assumes the period `3 m`.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| `cut(N)` does not depend on the names of the colors | `cutNumber_comp` | [`Appending.lean`](ValuedNecklaces/Appending.lean) |
| flipping sequences of fair bisections exist | `exists_isFairFlippingSequence` | [`Universal.lean`](ValuedNecklaces/Universal.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.FairDivision.EnvyFreeUpToOne` and `TopComb.FairDivision.FlippingSequences`: EF1, the Flip
  Lemma (`isEF1_or_isEF1_of_exchange`), fair divisions by rounds (`exists_isEF1_of_dvd`) and the
  discrete Darboux property (`IsFlipMatching.exists_mem_Icc`);
* `TopComb.Necklace.NumberOfCuts`, `TopComb.Necklace.SampledRounding` and
  `TopComb.Necklace.FairRounding`: the number of cuts, roundings of a Hobby–Rice partition
  (`exists_shares`) and fair roundings (`exists_fair_rounding`);
* `TopComb.HobbyRice.Theorem`: the Hobby–Rice theorem (`hobby_rice`).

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
ValuedNecklaces/Defs.lean           bundles and fair splittings
ValuedNecklaces/TwoThieves.lean     Theorem 2.1, Corollaries 2.5 and 2.6
ValuedNecklaces/LowerBound.lean     Theorems 1.4 and 3.3, Remark 3.4
ValuedNecklaces/Intervals.lean      Lemmas 3.1, 3.2, 4.1 and 4.4
ValuedNecklaces/Windows.lean        Example 4.3, Corollary 5.3, Lemma 5.4
ValuedNecklaces/Circle.lean         divisions of the circle, Corollary 4.2
ValuedNecklaces/ThreeThieves.lean   Theorems 1.5 and 5.1, Lemmas 5.6 to 5.8
ValuedNecklaces/Universal.lean      the parameter `cut(N)`, Proposition 4.12
ValuedNecklaces/Bracelets.lean      Proposition 4.6
ValuedNecklaces/Arrangements.lean   the induction for Theorem 4.7
ValuedNecklaces/Gauss.lean          Theorem 4.7
ValuedNecklaces/Example.lean        Proposition 4.9
ValuedNecklaces/Appending.lean      Proposition 4.10
Audit.lean                          statements and axiom checks
scripts/verify.sh                   verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

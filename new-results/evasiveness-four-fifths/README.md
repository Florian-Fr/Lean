# A four-fifths lower bound for the query complexity of monotone graph properties

**Improves the general lower bound for the Aanderaa–Karp–Rosenberg problem from a proportion 2/3 to
a proportion 4/5 of all pairs of vertices. The asymptotic proportion is formalized without
hypotheses.**

This package contains new results. They have not been published in a journal or on the arXiv.

A graph property on `n` vertices is a Boolean function of the `n(n-1)/2` edge variables that is
invariant under relabeling of the vertices; it is monotone if it is increasing or decreasing. Its
query complexity `D(f)` is the least depth of a deterministic decision tree that computes `f` by
asking whether pairs of vertices are edges. The Aanderaa–Karp–Rosenberg conjecture asserts that every
nonconstant monotone graph property is evasive, `D(f) = n(n-1)/2` (see C. A. Miller, *Evasiveness of
graph properties and topological fixed-point theorems*, Found. Trends Theor. Comput. Sci. 7 (2013),
[arXiv:1306.0110](https://arxiv.org/abs/1306.0110), Conjecture 1.1). R. L. Rivest and J. Vuillemin
proved `D(f) ≥ n²/16`, D. J. Kleitman and D. J. Kwiatkowski `n²/9`, and J. Kahn, M. Saks and
D. Sturtevant (*A topological approach to evasiveness*, Combinatorica 4 (1984)) proved the conjecture
for prime powers `n` and `D(f) ≥ n²/4 - o(n²)` for all `n`. T. Korneffel and E. Triesch
(Combinatorica 30 (2010)) raised the bound to `8n²/25 - o(n²)`, and R. Scheidweiler and E. Triesch
(SIAM J. Discrete Math. 27 (2013)) to `n²/3 - o(n²)`, a proportion `2/3 - o(1)` of all pairs.

**Theorem.** For every `ε > 0` there is a constant `C_ε` such that every nonconstant monotone graph
property `f` on `n` vertices satisfies `D(f) ≥ 2n²/5 - C_ε n^{31/20+ε}`.

So a proportion `4/5 - o(1)` of all pairs must be queried in the worst case, uniformly in the
property. The conjecture itself remains open. The theorem follows from a bound for each `n`
(Theorem 3): if `n + η = a + s + c` with prime powers `a`, `s`, `c`, `η ∈ {0, 1}` and
`n/6 ≤ a, s ≤ n/5`, then `D(f) ≥ min(10a², 10s², W(c))`, where `W(c) = c(c-1)/2 + c(n-c)` is the
number of pairs that meet a fixed `c`-set. The primes are supplied by an adaptation of the theorem of
K. Matomäki, J. Maynard and X. Shao on three primes with almost equal summands
([arXiv:1610.02017](https://arxiv.org/abs/1610.02017)) to unequal centers (Lemma 11); the theorem of
K. Halupczok on two primes in short intervals ([arXiv:1212.4406](https://arxiv.org/abs/1212.4406))
gives the weaker bound `2n²/5 - O_ε(n^{5/3+ε})`.

Theorem 3 and the asymptotic proportion are formalized without hypotheses, for increasing and
decreasing properties and every decision tree that computes the property. For the proportion, the formal
proof uses a three-primes theorem with two primes in a window of proportional length. The sharper
error term of Theorem 2 is formalized with the existence of the primes, the conclusion of Lemma 11
in the form that its proof gives, as the hypothesis `MMSPrimeInput`; this is a definition, not an axiom. The finite statement on graphs with five marked vertices (Lemma 7)
is proved in Lean by a translation into a propositional formula with 38,048 clauses and a certificate
of unit-propagation steps checked by the kernel; the formal proof does not use the computer search of
the manuscript. Every result below is proved without `sorry` and depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. The Lean code is part of the library; this package
collects the results. Names are in `TopComb.Evasive.FourFifths.Three` unless another namespace is
given. [`formalization.yaml`](formalization.yaml) records the same information in machine-readable
form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Theorem 2, with the existence of the primes of Lemma 11 as the hypothesis `MMSPrimeInput`: `D(f) ≥ 2n²/5 - C_ε n^{31/20+ε}` for every nonconstant increasing or decreasing graph property | `TopComb.Evasive.FourFifths.Three.mms_monotone` | [`ThreeVerified.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeVerified.lean) |
| The proportion: for every `δ > 0` and all large `n`, `D(f) ≥ (4/5 - δ) n(n-1)/2`, without hypotheses | `TopComb.Evasive.FourFifths.Three.four_fifths_fraction_monotone` | [`ProportionalPrimes.lean`](../../lib/TopComb/Evasive/FourFifths/ProportionalPrimes.lean) |
| The proportional-prime-window theorem used for this conclusion | `TopComb.NumberTheory.ThreePrimeWindows.three_primes_two_in_window` | [`ThreePrimes.lean`](../../lib/TopComb/NumberTheory/ThreePrimeWindows/ThreePrimes.lean) |
| The proportion: for every `δ > 0` and all large `n`, `D(f) ≥ (4/5 - δ) n(n-1)/2`, with the hypothesis of Lemma 11 | `TopComb.Evasive.FourFifths.Three.mms_fraction_monotone` | [`ThreeVerified.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeVerified.lean) |
| Theorem 3 for increasing and decreasing properties and every decision tree that computes the property | `TopComb.Evasive.FourFifths.Three.arithmetic_monotone` | [`ThreeVerified.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeVerified.lean) |
| Theorem 3 for nonconstant increasing properties (`GraphProperty`, `DecidesWithin`) | `TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers` | [`ThreeVerified.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeVerified.lean) |
| Section 7.1: `D(f) ≥ 2n²/5 - 21 n^{1+α}` for large `n` if primes `a`, `s` lie in the intervals `[⌊n/5⌋ - 2⌈n^α⌉, ⌊n/5⌋ - ⌈n^α⌉]`, and `D(f) ≥ 2n²/5 - (4L+1) n^{1+α}` if they lie in `[n/5 - H(n), n/5]` with `H(n) ≤ L n^α` | `TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound`, `primeWindow_lower_bound` | [`ThreeVerified.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeVerified.lean) |
| Lemma 7: no function on graphs with five marked vertices satisfies the conditions (see the notes) | `TopComb.Evasive.FiveBlocks.marked_no_solution` | [`FiniteVerified.lean`](../../lib/TopComb/Evasive/FourFifths/FiniteVerified.lean) |
| The proof of Lemma 7: the formula with 38,048 clauses is unsatisfiable, and the translation of the conditions into it | `TopComb.Evasive.FourFifths.Certificate.formula_unsat`, `TopComb.Evasive.FiveBlocks.marked_no_solution_of_unsat` | [`VerifiedUnsat.lean`](../../lib/TopComb/Evasive/FourFifths/VerifiedUnsat.lean), [`MarkedNoSolution.lean`](../../lib/TopComb/Evasive/FourFifths/MarkedNoSolution.lean) |
| Lemma 4: the orbit complex of a `p`-group is rationally acyclic in positive degrees, and the Euler identity (1) for the orbits of a cyclic group | `TopComb.Evasive.FourFifths.restriction_orbit_hZero`, `TopComb.Evasive.FourFifths.cyclicEuler` | [`OrbitTopology.lean`](../../lib/TopComb/Evasive/FourFifths/OrbitTopology.lean), [`CyclicTopology.lean`](../../lib/TopComb/Evasive/FourFifths/CyclicTopology.lean) |
| Lemma 5: five blocks of equal prime-power size `q` need `10q²` queries | `TopComb.Evasive.FourFifths.Blocks.equal_five_cards` | [`EqualFive.lean`](../../lib/TopComb/Evasive/FourFifths/EqualFive.lean) |
| Lemma 6, with Lemma 5 as a hypothesis: graphs supported on at most `5q` vertices are rejected, and `f(K_{r,5q}) = 1` | `boundary_small_of_equal`, `boundary_spanning_cut_of_equal` | [`ThreeRestriction.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeRestriction.lean) |
| Proposition 8, with Lemma 7 as a hypothesis: `f(K_{q,n-q}) = 0` if `5q ≤ n ≤ 6q` and `D(f) < 10q²` | `TopComb.Evasive.FourFifths.Blocks.cut_five_of_marked_obstruction`, `actual_cut_of_marked_obstruction` | [`CutFive.lean`](../../lib/TopComb/Evasive/FourFifths/CutFive.lean), [`ThreeMain.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeMain.lean) |
| Lemma 9: inserting a clique on one side of a rejected cut | `add_on` | [`ThreePartition.lean`](../../lib/TopComb/Evasive/FourFifths/ThreePartition.lean) |
| Lemma 10: the two cut values from the rejected cliques | `automatic_on` | [`ThreePartition.lean`](../../lib/TopComb/Evasive/FourFifths/ThreePartition.lean) |

The definitions in the statements are `TopComb.Evasive.FourFifths.GraphProperty` and
`TopComb.Evasive.FourFifths.DecidesWithin` in
[`GraphBridge.lean`](../../lib/TopComb/Evasive/FourFifths/GraphBridge.lean), `MMSPrimeInput` in
[`ThreeAsymptotic.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeAsymptotic.lean),
`SymmetricShortIntervals`, `PrimeWindow` and `ceilWindow` in
[`ThreeNumeric.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeNumeric.lean), `W` in
[`ThreePartition.lean`](../../lib/TopComb/Evasive/FourFifths/ThreePartition.lean), `PrimePower` in
[`ThreeFinite.lean`](../../lib/TopComb/Evasive/FourFifths/ThreeFinite.lean),
`TopComb.Evasive.FiveBlocks.MarkedAxioms` in
[`MarkedCore.lean`](../../lib/TopComb/Evasive/FourFifths/MarkedCore.lean), and the decision trees
`TopComb.DecisionTree` of the library in [`DecisionTree.lean`](../../lib/TopComb/Evasive/DecisionTree.lean).

## Idea of the proof

Partition the vertices into five blocks of prime-power size `q` and a remainder of size at most `q`.
The fixed-point method of Kahn, Saks and Sturtevant applies to restrictions of `f` that are invariant
under a `p`-group: if `D(f)` is smaller than the number of free edges, the complex of rejected graphs
is collapsible, so the complex of rejected unions of orbits is rationally acyclic by Smith theory,
and the fixed-point complexes of further permutations satisfy Euler identities (Lemma 4). For five
blocks and no remainder a cyclic shift of the blocks gives a contradiction below `10q²` queries
(Lemma 5). With a remainder the restriction of `f` to unions of complete bipartite graphs between the
parts becomes a Boolean function `v` on graphs on five vertices, some of them marked as adjacent to
the remainder. Monotonicity, an inequality from exchanging the remainder with part of a block, and
rational acyclicity of the complexes `L_X` cannot all hold if `f` accepts the cut `K_{q,n-q}`
(Lemma 7 and Proposition 8). Lemma 7 is a finite statement; the manuscript proves it by an exhaustive
computer search with Euler equations and pairings of integral cycles and cochains.

A second group action, by affine maps on a set of prime-power size `c`, inserts a clique on one side of
a rejected cut without changing the value of `f` below `W(c)` queries (Lemma 9). Applying both
arguments to `f` and to the dual property `f*(G) = 1 - f(complement of G)`, once with block size `a`
and once with block size `s`, makes the values of two cuts incompatible, which proves Theorem 3. The
asymptotic bound comes from primes `a`, `s` slightly below `n/5` with `n + η - a - s` prime.
For the proportion alone, it suffices to have two primes in windows of length proportional to `n`,
with arbitrarily small positive proportionality constant. The formal proof of this number-theoretic
input uses prime weights, transference and the three-primes theorem in proportional windows.

The formal proof of Lemma 7 does not use the search. The conditions of Lemma 7, with the Euler
equations and the homology vanishing that the manuscript derives from Condition 4, are translated
into a propositional formula with 38,048 clauses, the Euler equations through binary decision
diagrams; the translation is proved correct, and the unsatisfiability of the formula is checked by the kernel from a
certificate of unit-propagation steps.

## Not formalized

* Lemma 11, the existence of primes `a`, `s`, `c` with `a + s + c = n + η` and `a`, `s` in short
  intervals below `n/5`, and the estimates of Matomäki, Maynard and Shao, of R. C. Baker, G. Harman
  and J. Pintz and of B. Green and T. Tao on which it rests. The sharper error term of Theorem 2 takes the conclusion as the
  hypothesis `MMSPrimeInput`; the asymptotic proportion does not.
* The theorem of Halupczok used in Section 7.1. `shortInterval_lower_bound` takes the existence of the
  primes as a hypothesis.
* The computer search of Section 9 and the assignment of Section 8.4 (`five_blocks.cpp` and
  `euler_only.py`); they are separate from the formal proof.

## Notes on the statements

* A graph on a finite vertex type `V` is a set of `PotentialEdge V`, the unordered pairs of distinct
  vertices. In `arithmetic_monotone`, `mms_monotone` and `mms_fraction_monotone` a property is a
  function `g : Set (PotentialEdge V) → Bool` that is monotone or antitone, invariant under all
  permutations of `V`, and nonconstant. `GraphProperty V` is a nonconstant increasing property: it
  is monotone, invariant, `false` on the empty graph and `true` on the complete graph.
* A decision tree (`TopComb.DecisionTree (PotentialEdge V) Bool`) asks whether a pair is an edge and
  may ask the same pair again; its depth is the greatest number of questions on a branch. The
  theorems bound every `k` for which a tree of depth at most `k` computes the property, which is a
  bound for `D(f)`. `DecidesWithin f k` states that such a tree exists.
* Theorem 3: `PrimePower q` means `q = p^t` with `p` prime and `t > 0`; the ranges are `n + η = a + s + c`,
  `η ≤ 1`, `5a ≤ n ≤ 6a` and `5s ≤ n ≤ 6s`, and `W n c = c.choose 2 + c * (n - c)`.
* `MMSPrimeInput` states: for every `θ` with `11/20 < θ < 3/5` and all sufficiently large `n` there
  are primes `a`, `s`, `c` with `a + s + c = n + η`, where `η = 1` for even `n` and `η = 0` for odd
  `n`, and `⌊n/5⌋ - 2H ≤ a, s ≤ ⌊n/5⌋ - H` with `H = ⌊(n/1000)^θ⌋`. These are the intervals chosen in
  the proof of Lemma 11; the printed statement of the lemma records only `n/5 - O(n^θ) ≤ a, s ≤ n/5`.
  In `mms_monotone` the constant depends only on `ε`, and the bound holds for all `n`.
* `shortInterval_lower_bound` and `primeWindow_lower_bound` are stated for nonconstant increasing
  properties (`GraphProperty`). With `α = 2/3 + ε` and the intervals of Section 7.1 the first gives the
  bound `2n²/5 - O(n^{5/3+ε})` from Halupczok's theorem.
* Lemma 7: `v : Finset E → Finset (Fin 5) → Bool` with `E = PotentialEdge (Fin 5)`. `MarkedAxioms v`
  contains Conditions 1–3 as printed and, in place of Condition 4, two of its consequences for every
  marking `X` other than `∅` and all of `Fin 5`: the reduced rational homology of `L_X` vanishes in
  every positive degree, and the Euler identity of Section 8.2 holds for every permutation that
  preserves `X`. So `marked_no_solution` implies Lemma 7 as printed.
* Lemmas 4 to 10 and Proposition 8 are proved as parts of the proof of Theorem 3, in the forms that it
  uses. Lemma 4 is proved with rational coefficients for the acyclicity, and the Euler identity for a
  cyclic group acting on a family whose complex is a mod-`p` cohomology disk. Lemma 6 and
  Proposition 8 take Lemmas 5 and 7 as hypotheses (`EqualFiveInput`, and the statement of
  `marked_no_solution`), which `equal_five_cards` and `marked_no_solution` discharge in
  `arithmetic_three_prime_powers`. The assertion of Lemma 6 on graphs whose complement is supported
  on at most `5q` vertices is the first assertion for the dual property.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays through Lean's kernel the modules in
`TopComb/Evasive/FourFifths` and `TopComb/NumberTheory/ThreePrimeWindows`. The rest of the library
is replayed by `../../lib/scripts/verify.sh`.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).

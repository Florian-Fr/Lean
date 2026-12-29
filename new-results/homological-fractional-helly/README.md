# Fractional Helly theorems from Betti numbers of small intersections

This package contains new results. They have not been published in a journal or on the arXiv.

Let `A_1, …, A_n` be arbitrary subsets of `ℝ^d`, `d ≥ 1`. For a nonempty set `S` of indices let
`A_S` be the intersection of the sets `A_i` with `i ∈ S`, and let `b_q(S)` be the dimension of the
homology of `A_S` in degree `q` with coefficients in the field with two elements.

**Theorem.** For all `d` and `B` there is a constant `c > 0` with the following property. Suppose
that `b_q(S)` is finite and at most `B` whenever `|S| + q ≤ d`. If at least `α * binom(n, d+1)` of
the `(d+1)`-element sets `S` have `A_S ≠ ∅`, then some `c * α * n` of the sets `A_i` have a common
point.

Only intersections of at most `d` sets enter the condition, and only finitely many Betti numbers.
The sets need not be open, closed or semialgebraic.

For convex sets this is the fractional Helly theorem of M. Katchalski and A. Liu. G. Kalai and R.
Meshulam conjectured that it holds if the homology of the intersections of `k` sets grows at most
polynomially in `k` (Conjectures 6 and 7 in G. Kalai, *Combinatorial expectations from commutative
algebra*, Oberwolfach Reports 1, 2004, 1729–1734). The theorem implies two published forms of this
conjecture, since a bound for all `k` bounds the finitely many numbers that are used. In the form of
S. Avvakumov, M. Bin and X. Goaoc, *Intersection patterns of set systems on manifolds with slowly
growing homological shatter functions* ([arXiv:2601.02920](https://arxiv.org/abs/2601.02920),
Conjecture 1), the bound is `O(k^d)` in the degrees up to `d`, and `c * α` is replaced by a number
that depends only on `α`, `d` and the bound. In the form of I. Bárány and G. Kalai, *Helly-type
problems* ([arXiv:2108.08804](https://arxiv.org/abs/2108.08804), Conjecture 2.6), the sum of all
reduced Betti numbers is at most `γ * k^(d+1)`. Earlier results treat bounded Betti numbers (X.
Goaoc, A. F. Holmsen and Z. Patáková, [arXiv:2103.09286](https://arxiv.org/abs/2103.09286)) and
slowly growing ones (Avvakumov, Bin and Goaoc).

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean code is part of the library, in the
modules `Shatter…` of [`TopComb/AlgebraicHelly`](../../lib/TopComb/AlgebraicHelly) and
[`TopComb/Leray`](../../lib/TopComb/Leray); this package collects the results. Names are in
`TopComb.AlgebraicHelly`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Fractional Helly theorem with bounded Betti numbers for `s + q ≤ d` | `shatter_fractionalHelly_modTwo` | [`ShatterHellyMain.lean`](../../lib/TopComb/AlgebraicHelly/ShatterHellyMain.lean) |
| The same with reduced Betti numbers | `shatter_fractionalHelly_reducedModTwo` | [`ShatterPolynomialHelly.lean`](../../lib/TopComb/AlgebraicHelly/ShatterPolynomialHelly.lean) |
| Conjecture of Kalai and Meshulam in the form of arXiv:2601.02920, for an arbitrary bound `Ψ(k)` | `shatter_fractionalHelly_growth` | [`ShatterTotalBetti.lean`](../../lib/TopComb/AlgebraicHelly/ShatterTotalBetti.lean) |
| Conjecture of Kalai and Meshulam in the form of arXiv:2108.08804, with the sum of the Betti numbers | `shatter_fractionalHelly_totalBetti` | [`ShatterTotalBetti.lean`](../../lib/TopComb/AlgebraicHelly/ShatterTotalBetti.lean) |
| Reduced Betti numbers, for all `n ≥ d + 1` | `shatter_fractionalHelly_reducedModTwo_of_succ_le` | [`ShatterTotalBetti.lean`](../../lib/TopComb/AlgebraicHelly/ShatterTotalBetti.lean) |
| Reduced Betti numbers of size at most `C * k^d`, with an explicit constant | `shatter_fractionalHelly_polynomial` | [`ShatterPolynomialHelly.lean`](../../lib/TopComb/AlgebraicHelly/ShatterPolynomialHelly.lean) |
| Coefficients in a field of characteristic two with at least `n` elements | `shatter_fractionalHelly_charTwo` | [`ShatterHellyMain.lean`](../../lib/TopComb/AlgebraicHelly/ShatterHellyMain.lean) |
| Vanishing of the Koszul cohomology for open sets in weights greater than `d` | `openSource_vandermonde_weight` | [`ShatterHellyMain.lean`](../../lib/TopComb/AlgebraicHelly/ShatterHellyMain.lean) |

## Idea of the proof

The singular cochains of the sets `A_S` form a graded module over the polynomial ring with one
variable for each set. For open sets the Koszul complex of the variables consists of Čech complexes
of subfamilies. Since open subsets of `ℝ^d` have no homology in degrees `q ≥ d`, its cohomology
vanishes in weights greater than `d`.

Let `t` be the largest number of sets with a common point. Then `t` linear forms, chosen with a
Vandermonde matrix, can replace the `n` variables, and the same vanishing holds. In a spectral
sequence this bounds the number of intersecting `(d+1)`-tuples by terms with a factor `t` and ranks
of maps between homology groups in degrees `q` of intersections of `s` sets with `s + q ≤ d`.

For arbitrary sets, finitely many singular simplices are chosen in `d + 1` stages such that each
map from one stage to the next has rank at most `b_q(S)`. Small neighborhoods of these simplices are
open sets with the same intersection pattern, and the ranks of the composed maps give the bound.

## Not formalized

* The bound with separate terms for the Betti numbers of all intersections, which is sharper than
  the formal statement with one bound `B`.
* Homology with coefficients in fields of characteristic other than two.

## Notes on the statements

* The constant is explicit: there are at least `α * n / (B * d * 2^(d+1) * (d+1)!)` sets with a
  common point. For the polynomial bound `C * s^d` one has `B = C * d^d + 1`.
* The statements in `ShatterTotalBetti.lean` hold for all `n ≥ d + 1`. The other ones assume
  `n ≥ 2(d+1)`. For smaller `n` and `α > 0` some `d + 1 ≥ n/2` sets have a common point.
* The survey of Bárány and Kalai speaks of the fractional Helly property of order `d` and does not
  name the coefficients. The formal statement is about `(d+1)`-tuples and coefficients in the field
  with two elements. The sum of the Betti numbers is bounded by bounding all finite partial sums.
* Finite Betti numbers are a separate hypothesis, since the dimension of a vector space of infinite
  dimension is zero in Mathlib.
* `ℝ^d` is a real normed space of dimension `d`. Homology is singular homology. For the empty set
  the reduced homology in degrees `q ≥ 0` is zero.
* The conclusion is stated with a set `S` of indices for which `A_S` is not empty.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules through Lean's kernel. A further audit file is
[`ShatterGeometricMain.lean`](../../lib/Audit/ShatterGeometricMain.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).

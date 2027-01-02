# Bounds for lattice points in terms of volume and successive minima

> J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*,
> [arXiv:2610.41125](https://arxiv.org/abs/2610.41125).

The formalization covers all numbered results of the paper. For a convex body `K` and a lattice `Λ`
in `ℝ^n` with the successive minima `λ_i = λ_i((K − K)/2, Λ)`, Theorem 1.1 is the upper bound
`#(K ∩ Λ) ≤ vol(K)/det(Λ) · ∏ (1 + i λ_i/2)` conjectured by U. Betke, M. Henk and J. M. Wills,
together with the characterization of the case of equality. Theorem 1.2, Corollary 1.3 and Theorem
1.4 are lower bounds for the number of lattice points in the interior, and Remark 8.2 shows that the
symmetric lower bound in Conjecture 1.1 does not hold in dimension three.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`LatticePointBounds`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Equation (1.1), Minkowski's second theorem (cited) | `equation_1_1_left`, `equation_1_1_right` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Conjecture 1.1, equation (1.3) | `theorem_1_1` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Conjecture 1.1, equation (1.4), for `n ≤ 2` | `LowerBoundConjecture`, `lowerBoundConjecture_of_le_two` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Conjecture 1.1, equation (1.5), negation for `n = 3` | `SymmetricBoundConjecture`, `not_symmetricBoundConjecture` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean), [`SymmetricBound.lean`](LatticePointBounds/SymmetricBound.lean) |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_eq_iff` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Consequence of Theorem 1.1 | `upper_bound_by_minima` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Theorem 1.2 | `theorem_1_2` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Corollary 1.3 | `corollary_1_3` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Comparison of Theorem 1.2 and Corollary 1.3 | `corollary_1_3_bound_le`, `corollary_1_3_bound_eq_iff` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Theorem 1.4 | `theorem_1_4`, `theorem_1_4_eq` | [`MainTheorems.lean`](LatticePointBounds/MainTheorems.lean) |
| Theorem 2.1 (Freyer, Lucas, cited) | `theorem_2_1` | [`Reduction.lean`](LatticePointBounds/Reduction.lean) |
| Lemma 2.2 (Freyer, Lucas, cited) | `lemma_2_2` | [`Reduction.lean`](LatticePointBounds/Reduction.lean) |
| Lemma 3.1 | `lemma_3_1` | [`Reduction.lean`](LatticePointBounds/Reduction.lean) |
| Definition 3.2, characterization and examples | `definition_3_2_iff`, `isFullyShifted_cornerSimplex`, `not_isFullyShifted_box` | [`Reduction.lean`](LatticePointBounds/Reduction.lean) |
| Proposition 3.3 | `proposition_3_3` | [`Reduction.lean`](LatticePointBounds/Reduction.lean) |
| Lemma 4.1 | `card_eq_one_add_sum_supportCount`, `lemma_4_1` | [`Cells.lean`](LatticePointBounds/Cells.lean) |
| Proposition 4.2, equation (4.5) | `equation_4_5`, `proposition_4_2` | [`Cells.lean`](LatticePointBounds/Cells.lean) |
| Lemma 4.3, equation (4.6) | `lemma_4_3`, `equation_4_6` | [`Cells.lean`](LatticePointBounds/Cells.lean) |
| Proposition 5.1 | `proposition_5_1`, `proposition_5_1_max` | [`OrderedSequences.lean`](LatticePointBounds/OrderedSequences.lean) |
| Corollary 5.2 | `corollary_5_2` | [`OrderedSequences.lean`](LatticePointBounds/OrderedSequences.lean) |
| Lemma 6.1 | `lemma_6_1` | [`EqualityCase.lean`](LatticePointBounds/EqualityCase.lean) |
| Lemma 6.2 | `lemma_6_2` | [`EqualityCase.lean`](LatticePointBounds/EqualityCase.lean) |
| Lemma 7.1 | `lemma_7_1` | [`InteriorPoints.lean`](LatticePointBounds/InteriorPoints.lean) |
| Section 7, the coefficient in (1.7) | `interior_simplex_count`, `coefficient_one_half_optimal` | [`InteriorPoints.lean`](LatticePointBounds/InteriorPoints.lean) |
| Lemma 8.1 | `lemma_8_1` | [`InteriorPoints.lean`](LatticePointBounds/InteriorPoints.lean) |
| Section 8, fully shifted planar bodies | `planar_product_bound` | [`InteriorPoints.lean`](LatticePointBounds/InteriorPoints.lean) |
| Remark 8.2 | `remark_8_2`, `remark_8_2_count`, `remark_8_2_count_dilate` | [`SymmetricBound.lean`](LatticePointBounds/SymmetricBound.lean) |
| Remark 8.2, original version | `remark_8_2_original`, `OriginalSymmetricBoundConjecture`, `not_originalSymmetricBoundConjecture` | [`SymmetricBound.lean`](LatticePointBounds/SymmetricBound.lean) |

**Not formalized:** the following remarks of the text, none of which is used in a proof.

* Section 1: the limit `G(tK, Λ)/t^n → vol(K)/det(Λ)`; the remark that a bound of the form
  `∏ (2/λ_i + c_i)` yields Minkowski's upper bound; the sentence that the bound `∏ (2/λ_i + i)` is
  weaker than the conjectured bound (1.2); the comparison of first-order terms after Corollary 1.3.
* Section 3: the example of a compression in Figure 1, and the remark that the decreasingly ordered
  list of the intercepts can only increase under a compression.
* Section 7: the expansion of the number of interior lattice points of `m Δ_n`.
* Remark 8.2: the description of the cube `[0, 2]³` with this lattice by the parallelepiped `M₁₂`.

The bound (1.4) for `n ≥ 3` is stated as the definition `LowerBoundConjecture`; it is
not decided here or in the paper. The conjecture (1.2) is not stated.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| convex body | `IsConvexBody` | [`Defs.lean`](LatticePointBounds/Defs.lean) |
| `K_s = (K − K)/2` | `TopComb.GeometryOfNumbers.halfDifference` | [`GeometryOfNumbers/LatticeCoordinates.lean`](../../lib/TopComb/GeometryOfNumbers/LatticeCoordinates.lean) |
| successive minimum `λ_i(K_s, Λ)` | `succMin`, `isLeast_succMin` | [`Defs.lean`](LatticePointBounds/Defs.lean) |
| `G(B)` for the lattice `ℤ^n` | `TopComb.GeometryOfNumbers.integerPoints` | [`GeometryOfNumbers/ShakingIntegerPoints.lean`](../../lib/TopComb/GeometryOfNumbers/ShakingIntegerPoints.lean) |
| anti-blocking body, axial intercepts | `TopComb.GeometryOfNumbers.IsAntiBlocking`, `TopComb.GeometryOfNumbers.intercept` | [`GeometryOfNumbers/AntiBlockingBodies.lean`](../../lib/TopComb/GeometryOfNumbers/AntiBlockingBodies.lean) |
| shaking `sh_i K` | `TopComb.GeometryOfNumbers.shake` | [`GeometryOfNumbers/CoordinateShaking.lean`](../../lib/TopComb/GeometryOfNumbers/CoordinateShaking.lean) |
| diagonal compression `C_ij B` | `TopComb.GeometryOfNumbers.compress` | [`GeometryOfNumbers/DiagonalCompression.lean`](../../lib/TopComb/GeometryOfNumbers/DiagonalCompression.lean) |
| fully shifted body (Definition 3.2) | `TopComb.GeometryOfNumbers.IsFullyShifted` | [`GeometryOfNumbers/FullyShiftedBodies.lean`](../../lib/TopComb/GeometryOfNumbers/FullyShiftedBodies.lean) |
| section volume `V_S` | `TopComb.GeometryOfNumbers.sectionVolume` | [`GeometryOfNumbers/CoordinateSections.lean`](../../lib/TopComb/GeometryOfNumbers/CoordinateSections.lean) |
| `N_T` | `supportCount` | [`Cells.lean`](LatticePointBounds/Cells.lean) |
| `c(S, T)`, `w_S` | `TopComb.GeometryOfNumbers.blockCoeff`, `TopComb.GeometryOfNumbers.sectionWeight` | [`GeometryOfNumbers/LatticePointsBySections.lean`](../../lib/TopComb/GeometryOfNumbers/LatticePointsBySections.lean) |
| simplices `Δ_n`, `m Δ_n` | `standardSimplex`, `TopComb.GeometryOfNumbers.cornerSimplex` | [`EqualityCase.lean`](LatticePointBounds/EqualityCase.lean), [`GeometryOfNumbers/StandardSimplices.lean`](../../lib/TopComb/GeometryOfNumbers/StandardSimplices.lean) |
| affine lattice transformation | `TopComb.GeometryOfNumbers.affineLatticeMap` | [`GeometryOfNumbers/LatticeSimplexImages.lean`](../../lib/TopComb/GeometryOfNumbers/LatticeSimplexImages.lean) |
| the lattice and the cube of Remark 8.2 | `evenLattice`, `cube` | [`SymmetricBound.lean`](LatticePointBounds/SymmetricBound.lean) |

**Lattices.** A lattice is a discrete `ℤ`-submodule `Λ` of `EuclideanSpace ℝ (Fin n)` that spans the
space, `det Λ` is Mathlib's `ZLattice.covolume Λ`, and `G(S, Λ)` is the cardinality of the finite
set `S ∩ Λ`. The volume is the Lebesgue measure.

**Successive minima.** `succMin Λ K i` is the minimum for the index `1 ≤ i ≤ n` as in the paper. It
is defined by the successive minima of TauCeti, which have the indices `0, …, n − 1` and are infima.
`isLeast_succMin` shows that it is the minimum in the paper's definition.

**Coordinates.** In Sections 2 to 8 anti-blocking bodies are subsets of the coordinate space
`Fin n → ℝ` with the Lebesgue measure. The coordinates have the indices `0, …, n − 1`, so that
`i : Fin n` stands for the number `i + 1`, and this number appears in the weights `w_S` and in
products such as `∏ (1 + i/b_i)`.

**The numbers `c(S, T)`.** With `T = {s_{r_1}, …, s_{r_ℓ}}`, the difference `r_h − r_{h−1}` is the
number of `s ∈ S` with `s ≤ s_{r_h}` that are greater than all smaller elements of `T`; `blockCoeff`
uses this number. The condition `max T = max S` is stated as `∀ s ∈ S, ∃ t ∈ T, s ≤ t`.

## Differences from the paper

**Dimension zero.** The statements include `n = 0` where they make sense. Lemma 7.1 is stated for
`n = k + 1`.

**Corollary 1.3.** The text after the corollary compares it with Theorem 1.2 for `n ≥ 3`. The
inequality between the two bounds, `corollary_1_3_bound_le`, is stated for every `n`, and the case
of equality, `corollary_1_3_bound_eq_iff`, for `n ≥ 1`; for `n ≤ 2` the condition on
`λ_1, …, λ_{n−1}` holds trivially.

**Theorem 1.4.** The statement on equality, `theorem_1_4_eq`, also contains that the bodies
`m conv(0, b_1, b_2)` with `m ≥ 2` satisfy `λ_2 ≤ 1`.

**Theorem 2.1.** The paper states the reduction for `ℤ^n` after a change of coordinates. The formal
statement is for an arbitrary lattice `Λ` and gives an anti-blocking body `B` with
`vol(B) = vol(K)/det(Λ)`, where `B` is compared with the lattice `ℤ^n` and `K` with `Λ`.

**Proposition 3.3.** The ordered intercepts of `B` are described as any nonincreasing sequence `b`
of the form `b i = intercept B (σ i)` with a permutation `σ`. The formal proof takes a minimizer of
the integral of `exp (∑ h x_h)` instead of a maximizer of a linear moment.

**Proposition 5.1.** The statement is for every natural number `k`; for `k > n` both sums are empty.
The formal proof is by induction on the largest element of the sets and does not use sums over
permutations.

**Section 7.** The sentence that the coefficient `1/2` in (1.7) cannot be decreased is formalized as
follows: for `n ≥ 1`, every lattice `Λ` and every `c < 1/2` there is a convex body `K` with
`#(int K ∩ Λ) < vol(K)/det(Λ) · (1 − c ∑ i λ_i)`.

**Lemma 8.1.** The statement does not use names for `h = ⌈q⌉ − 1` and `δ = q − h`; the term `p − δ`
is written as `p − (q − (⌈q⌉ − 1))`.

**Remark 8.2.** `remark_8_2_original` treats the version with the number of lattice points of the
body: for `1/2 < s < 1` the body `s K` has `13` lattice points and the conjectured bound is
`32 (s − 1/4)³`, which is greater than `13` for all `s < 1` close to `1`. The conjecture with this
number is the definition `OriginalSymmetricBoundConjecture`, and its negation for `n = 3` is
`not_originalSymmetricBoundConjecture`.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/GeometryOfNumbers/`: shakings and compressions, anti-blocking and fully shifted bodies,
  the sections of a body with coordinate subspaces, lattice simplices, and the bounds for the number
  of lattice points in a finite-dimensional Euclidean space;
* TauCeti: successive minima, Minkowski's second theorem for symmetric convex bodies, and the
  Brunn–Minkowski inequality;
* `TopComb/MetricConvergence/HausdorffLimits.lean` and
  `TopComb/PowerDiagrams/ConvexConvergence.lean`: Blaschke's selection theorem and the convergence
  of integrals over convex bodies.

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
LatticePointBounds/Defs.lean               convex bodies and successive minima
LatticePointBounds/MainTheorems.lean       Section 1
LatticePointBounds/Reduction.lean          Sections 2 and 3
LatticePointBounds/Cells.lean              Section 4
LatticePointBounds/OrderedSequences.lean   Section 5
LatticePointBounds/EqualityCase.lean       Lemmas 6.1 and 6.2
LatticePointBounds/InteriorPoints.lean     Section 7, Lemma 8.1
LatticePointBounds/SymmetricBound.lean     Remark 8.2
Audit.lean                                 statements and axiom checks
scripts/verify.sh                          verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

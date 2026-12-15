# Splitting loops and necklaces: Variants of the square peg problem

> J. Aslam, S. Chen, F. Frick, S. Saloff-Coste, L. Setiabrata, H. Thomas,
> *Splitting loops and necklaces: Variants of the square peg problem*, Forum Math. Sigma 8,
> e5 (2020), [arXiv:1806.02484](https://arxiv.org/abs/1806.02484).

The package formalizes Theorems 2.1, 2.2, 2.4, 2.6, 3.1, 3.2 and 4.1, Corollaries 2.3 and 4.5,
Lemmas 2.5, 4.3 and 4.4, Example 2.7, the prescribed-vertex parallelogram statement and the
splitting statement for an even number of functions in Section 2, and the remark after
Theorem 3.1. The cited Theorem 4.2 is provided by the shared library, and the open Question 4.6 is
stated as a proposition. The remaining items are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SplittingLoops`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Section 2, prescribed-vertex parallelograms | `parallelogram_prescribed_vertex` | [`Inscribed.lean`](SplittingLoops/Inscribed.lean) |
| Section 2, splitting for even `m` | `alternating_splitting_of_even` | [`Inscribed.lean`](SplittingLoops/Inscribed.lean) |
| Theorem 2.1 (Hobby–Rice, cited) | `theorem_2_1`, `theorem_2_1_nonneg` | [`HobbyRice.lean`](SplittingLoops/HobbyRice.lean) |
| Theorem 2.2 | `theorem_2_2` | [`Necklace.lean`](SplittingLoops/Necklace.lean) |
| Corollary 2.3 | `corollary_2_3` | [`Inscribed.lean`](SplittingLoops/Inscribed.lean) |
| Theorem 2.4 | `theorem_2_4`, `theorem_2_4_mem_Ioo` | [`Inscribed.lean`](SplittingLoops/Inscribed.lean) |
| Lemma 2.5 | `lemma_2_5` | [`Geometry.lean`](SplittingLoops/Geometry.lean) |
| Theorem 2.6 | `theorem_2_6`, `theorem_2_6_mem_Ioo` | [`Inscribed.lean`](SplittingLoops/Inscribed.lean) |
| Example 2.7 | `example_2_7`, `not_inscribes_rectangle_at_acute_corner` | [`Triangle.lean`](SplittingLoops/Triangle.lean) |
| Theorem 3.1 | `theorem_3_1` | [`Rectifiable.lean`](SplittingLoops/Rectifiable.lean) |
| Remark after Theorem 3.1 | `exists_inscribed_parallelogram_equal_opposite_arcs` | [`Rectifiable.lean`](SplittingLoops/Rectifiable.lean) |
| Theorem 3.2 | `theorem_3_2` | [`Rectifiable.lean`](SplittingLoops/Rectifiable.lean) |
| Theorem 4.1 | `theorem_4_1` | [`Colored.lean`](SplittingLoops/Colored.lean) |
| Theorem 4.2 (Blagojević–Matschke–Ziegler, cited) | `TopComb.optimal_colored_tverberg_simplex` | [`Main.lean`](../../lib/TopComb/ColoredTverberg/Main.lean) |
| Lemma 4.3 (Blagojević–Matschke–Ziegler, cited) | `lemma_4_3` | [`ColoredCyclic.lean`](SplittingLoops/ColoredCyclic.lean) |
| Lemma 4.4 | `lemma_4_4` | [`Colored.lean`](SplittingLoops/Colored.lean) |
| Corollary 4.5 | `corollary_4_5` | [`Colored.lean`](SplittingLoops/Colored.lean) |
| Question 4.6 | `Question_4_6`, `coloredSplitting_of_prime` | [`Colored.lean`](SplittingLoops/Colored.lean) |

**Not formalized:** Question 4.6 is open; it is stated as the proposition `Question_4_6`.
The remarks around the even splitting statement in Section 2 (the degenerate solution on the
circle and the count of degrees of freedom for odd `m`) and the remarks after Theorem 4.1 on
non-prime `r` are not precise statements.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Cut sequences | `TopComb.Necklace.IsCutSeq` | [`Splitting.lean`](../../lib/TopComb/Necklace/Splitting.lean) |
| Class increments | `TopComb.Necklace.classIncr` | [`Splitting.lean`](../../lib/TopComb/Necklace/Splitting.lean) |
| Simple loops | `TopComb.Loops.IsSimpleLoop` | [`Basic.lean`](../../lib/TopComb/Loops/Basic.lean) |
| Parallelograms | `TopComb.Loops.IsParallelogram` | [`Basic.lean`](../../lib/TopComb/Loops/Basic.lean) |
| Rectangles | `TopComb.Loops.IsRectangle` | [`Basic.lean`](../../lib/TopComb/Loops/Basic.lean) |
| Inscribed quadrilaterals | `Inscribes` | [`Geometry.lean`](SplittingLoops/Geometry.lean) |
| Arc length | `TopComb.Loops.arcLen`, `TopComb.Loops.cumulativeLength` | [`ArcLength.lean`](../../lib/TopComb/Loops/ArcLength.lean) |
| Curve tracing a triangle | `triangleLoop` | [`Triangle.lean`](SplittingLoops/Triangle.lean) |
| Colored necklace splitting | `TopComb.Necklace.HasColoredSplitting`, `TopComb.Necklace.ColoredSplits` | [`ColoredSplitting.lean`](../../lib/TopComb/Necklace/ColoredSplitting.lean) |
| Special case of Lemma 4.4 | `TopComb.Necklace.StdColoredSplits` | [`ColoredSplitting.lean`](../../lib/TopComb/Necklace/ColoredSplitting.lean) |
| `(Δ_{r,r−1})^{*m} * [r]` | `TopComb.Necklace.rainbowJoin`, `TopComb.bmzCol` | [`Colored.lean`](../../lib/TopComb/Necklace/Colored.lean) |
| Conclusions of Theorem 4.1, Corollary 4.5 | `ColoredNecklaceSplitting`, `ColoredLoopSplitting` | [`Colored.lean`](SplittingLoops/Colored.lean) |

**Cut sequences.** `IsCutSeq t` means that `t : Fin (n+2) → ℝ` is monotone, begins at zero,
and ends at one. Repeated cuts represent empty pieces. A function
`T : Fin (n+1) → Fin r` partitions the interval indices into labeled classes.

**Simple loops.** `IsSimpleLoop γ` requires continuity on `[0,1]`, equal endpoint values, and
injectivity on `[0,1)`. `Inscribes γ P t` requires four ordered parameters in `[0,1]` whose
images satisfy the quadrilateral property `P`.

**Parallelograms and rectangles.** `IsParallelogram A B C D` requires `A+C=B+D` and four
pairwise distinct vertices. Collinear parallelograms are allowed, as in the paper.
`IsRectangle` also requires perpendicular adjacent sides;
`TopComb.Loops.IsRectangle.not_collinear` proves non-collinearity.

**Arc length.** Rectifiability is `BoundedVariationOn γ (Icc 0 1)`. Arc length is
`(eVariationOn γ (Icc a b)).toReal`; its additive identities assume bounded variation.
The continuous cumulative length is `variationOnFromTo γ (Icc 0 1) 0 s`.

**Color classes.** A partition `C_1, …, C_ℓ` of the `n + 1` intervals is a coloring
`C : Fin (n + 1) → Fin ℓ`; empty color classes are allowed. The condition `|C_a ∩ T_i| ≤ 1` is
stated literally in `theorem_4_1` and `corollary_4_5`. `HasColoredSplitting r f C` states it
as injectivity of the class labels on every color class, which is equivalent.
`ColoredSplits r` is the statement of Theorem 4.1 for `r` classes, and `StdColoredSplits r` its
case of `m + 1` color classes, the last a singleton and the others of size `r − 1`.

**Rainbow deleted join.** `rainbowJoin r C` consists of the points `z` of the deleted join
`TopComb.J r n` such that the coloring `C` is injective on the support of every `z i`. For the
coloring `TopComb.bmzCol r d` of `[(r − 1)(d + 1) + 1]` by `d + 1` consecutive blocks of size
`r − 1` and a final singleton, this is the join `(Δ_{r,r−1})^{*m} * [r]` with `m = d + 1`: its
simplices are the `r`-tuples of disjoint sets that meet every block in at most one vertex.
The cyclic action is generated by `tupAct (finRotate r)`. Commuting with this generator is
equivalent to equivariance for the shift subgroup `ℤ/r`, as used in `lemma_4_3`.

**Triangle.** `triangleLoop A B C` runs along the three edges `AB`, `BC`, `CA`, each in a third of
`[0, 1]`.

## Differences from the paper

**Section 2, splitting for even `m`.** The paper states the splitting of `m` functions on the
circle for even `m` informally, with a partition `T_1 ⊔ T_2` of the arcs, and uses its case
`m = 4`, Corollary 2.3. `alternating_splitting_of_even` states it in interval form for every
even `m`: there are `0 ≤ t_1 ≤ ⋯ ≤ t_m ≤ 1` with
`2∑_{i odd} f_k(t_i) + f_k(1) = 2∑_{i even} f_k(t_i) + f_k(0)` for all `k`. These are equal
increments for the alternating partition of the `m + 1` intervals, in which the first and the last
interval form one arc of the circle. Indices start at `0` in Lean, so the paper's odd-numbered
cuts are the even-numbered ones there. This reading is confirmed by the author.

**Section 2, prescribed-vertex parallelograms.** The paper shows that a planar `C¹` loop
inscribes a parallelogram with the prescribed vertex `γ(0)`, obtains non-degeneracy from the
arc-length balance (1), and notes that continuity of `γ` suffices.
`parallelogram_prescribed_vertex` assumes a continuous simple loop (`IsSimpleLoop`), takes the
prescribed vertex to be `γ 0`, and obtains four distinct vertices by balancing the parameter
`t ↦ t` in place of (1). Arc length is defined only for rectifiable loops, and the
non-degeneracy argument uses injectivity. This version is confirmed by the author.

**Theorem 2.4.** The paper counts four pairwise distinct collinear points as a parallelogram if
they are a limit of parallelograms. `IsParallelogram A B C D` requires `A + C = B + D` and four
pairwise distinct vertices, so `theorem_2_4` includes collinear quadruples; by
`TopComb.Loops.IsParallelogram.tendsto_of_nondegenerate`, each of them is a limit of
non-collinear parallelograms in every real normed space of finite dimension at least two. This
convention is confirmed by the author.

**Lemma 2.5.** The paper states the lemma for a parallelogram `ABCD` in `ℝ²`, in
counterclockwise order, and concludes that it is a rectangle. `lemma_2_5` holds in every real
inner product space, assumes only `A + C = B + D`, and concludes that the angle at `A` is right,
`⟪B − A, D − A⟫ = 0`. The identity does not depend on the dimension or the orientation, and a
parallelogram with one right angle is a rectangle.

**Example 2.7.** The paper considers a curve that traces a triangle and a vertex of the
triangle at an acute angle. `example_2_7` takes affinely independent `A, B, C` in `ℝ²` with
`∠ B A C < π / 2`, shows that `triangleLoop A B C` is a simple loop, and that no rectangle
inscribed in it has the vertex `A`. `not_inscribes_rectangle_at_acute_corner` gives the same
conclusion for every curve whose image lies in the triangle, in any real inner product space. This
reading is confirmed by the author.

**Theorem 3.1.** The paper rearranges the pieces of each class by translations to form a loop
and compares the lengths of these loops. `theorem_3_1` states that the displacements
`γ(t[j+1]) − γ(t[j])` of the pieces in each class sum to zero, which is exactly the condition
for translations to concatenate them into a closed curve, and that the sums of the arc lengths
`arcLen` of the pieces agree for all classes. Empty pieces are allowed, and the loop need not be
simple. This convention is confirmed by the author.

**Remark after Theorem 3.1.** The paper states the remark for a simple loop in `ℝ³`.
`exists_inscribed_parallelogram_equal_opposite_arcs` also assumes that the loop is rectifiable
(`BoundedVariationOn γ (Icc 0 1)`), as the paper implicitly does: the lengths of the four arcs
are defined only for a rectifiable loop. This convention is confirmed by the author.

**Theorem 4.1.** The partition `C_1, …, C_ℓ` is a coloring `C : Fin ((r − 1)m + 1) → Fin ℓ`, so
empty color classes are allowed, and `m = 0` is included. The class labels `T` play the role of
the partition `T_1, …, T_r`; repeated cuts represent empty intervals, as in Theorem 2.2. This
convention is confirmed by the author.

**Theorem 4.2.** The paper states the theorem for the `n`-simplex with `n = (r − 1)(d + 1)` and
`d ≥ 1`. `TopComb.optimal_colored_tverberg_simplex` assumes `(r − 1)(d + 1) ≤ N` for the
`N`-simplex and allows `d = 0`; the printed statement is its case `N = (r − 1)(d + 1)`,
`d ≥ 1`.

**Lemma 4.4.** The paper's statement "it is sufficient to prove Theorem 4.1 in the case …" is the
implication `lemma_4_4`: `StdColoredSplits r` implies `ColoredSplits r`. It is stated for every
`r ≥ 2`; the proof does not use that `r` is prime. This reading is confirmed by the author.

**Corollary 4.5.** The pieces of each class are rearranged by translations into a loop exactly
when their displacements sum to zero; `corollary_4_5` states this condition and equal total
arc lengths, with the conventions of Theorem 3.1. The paper's partition `C_1, …, C_m` is a
coloring `C : Fin ((r − 1)(d + 1) + 1) → Fin ℓ`. This convention is confirmed by the author.

**Question 4.6.** `Question_4_6` is the proposition that the conclusions of Theorem 4.1 and
Corollary 4.5 (`ColoredNecklaceSplitting r`, `ColoredLoopSplitting r`) hold for every `r ≥ 2`;
`coloredSplitting_of_prime` proves them for prime `r`. This encoding is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Approximation by non-collinear parallelograms | `TopComb.Loops.IsParallelogram.tendsto_of_nondegenerate` | [`ParallelogramLimit.lean`](../../lib/TopComb/Loops/ParallelogramLimit.lean) |
| Symmetric-group form of Lemma 4.3 | `lemma_4_3_symm` | [`Colored.lean`](SplittingLoops/Colored.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/HobbyRice/` and `TopComb/MotionPlanning/BorsukUlam.lean`: signed sphere cuts and
  `TopComb.MotionPlanning.exists_zero_of_continuous_odd_sphere`;
* `TopComb/Basic/` and `TopComb/Volovikov/Ozaydin.lean`: deleted joins, the representation
  projection and `TopComb.not_exists_srMap_of_isPrimePow`;
* `TopComb/Necklace/`: `exists_alternating_increment_partition`, `Splits.mul`, and `splits`;
* `TopComb/Loops/`: distinctness, the converse British flag identity, cumulative arc length,
  and the displacement and length partition;
* `TopComb/Necklace/ColoredSplitting.lean`, `ColoredReduction.lean`, `Colored.lean`:
  `coloredSplits`, `coloredSplits_of_std` and `exists_zero_of_isSrMap_bmzJoin`;
* `TopComb/Necklace/ColoredCyclic.lean`, `TopComb/Obstruction/Subgroup*.lean` and
  `TopComb/ColoredTverberg/{SubgroupOrbit,Cyclic*}.lean`: the cyclic obstruction
  `not_exists_cyclicMap_bmz` and its form on the rainbow deleted join,
  `exists_zero_of_cyclicMap_bmzJoin`;
* `TopComb/ColoredTverberg/`: `not_exists_srMap_bmz`, the BMZ coloring `bmzCol`, and
  `optimal_colored_tverberg_simplex`, the cited Theorem 4.2;
* Mathlib's signed measures, vector integrals, interval integrals, and bounded-variation theory;
* vendored PaperLib topology through the shared library
  ([`NOTICE`](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the shared
[`CyclicObstruction.lean`](../../lib/Audit/CyclicObstruction.lean) audit and replays the ten
cyclic obstruction library modules. [`verification.log`](verification.log) is the output of a
run. `REPLAY_JOBS` sets the number of parallel kernel processes.
The library has its own check, `../../lib/scripts/verify.sh`.

## Layout

```
SplittingLoops.lean                   root module
SplittingLoops/Geometry.lean          quadrilateral definitions and Lemma 2.5
SplittingLoops/HobbyRice.lean         Theorem 2.1 for nonnegative and signed measures
SplittingLoops/Necklace.lean          Theorem 2.2
SplittingLoops/Inscribed.lean         splitting for even m, Corollary 2.3, Theorems 2.4 and 2.6
SplittingLoops/Triangle.lean          Example 2.7
SplittingLoops/Rectifiable.lean       Theorems 3.1 and 3.2 and the intervening remark
SplittingLoops/Colored.lean           Theorem 4.1, the symmetric-group form of Lemma 4.3, Lemma 4.4,
                                      Corollary 4.5, Question 4.6
SplittingLoops/ColoredCyclic.lean     Lemma 4.3 for the cyclic group
Audit.lean                            statements and axiom checks
scripts/verify.sh                     verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine
(build, axiom audit, kernel replay); the correspondence of the Lean statements with the paper
is described above.

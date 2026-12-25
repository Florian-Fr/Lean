# On inscribed trapezoids and affinely 3-regular maps

> F. Frick, M. Harrison, *On inscribed trapezoids and affinely 3-regular maps*,
> [arXiv:2109.05985](https://arxiv.org/abs/2109.05985).

In the stated dimension ranges, a continuous injective map between Euclidean spaces sends four
points to a noncollinear trapezoid or sends three points to a line. The formalization follows
version 2 of the paper ([arXiv:2109.05985v2](https://arxiv.org/abs/2109.05985v2)) and covers
Theorems 1 and 3, Corollaries 2, 4, 7 and 11, Lemmas 5, 6 and 10, Definition 8, equations (1)
and (2), the elementary examples of Section 3 and the observation of Cohen and Handel quoted
there, Theorem 9, which the paper cites from another work, and the numerical comparison with it.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`Trapezoid`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, trapezoid or collinear triple | `thm1`, `thm1_nondegenerate` | [`Main.lean`](Trapezoid/Main.lean) |
| Corollary 2, source dimensions 2, 4 and 8 | `cor2`, `cor2_two`, `cor2_four`, `cor2_eight` | [`Examples.lean`](Trapezoid/Examples.lean) |
| Theorem 3, refined bound | `thm3`, `thm3_nondegenerate` | [`Main.lean`](Trapezoid/Main.lean) |
| Corollary 4, dimension 16, target dimension 47 | `cor4` | [`Examples.lean`](Trapezoid/Examples.lean) |
| Lemma 5, test-map zeros force collisions | `lemma5` | [`Collision.lean`](Trapezoid/Collision.lean) |
| Equation (1), parallel-chord identity | `parallel_chords_openDiagonals` | [`Diagonals.lean`](Trapezoid/Diagonals.lean) |
| Lemma 6 (Hopf), separately odd maps | `hopf` | [`Hopf.lean`](Trapezoid/Hopf.lean) |
| Proof of Theorem 3, three-factor Hopf lemma | `hopf3` | [`HopfThree.lean`](Trapezoid/HopfThree.lean) |
| Corollary 7, equivariant maps from spheres | `cor7`, `exists_configurationPairSphere` | [`Hopf.lean`](Trapezoid/Hopf.lean), [`TestMap.lean`](Trapezoid/TestMap.lean) |
| Lemma 10, projective-chart equivalence | `lemma10` | [`Regular.lean`](Trapezoid/Regular.lean) |
| Corollary 11, no 4-regular maps below the bound | `cor11`, `cor11_min` | [`RegularCorollary.lean`](Trapezoid/RegularCorollary.lean) |
| Section 3, moment curve and small values | `momentCurve_regular`, `regularDimension_line`, `regularDimension_two`, `regularDimension_three` | [`RegularExamples.lean`](Trapezoid/RegularExamples.lean) |
| Section 3 (Cohen–Handel, cited), configurations to frames | `cohen_handel` | [`CohenHandel.lean`](Trapezoid/CohenHandel.lean) |
| Equation (2), weighted evaluation map | `weightedEvaluation_injOn`, `boltyansky_ryzhkov_shashkin` | [`WeightedEvaluation.lean`](Trapezoid/WeightedEvaluation.lean) |
| Comparison with Theorem 9 | `theorem9Bound_four`, `comparison_two_pow_sub_two`, `unbounded_comparison_equal`, `comparison_large_two_pow` | [`Comparison.lean`](Trapezoid/Comparison.lean) |
| Theorem 9 (Blagojević, Cohen, Crabb, Lück and Ziegler, cited) | `theorem_9` | [`TheoremNine.lean`](Trapezoid/TheoremNine.lean) |
| Theorem 9 for `k ≤ 3`, `d = 1`, and `k = 4` with `2^t − e ≤ ρ̄(d)`, from the results above | `theorem_9_le_three`, `theorem_9_line`, `theorem_9_four` | [`TheoremNine.lean`](Trapezoid/TheoremNine.lean) |

**Theorem 9.** The bound of Blagojević, Cohen, Crabb, Lück and Ziegler, which the paper cites, is
Theorem 6.16 (1) of [arXiv:2004.12350](https://arxiv.org/abs/2004.12350). It is proved in the
library with Stiefel–Whitney classes (`TopComb.RegularMaps.le_finrank_of_isRegular`), and
`theorem_9` is its form for `n(d,k)`, for all `d ≥ 1` and all `k`. `theorem9Bound` is the
right-hand side `(d−e−1)(k−α(k)) + e(α(k)−ε(k)) + k`, and `theorem9Bound_four`,
`comparison_two_pow_sub_two`, `unbounded_comparison_equal` and `comparison_large_two_pow` compare
it, for `k = 4`, with the bound of Corollary 11: the two bounds agree at every `d = 2^ℓ − 2` for
`ℓ ≥ 2`; on powers of two from 32 onward, the bound of Theorem 9 equals `3*d+1` and is stronger.
Three cases of Theorem 9 also follow from the results above without characteristic classes:
`theorem_9_le_three` (`k ≤ 3`, where the bound is `1`, `d + 1`, `d + 2`, the values of `n(d,k)`),
`theorem_9_line` (`d = 1`, the bound `k = n(1,k)`) and `theorem_9_four` (`k = 4` when
`2^t − e ≤ ρ̄(d)`, from Corollary 11).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| inscribed trapezoids, collinear triples | `InscribesTrapezoid`, `InscribesNondegenerateTrapezoid`, `ThreeCollinear` | [`Defs.lean`](Trapezoid/Defs.lean) |
| test map, parallel chords | `testMap`, `weightedChord` | [`Defs.lean`](Trapezoid/Defs.lean) |
| Definition 8, `k`-regular and affinely `j`-regular maps | `IsKRegular`, `IsAffRegular` | [`Regular.lean`](Trapezoid/Regular.lean) |
| configuration space `F_k(ℝ^d)`, Stiefel manifold `V_k(ℝ^n)` | `OrderedConfiguration`, `IndependentFrame` | [`CohenHandel.lean`](Trapezoid/CohenHandel.lean) |
| the map `F_k(ℝ^d) → V_k(ℝ^n)` of a `k`-regular map | `IsKRegular.frameMap` | [`CohenHandel.lean`](Trapezoid/CohenHandel.lean) |
| least target dimension `n(d,k)` | `regularDimension` | [`RegularDimension.lean`](Trapezoid/RegularDimension.lean) |
| Hurwitz–Radon number `ρ(d)` | `TauCeti.radonHurwitz` | [`PaperLib/AlgebraicTopology/Sphere/RadonHurwitz.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/Sphere/RadonHurwitz.lean) |
| least power of two `≥ ρ(d)` | `ceilingRho` | [`HurwitzBinary.lean`](Trapezoid/HurwitzBinary.lean) |
| right-hand side of Theorem 9 | `theorem9Bound` | [`Comparison.lean`](Trapezoid/Comparison.lean) |

**Trapezoids.** `InscribesTrapezoid f` asks for four distinct points `u₁, v₁, u₂, v₂` whose images
satisfy `t₁(f u₁ − f v₁) = t₂(f u₂ − f v₂)` with `t₁, t₂ > 0`. Parallelograms are included, and
the four image points may be collinear. `InscribesNondegenerateTrapezoid` also asks that they not
be collinear.

**Test map.** `testMap` has four input labels and positive parallel chords (`weightedChord`).

**Regularity.** `IsKRegular k f` and `IsAffRegular j g` are the notions of Definition 8;
`regularDimension d k` is the least target dimension `n(d,k)` of a `k`-regular map.

**Configurations and frames.** `OrderedConfiguration k d`, the space `F_k(ℝ^d)`, is the subspace
of injective maps `Fin k → E d`; `IndependentFrame k n`, the space `V_k(ℝ^n)`, is the subspace of
linearly independent families `Fin k → E n`. Both carry the left permutation action
`(σ • x)(i) = x(σ⁻¹(i))`. `IsKRegular.frameMap` is the continuous map that applies the regular map
to each coordinate.

**Hurwitz–Radon numbers.** `ρ(d)` is the Hurwitz–Radon number `radonHurwitz d`, and
`ceilingRho d` is the least power of two greater than or equal to it.

## Differences from the paper

**Theorems 1 and 3.** The paper assumes that `f` is an embedding. `thm1` and `thm3`, and their
nondegenerate forms `thm1_nondegenerate` and `thm3_nondegenerate`, assume only that `f` is
continuous and injective, which is what the proof uses.

**Lemma 6 and Corollary 7.** The paper assumes `m ≥ 1` and `q ≥ 1`; `hopf` and `cor7` also allow
`m = 0` or `q = 0`. Corollary 7 assumes a `ℤ/2`-equivariant embedding `S^m → F₂(X)`; `cor7` needs
only a continuous equivariant map.

**Lemma 10.** The statement assumes `k ≥ 1` and `n ≥ 1`, as the paper implicitly does (`lemma10`).
The lemma relates `k`-regular maps to `ℝ^n` and affinely `(k−1)`-regular maps to `ℝ^(n−1)`, and
in Lean `k − 1` and `n − 1` are truncated subtraction on natural numbers. This convention is
confirmed by the author.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Index/Products/Hopf.lean`: Hopf's theorem for two and three spheres and its
  configuration-space form (`TopComb.hopf`, `TopComb.hopf3`, `TopComb.hopf_conf₂`), corollaries
  of the library's Borsuk–Ulam theorem for products of spheres;
* `TopComb/RegularMaps/LowerBounds.lean`: the lower bound for the dimension of the target of
  `k`-regular maps (`TopComb.RegularMaps.le_finrank_of_isRegular`), for Theorem 9;
* `TopComb/Combinatorics/Binary.lean`: binary digits and Lucas's criterion for odd binomial
  coefficients (`TopComb.DisjointBits`, `TopComb.odd_choose_iff_disjointBits`);
* `TopComb/BorsukUlam.lean`: spheres and the antipodal action;
* TauCeti, `TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`: invariance of domain;
* vendored code: `PaperLib.LinearAlgebra.QuadraticForm.HurwitzRadon` in `lib/Vendor/`, the
  Hurwitz–Radon sum-of-squares theorem ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. `REPLAY_JOBS` sets the number of parallel kernel
processes. The library's own check, [`../../lib/scripts/verify.sh`](../../lib/scripts/verify.sh),
also covers the vendored Hurwitz–Radon modules.

## Layout

```
Trapezoid/Defs.lean                  trapezoids, collinear triples, the test map
Trapezoid/Collision.lean             Lemma 5
Trapezoid/Diagonals.lean             equation (1)
Trapezoid/Hopf.lean                  Lemma 6 and Corollary 7
Trapezoid/HopfThree.lean             the three-factor Hopf lemma
Trapezoid/HurwitzRadon.lean, HurwitzBinary.lean
                                     Hurwitz–Radon bilinear maps and their binary dimensions
Trapezoid/TestMap.lean, ParameterSphere.lean
                                     the configuration tests and their sphere
Trapezoid/Main.lean                  Theorems 1 and 3
Trapezoid/Examples.lean              Corollaries 2 and 4
Trapezoid/Regular.lean, RegularDimension.lean, RegularObstruction.lean
                                     Definition 8, Lemma 10, least target dimensions
Trapezoid/RegularCorollary.lean      Corollary 11
Trapezoid/RegularExamples.lean       the small examples of Section 3
Trapezoid/CohenHandel.lean           the equivariant configuration-to-frame map of Section 3
Trapezoid/WeightedEvaluation.lean    equation (2) and the Boltyansky–Ryzhkov–Shashkin bound
Trapezoid/Comparison.lean            the comparison with Theorem 9
Trapezoid/TheoremNine.lean           Theorem 9
Audit.lean                           statements and axiom checks
scripts/verify.sh                    verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). For the provenance of the vendored
Hurwitz–Radon modules see [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).
The Lean code was written by AI coding agents under the direction of Florian Frick. Its
correctness is checked by machine (build, axiom audit, kernel replay); the correspondence of the
Lean statements with the paper is described above.

# Barycenters of Polytope Skeleta and Counterexamples to the Topological Tverberg Conjecture, via Constraints

> P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Barycenters of Polytope Skeleta and
> Counterexamples to the Topological Tverberg Conjecture, via Constraints*, JEMS 21 (2019),
> [arXiv:1510.07984](https://arxiv.org/abs/1510.07984).

Sections 2–5 of version 2 of the paper ([arXiv:1510.07984v2](https://arxiv.org/abs/1510.07984v2))
are formalized: all numbered results, the colored counterexamples of Remark 4.3, the numerical and
asymptotic upper bounds after Theorem 5.1, and the affine lower bound asserted when `β_r(d)` is
defined. Conjecture 5.5 is recorded as a definition only and is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`TverbergViaConstraints`. [`formalization.yaml`](formalization.yaml) records the same information
in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2.1, barycenters in polytope skeleta | `theorem_2_1` | [`Section2.lean`](TverbergViaConstraints/Section2.lean) |
| Theorem 3.1 (Bárány–Shlosman–Szűcs, Özaydin, cited) | `theorem_3_1` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Theorem 3.2, generalized van Kampen–Flores | `theorem_3_2` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Implication after Theorem 3.2 | `TopComb.topPrescribableAt_skel_of_tverbergAt` | [`Tverberg/VanKampenFlores.lean`](../../lib/TopComb/Tverberg/VanKampenFlores.lean) |
| Theorem 3.3 (Mabillard–Wagner, cited) | `theorem_3_3` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Theorem 3.4 | `theorem_3_4` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Theorem 4.1 | `theorem_4_1` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Theorem 4.2 | `theorem_4_2`, `not_topTverbergConjecture` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Dimension propagation after Theorem 4.2 | `tverbergAt_of_succ`, `counterexamples_in_higher_dimensions` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Smallest example of the construction, `Δ₁₀₀ → ℝ¹⁹` | `counterexample_six_nineteen`, `counterexample_six_nineteen_least` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Remark 4.3, colored counterexamples | `remark_4_3` | [`Results.lean`](TverbergViaConstraints/Results.lean) |
| Theorem 5.1 | `theorem_5_1` | [`Section5.lean`](TverbergViaConstraints/Section5.lean) |
| Bound after Theorem 5.1, `N_r(d) ≤ (2r−6)(d+1)` | `tverbergNumber_le_two_mul_sub_six` | [`PrimeBounds.lean`](TverbergViaConstraints/PrimeBounds.lean) |
| Bound after Theorem 5.1, variant for `r ≥ 2` | `tverbergNumber_le_bertrand` | [`PrimeBounds.lean`](TverbergViaConstraints/PrimeBounds.lean) |
| Asymptotic bound after Theorem 5.1 | `eventually_tverbergNumber_le` | [`PrimeBounds.lean`](TverbergViaConstraints/PrimeBounds.lean) |
| Lemma 5.2 | `lemma_5_2` | [`Section5.lean`](TverbergViaConstraints/Section5.lean) |
| Affine lower bound | `TopComb.tverbergNumber_ge_affine` | [`Tverberg/NumberLower.lean`](../../lib/TopComb/Tverberg/NumberLower.lean) |
| Prime-power equality | `TopComb.tverbergNumber_eq_of_isPrimePow`, `beta_eq_zero_of_isPrimePow` | [`Tverberg/NumberLower.lean`](../../lib/TopComb/Tverberg/NumberLower.lean), [`Section5.lean`](TverbergViaConstraints/Section5.lean) |
| Nonnegativity of `β_r(d)` | `beta_nonneg` | [`Section5.lean`](TverbergViaConstraints/Section5.lean) |
| Corollary 5.3 | `corollary_5_3`, `corollary_5_3_linear` | [`Section5.lean`](TverbergViaConstraints/Section5.lean) |
| Theorem 5.4 | `theorem_5_4`, `linear_lower_bound` | [`Section5.lean`](TverbergViaConstraints/Section5.lean) |
| Conjecture 5.5, as a definition only | `Conjecture_5_5` | [`Section5.lean`](TverbergViaConstraints/Section5.lean) |

**Not formalized:** Conjecture 5.5, which is stated as a proposition and is
neither proved nor used as a hypothesis.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| simplex `Δ_N` | `TopComb.Simplex` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| intersecting face images | `TopComb.ImagesMeet` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| complex of nonempty rainbow faces | `TopComb.rainbowComplex` | [`Tverberg/Constraints/RainbowComplex.lean`](../../lib/TopComb/Tverberg/Constraints/RainbowComplex.lean) |
| `N_r(d)` | `TopComb.tverbergNumber` | [`Tverberg/Number.lean`](../../lib/TopComb/Tverberg/Number.lean) |
| `β_r(d)` | `beta` | [`Section5.lean`](TverbergViaConstraints/Section5.lean) |
| polytope | `Convex.IsPolytope` | [`Zonotope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/Zonotope.lean) |
| face of a polytope | `Convex.IsFace` | [`RegularPolytope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/RegularPolytope.lean) |
| dimension of a polytope | `Convex.affineDim` | [`Polytope.lean`](../../lib/Vendor/PaperLib/Analysis/PolyhedralBanach/Polytope.lean) |
| `k`-skeleton `P^{(k)}` | `TopComb.Polytope.skeleton` | [`Polytope/Skeleton.lean`](../../lib/TopComb/Polytope/Skeleton.lean) |

**Simplices and maps.** `Simplex N` is the geometric `N`-simplex in barycentric coordinates.
Faces are nonempty finite vertex sets. `ImagesMeet f σ` asserts a genuine common image point of
all the faces. Maps are ambient functions continuous on the simplex or complex realization; this
imposes exactly the needed continuity on the domain.

**`N_r(d)`.** `TopComb.tverbergNumber r d` is the actual least simplex dimension, defined for every
natural `r, d`. Its defining set is proved nonempty before its infimum is used, and the minimum
property is proved.

**`β_r(d)`.** `beta r d` has values in `ℤ`, so its subtraction is not truncated.

**Polytopes.** A polytope is the convex hull of a finite set (`Convex.IsPolytope`); Theorem 2.1 is
stated in `ℝ^d = EuclideanSpace ℝ (Fin d)`. The dimension `Convex.affineDim P` is the dimension of
the affine span of `P`, so a `d`-polytope is a polytope `P` with `Convex.affineDim P = d`. Faces
are the exposed subsets (`Convex.IsFace`, which includes `∅` and `P`), and
`TopComb.Polytope.skeleton P k` is the union of the nonempty faces of dimension at most `k`.

## Differences from the paper

**Theorems 3.3, 3.4 and 4.1.** The Lean statements are for subcomplexes of a simplex `Δ_N`
(`Cx N`), so the complexes are finite, as the paper implicitly does. The paper states Theorem 3.3
for a complex of dimension `(r−1)k`; `theorem_3_3` states it for every complex of dimension at most
`(r−1)k`, which includes the printed case. This convention is confirmed by the author.

**Smallest example after Theorem 4.2.** The paper says that the smallest counterexample the
construction yields is a map `Δ₁₀₀ → ℝ¹⁹` for six faces. `counterexample_six_nineteen` gives this
map. "Smallest" is stated as `counterexample_six_nineteen_least`: every `r` and `d` to which the
construction applies (`r ≥ 2` not a prime power, `d ≥ 3r+1`) have `r ≥ 6`, `d ≥ 19` and
`(r−1)(d+1) ≥ 100`. This reading is confirmed by the author.

**Remark 4.3.** The paper considers maps `[2r−1]^{*s} → ℝ^{rk}` with `s = (r−1)k+1`, that is, color
classes of size `2r−1`. `remark_4_3` allows `s` color classes of any sizes: for every coloring of
the vertices of `Δ_N` with `(r−1)k+1` colors it gives a map on the rainbow complex with no `r`-fold
coincidence on pairwise disjoint faces. This includes the printed case.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| `101 ≤ N₆(19) ≤ 119` and `1 ≤ β₆(19) ≤ 19` | `tverbergNumber_six_nineteen_bounds`, `beta_six_nineteen_bounds` | [`Examples.lean`](TverbergViaConstraints/Examples.lean) |
| `β₆(20k−1) ≥ k` for `k ≥ 1` | `linear_failure_six` | [`Examples.lean`](TverbergViaConstraints/Examples.lean) |
| Theorem 2.1 for every polytope with `dim P ≤ k r` | `TopComb.Polytope.exists_barycenter_mem_skeleton` | [`Barycenter/Dobbins.lean`](../../lib/TopComb/Barycenter/Dobbins.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md), [`papers/2612.02152`](../2612.02152/README.md)
and [`papers/1502.00947`](../1502.00947/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from 1502.00947: the counterexample construction, the Mabillard–Wagner criterion and the
  Avvakumov–Karasev–Skopenkov route (`TverbergCounterexamples.theorem_1`, `theorem_4`,
  `remark_1`, `remark_2`, `remark_3`, `not_topTverbergConjecture`);
* from the library, `Tverberg/NumberBasic.lean`: the Tverberg property, equivalence with the
  absence of an almost embedding, monotonicity in the simplex dimension, and the prime-power
  theorem;
* from the library, `Tverberg/Number.lean`: deletion of vertices, the least Tverberg dimension and
  its upper bound, and the join-power implication and growth inequality;
* from the library, `Tverberg/NumberLower.lean`: the affine lower bound and exact prime-power
  values;
* from the library, `Tverberg/VanKampenFlores.lean`: the constraint implication and generalized
  van Kampen–Flores in all target dimensions;
* from the library, `Tverberg/Constraints/RainbowComplex.lean`: the complex of nonempty rainbow
  faces and its dimension bound;
* from the library, `NumberTheory/BertrandSharp.lean`: for `n ≥ 5`, a prime in `(n, 2n−3]`;
* from the library, `Barycenter/Dobbins.lean`, with `Polytope/Skeleton.lean`, `Polytope/Cells.lean`,
  `Polytope/Connectivity.lean`, `Barycenter/Constraint.lean` and `Barycenter/Config.lean`: Dobbins'
  theorem (`TopComb.Polytope.exists_barycenter_mem_skeleton`), from the connectivity of polytope
  skeleta and the constraint lemma.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
`../../lib/Audit/TverbergNumbers.lean`, the audit of the six Tverberg-number modules listed under
"Dependencies", and replays the twelve library modules listed there together with the five modules
of this package. The replay uses [`KernelReplay.lean`](KernelReplay.lean), which calls the
`replayFromImports` routine of the installed `leanchecker` directly, one module per process, avoiding the command line tool's
recursive module-discovery scan; the kernel check is the same. This driver is not imported by any
mathematical module. [`VERIFICATION.md`](VERIFICATION.md) and
[`verification.json`](verification.json) record a run. All packages share `../../.lake/packages`;
do not run `lake update`.

## Layout

```
TverbergViaConstraints/Section2.lean     Theorem 2.1
TverbergViaConstraints/Results.lean      Sections 3 and 4
TverbergViaConstraints/Section5.lean     Theorem 5.1, Lemma 5.2, β_r(d), Corollary 5.3,
                                         Theorem 5.4, Conjecture 5.5
TverbergViaConstraints/PrimeBounds.lean  the bounds after Theorem 5.1
TverbergViaConstraints/Examples.lean     N₆(19), β₆(19), β₆(20k−1)
Audit.lean                               statements and axiom checks
KernelReplay.lean                        kernel replay driver used by scripts/verify.sh
scripts/verify.sh                        verification of this package
VERIFICATION.md, verification.json       record of a run
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). `BertrandSharp.lean` retains the
attribution for the Mathlib proof it adapts. The Lean code was written by AI coding agents under
the direction of Florian Frick. Its correctness is checked by machine (build, axiom audit, kernel
replay); the correspondence of the Lean statements with the paper is described above.

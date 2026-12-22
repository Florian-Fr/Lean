# Tverberg plus constraints

> P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Tverberg plus constraints*,
> Bull. London Math. Soc. 46 (2014), [arXiv:1401.0690](https://arxiv.org/abs/1401.0690).

All numbered theorems, lemmas and corollaries of Sections 3–9 are formalized, together with
Remark 1, Examples 1 and 2, and the necessity of the vertex bound discussed before Theorem 6.3
(Sarkaria's configuration). This includes the sharp dimension bounds, the odd-dimensional
sharpened van Kampen–Flores theorem, the affine results for arbitrary multiplicities, equal
barycentric coordinates, and the cited optimal colored Tverberg theorem of
Blagojević–Matschke–Ziegler (Theorem 9.1), which is proved in the shared library. Question 1 is
stated as a definition, with its known cases; Question 2 and Conjecture 1 are listed under "Not
formalized". Result numbers are those of the printed paper; the arXiv HTML version numbers some
later theorems differently.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`TverbergConstraints`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 3.1, prime-power topological Tverberg | `theorem_3_1` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Lemma 3.2, simultaneous continuous constraints | `lemma_3_2` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Remark 1, simultaneous affine constraints | `remark_1` | [`JWise.lean`](TverbergConstraints/JWise.lean) |
| Lemma 4.1, marked-vertex bound and examples (i)–(iv) | `lemma_4_1`, `lemma_4_1_i`, `lemma_4_1_ii`, `lemma_4_1_iii`, `lemma_4_1_iv` | [`Unavoidable.lean`](TverbergConstraints/Unavoidable.lean) |
| Lemma 4.2, one unavoidable complex | `lemma_4_2` | [`Unavoidable.lean`](TverbergConstraints/Unavoidable.lean) |
| Remark after Lemma 4.2, dimension reduction | `tverberg_of_tverberg_succ` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Theorem 4.3, several unavoidable complexes | `theorem_4_3` | [`Unavoidable.lean`](TverbergConstraints/Unavoidable.lean) |
| Question 1, the known cases | `question_1_of_isPrimePow`, `question_1_of_c_zero` | [`Sharpness.lean`](TverbergConstraints/Sharpness.lean) |
| Lemma 5.1, one color class | `lemma_5_1` | [`Colored.lean`](TverbergConstraints/Colored.lean) |
| Corollary 5.2, colored Radon | `corollary_5_2` | [`Colored.lean`](TverbergConstraints/Colored.lean) |
| Theorems 5.3 and 5.4, weak colored Tverberg | `theorem_5_3`, `theorem_5_4` | [`Colored.lean`](TverbergConstraints/Colored.lean) |
| Theorem 6.1, van Kampen–Flores | `theorem_6_1` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Theorem 6.2, Sarkaria–Volovikov | `theorem_6_2` | [`JWise.lean`](TverbergConstraints/JWise.lean) |
| Discussion before Theorem 6.3, Sarkaria's configuration | `TopComb.exists_sarkaria_config`, `TopComb.exists_sarkaria_config_two` | [`Tverberg/Constraints/Sarkaria.lean`](../../lib/TopComb/Tverberg/Constraints/Sarkaria.lean) |
| Discussion before Theorem 6.3, optimality for `j = 2` | `optimal_j_two`, `optimal_j_two_affine`, `not_affPrescribableAt_of_le` | [`Sharpness.lean`](TverbergConstraints/Sharpness.lean) |
| Theorem 6.3, sharp uniform dimension bound | `theorem_6_3` | [`Dimensions.lean`](TverbergConstraints/Dimensions.lean) |
| Theorem 6.4, sharp j-wise dimension bound | `theorem_6_4` | [`JWise.lean`](TverbergConstraints/JWise.lean) |
| Theorem 6.5, nonuniform dimensions | `theorem_6_5` | [`Dimensions.lean`](TverbergConstraints/Dimensions.lean) |
| Theorem 6.6, exact dimensions `ceil(d/2)` and `floor(d/2)` | `theorem_6_6` | [`Dimensions.lean`](TverbergConstraints/Dimensions.lean) |
| Example 1, positive assertion | `example_1` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Example 1, ten points do not suffice | `example_1_not_ten`, `example_1_not_ten_injective` | [`Sharpness.lean`](TverbergConstraints/Sharpness.lean) |
| Example 2, strict improvement over the older theorem | `example_2`, `example_2_no_auxiliary_integer` | [`JWise.lean`](TverbergConstraints/JWise.lean) |
| Theorem 7.1, j-wise topological Tverberg | `theorem_7_1` | [`JWise.lean`](TverbergConstraints/JWise.lean) |
| Theorem 7.2, j-wise affine Tverberg | `theorem_7_2` | [`JWise.lean`](TverbergConstraints/JWise.lean) |
| Theorem 8.1, topological equal barycentric coordinates | `theorem_8_1` | [`Barycentric.lean`](TverbergConstraints/Barycentric.lean) |
| Corollary 8.2, crosspolytope Borsuk–Ulam | `corollary_8_2` | [`Barycentric.lean`](TverbergConstraints/Barycentric.lean) |
| Theorem 8.3, affine equal barycentric coordinates | `theorem_8_3` | [`Barycentric.lean`](TverbergConstraints/Barycentric.lean) |
| Theorem 9.1, optimal colored Tverberg (Blagojević–Matschke–Ziegler, cited) | `theorem_9_1`, `TopComb.optimal_colored_tverberg`, `TopComb.optimal_colored_tverberg_simplex`, `TopComb.exists_colored_tverberg_partition` | [`Section9.lean`](TverbergConstraints/Section9.lean), [`ColoredTverberg/Main.lean`](../../lib/TopComb/ColoredTverberg/Main.lean) |
| Theorem 9.2, mixed small and large classes | `theorem_9_2` | [`Section9Mixed.lean`](TverbergConstraints/Section9Mixed.lean) |
| Theorem 9.3, colored dimension bound | `theorem_9_3` | [`Section9.lean`](TverbergConstraints/Section9.lean) |

**Not formalized:** Question 1 is open; it is stated as a definition (`Question_1`), with its
prime-power case and its case `c = 0`. The background on Tverberg-type results in Sections 1–2
is cited and not restated. Conjecture 1 is proved in arXiv:2612.02152 (Theorem 8.1, the
balanced case: `AdmissiblePrescribable.Final.theorem_8_1` in
[`papers/2612.02152`](../2612.02152/README.md)) and Question 2 is answered negatively there
(`AdmissiblePrescribable.Final.not_topAPConjecture_3_8`); neither is restated here.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1, unavoidable subcomplex | `TopComb.TvUnavoidable` | [`Tverberg/Constraints/Unavoidable.lean`](../../lib/TopComb/Tverberg/Constraints/Unavoidable.lean) |
| Definition 2, admissibility | `TopComb.Admissible` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| Definition 2, exact prescribability | `TopComb.TopPrescribableEq` | [`Prescribable/Exact.lean`](../../lib/TopComb/Prescribable/Exact.lean) |
| simplex `Δ_N` | `TopComb.Simplex` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| intersecting face images | `TopComb.ImagesMeet` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| sum of barycentric coordinates in a color class | `TopComb.colorMass` | [`Tverberg/Constraints/ColorMass.lean`](../../lib/TopComb/Tverberg/Constraints/ColorMass.lean) |
| boundary of the crosspolytope | `TopComb.CrosspolytopeBoundary` | [`Tverberg/Constraints/Crosspolytope.lean`](../../lib/TopComb/Tverberg/Constraints/Crosspolytope.lean) |
| conclusion of Theorem 9.1 | `TopComb.BMZStatement` | [`Tverberg/Constraints/BMZ.lean`](../../lib/TopComb/Tverberg/Constraints/BMZ.lean) |
| Question 1 | `Question_1`, `Question1At` | [`Sharpness.lean`](TverbergConstraints/Sharpness.lean) |
| Sarkaria's locations, barycentric coordinates | `TopComb.Sarkaria.loc`, `TopComb.Sarkaria.bary` | [`Tverberg/Constraints/Sarkaria.lean`](../../lib/TopComb/Tverberg/Constraints/Sarkaria.lean) |

**Unavoidable subcomplexes.** `TopComb.TvUnavoidable` quantifies over actual Tverberg partitions.
It does not assume separately that such a partition exists; that existence is established when
the constraint method is applied.

**Faces.** `Simplex N` is the barycentric simplex in `Fin (N+1) -> R`; a face is a finite vertex
set. Nonemptiness is explicit, and `dim sigma <= k` is `sigma.card <= k+1`. `ImagesMeet` supplies
one common point in all face images.

**Optimal colored Tverberg.** `TopComb.BMZStatement` is Theorem 9.1 in this paper's form (`Fin c`
colors, continuity on the whole simplex). The library's other forms and the reduction to them are
described in [`lib/TopComb/ColoredTverberg/README.md`](../../lib/TopComb/ColoredTverberg/README.md).

**Rainbow faces.** A rainbow face means the coloring is injective on its vertex set. Equal
barycentric coordinates are equal sums of vertex weights in every color class.
`colorMass_eq_coordinate` proves that on a rainbow support this sum is the actual coefficient of
its unique vertex of that color.

**Question 1.** `Question1At r d c N` is the conclusion of Theorem 4.3 for every affine map
`Δ_N → ℝ^d` (given by the images of the vertices) and every `c` subcomplexes that are Tverberg
unavoidable for it. `Question_1` asks for it whenever `r ≥ 1`, `d ≥ 1`, `c ≥ 1` and
`N ≥ (r−1)(d+1+c)`, the hypotheses of Theorem 4.3 with "prime power" replaced by "positive
integer". It is a definition only; it is neither proved nor used as a hypothesis.

**Sarkaria's configuration.** With `m = ⌊(r−1)/(j−1)⌋`, the configuration of
`TopComb.exists_sarkaria_config` sends the vertices `sm, …, sm + m − 1` of `Δ_N` to the location
`TopComb.Sarkaria.loc s`: the vertices `0, e₁, …, e_d` of a `d`-simplex for `s ≤ d`, and its
barycenter for `s = d + 1`.

**Crosspolytope.** The crosspolytope boundary is exactly `{x | sum_i |x_i| = 1}`.

**Theorem 9.1.** `BMZStatement r D` says that for every `N >= (r-1)(D+1)`, every finite coloring of
`Fin (N+1)` with each color class of size at most `r-1`, and every continuous map of the simplex
to `R^D`, there are `r` nonempty, pairwise disjoint rainbow faces with intersecting images. This
is precisely the conclusion of the cited Theorem 9.1 at fixed `r,D`. The library theorem
`TopComb.exists_colored_tverberg_partition hr D` proves it when `hr : r.Prime`. The generic
deduction lemmas keep this named interface; the numbered paper statements supply its proof.

## Differences from the paper

**Definition 2.** The paper calls an `r`-tuple `(d₁, …, d_r)` admissible for `d` if
`⌊d/2⌋ ≤ dᵢ ≤ d` and `∑ (d − dᵢ) ≤ d`, in any order. `TopComb.Admissible` also requires the tuple
to be nondecreasing, and writes the sum condition as `(r−1)d ≤ ∑ dᵢ`. Nothing is lost, because
prescribability does not depend on the order of the tuple (`TopComb.TopPrescribableAt.of_perm`).
This convention is confirmed by the author.

**Theorems 4.3, 6.4, 7.1 and 7.2.** The printed statements assume `d ≥ 1`; Theorem 4.3 also
assumes `c ≥ 1`, Theorems 6.4, 7.1 and 7.2 assume `2 ≤ j ≤ r`, Theorem 6.4 assumes `k ≤ N`, and
Theorem 7.2 (affine maps) assumes `r ≥ 2`. The Lean statements drop the hypotheses that the proofs
do not use, so each includes the printed statement: none assumes `d ≥ 1`; `theorem_4_3` allows
`c = 0` (no constraining subcomplexes); `theorem_6_4`, `theorem_7_1` and `theorem_7_2` assume
only `2 ≤ j`; `theorem_6_4` does not assume `k ≤ N`; and `theorem_7_2` assumes only `r ≥ 1`.

**Discussion before Theorem 6.3.** The paper notes that for `j = 2` the bound `N + 1 > (r−1)(d+2)`
is optimal. `optimal_j_two` reads this as an equivalence under the hypotheses of Theorem 6.3
together with `k < d`, the range of the necessity argument: for a prime power `r` and
`(r−1)d ≤ rk`, `k < d`, every continuous map `Δ_N → ℝ^d` has `r` pairwise disjoint faces of
dimension at most `k` with intersecting images if and only if `N ≥ (r−1)(d+2)`;
`optimal_j_two_affine` is the same for affine maps. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 6.2 for `d = kr`, `N = (kr+2)(r−1)` | `theorem_6_2_of_two` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Theorem 6.3 for `(r−1)d ≤ rk` | `theorem_6_3_of_le` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Theorem 6.3 for `r ∣ d` | `theorem_6_3_of_dvd` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Theorem 6.6 for even `d` | `theorem_6_6_of_even` | [`Results.lean`](TverbergConstraints/Results.lean) |
| Vrećica–Živaljević (arXiv:0911.3512), mixed affine partitions for prime r | `mixed_rainbow_hulls`, `mixed_rainbow_subsets`, `one_large_color`, `colored_radon` | [`MixedRainbow.lean`](TverbergConstraints/MixedRainbow.lean) |
| Type B rainbow partitions and completion to one vertex of every color | `typeB_parameter_rat`, `typeB_rainbow`, `typeB_complete` | [`TypeBRainbow.lean`](TverbergConstraints/TypeBRainbow.lean) |
| Mixed and type B coincidences for maps defined on the rainbow complex | `mixed_rainbow_subcomplex`, `typeB_rainbow_subcomplex`, `typeB_subcomplex_transversals` | [`TypeBSubcomplex.lean`](TverbergConstraints/TypeBSubcomplex.lean) |
| Matoušek–Tancer–Wagner ([Theorem 2](https://arxiv.org/abs/1008.5275)). For prime `r`, the `d + 1` classes of size `r − 1` and the singleton admit a rainbow partition into `r` parts with intersecting convex hulls. The labeled version allows coincident points. | `labeled_bmz`, `bmz_point_sets`, `rainbow_partition_extension` | [`LabeledBMZ.lean`](TverbergConstraints/LabeledBMZ.lean) |
| Bárány–Larman (1992), in part: the line for all `r` and all dimensions for `r = 2`. The general construction uses `r + 1` prime and gives complete transversals in that range; their planar theorem for arbitrary `r` is not formalized. | `barany_larman_line`, `barany_larman_two`, `complete_transversals_of_succ_prime` | [`CompleteTransversals.lean`](TverbergConstraints/CompleteTransversals.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* the prime-power topological Tverberg theorem and the affine Tverberg theorem of the library,
  exact prescribability and face inclusions;
* the constraint method in `lib/TopComb/Tverberg/Constraints`, which holds the substantive proofs as
  reusable modules (the shared library never imports a paper module): `Partition`, `Basic` for
  Tverberg partitions, support reduction, threshold extension and simultaneous constraints;
  `Unavoidable`, `Distance`, `Method` for the counting examples and the distance-to-complex
  argument; `Colored` for one-color and general rainbow conclusions; `Dimensions` for the sharp
  uniform and nonuniform bounds and the exact odd/even Radon dimensions; `Affine` for affine
  Tverberg and affine constraints for every positive multiplicity; `Projection`, `JWise` for the
  barycentric pushforward, finite-fiber counting and all j-wise results; `ColorMass`,
  `AffineBarycentric`, `Barycentric`, `Crosspolytope` for equal barycentric coordinates and the
  L1-sphere corollary; `FaceInclusion`, `BMZ`, `BMZMixed`, `BMZDimensions` for colored restrictions
  and the Section 9 deductions;
* Sarkaria's configuration in `lib/TopComb/Tverberg/Constraints/Sarkaria.lean`
  (`TopComb.exists_sarkaria_config`, `TopComb.exists_sarkaria_config_two`), and the closedness of
  intersecting convex hulls in
  `lib/TopComb/Por/Occurs.lean` (`TopComb.isClosed_occursAt`) for Example 1 with distinct points;
* the proof of the optimal colored Tverberg theorem in
  [`lib/TopComb/ColoredTverberg`](../../lib/TopComb/ColoredTverberg/README.md), used only in
  Section 9: Sections 3–8 are independent of it.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
`../../lib/Audit/TverbergConstraints.lean` (the shared constraint-method results). It replays one
module per process, and also the 21 modules of `lib/TopComb/Tverberg/Constraints`, 30 proof
modules in all; the import-only root is checked by the build. The modules of
`TopComb.ColoredTverberg` have their own guarded audit and kernel-replay script,
[`lib/scripts/verify-colored-tverberg.sh`](../../lib/scripts/verify-colored-tverberg.sh).
[`verification.log`](verification.log) is the output of a run.

## Layout

```
TverbergConstraints/Results.lean       Theorems 3.1, 6.1, Lemma 3.2, Example 1, special cases
TverbergConstraints/Unavoidable.lean   Lemmas 4.1, 4.2, Theorem 4.3
TverbergConstraints/Colored.lean       Lemma 5.1, Corollary 5.2, Theorems 5.3, 5.4
TverbergConstraints/Dimensions.lean    Theorems 6.3, 6.5, 6.6
TverbergConstraints/JWise.lean         Remark 1, Theorems 6.2, 6.4, 7.1, 7.2, Example 2
TverbergConstraints/Barycentric.lean   Theorem 8.1, Corollary 8.2, Theorem 8.3
TverbergConstraints/Section9.lean      Theorems 9.1, 9.3
TverbergConstraints/Section9Mixed.lean Theorem 9.2
TverbergConstraints/Sharpness.lean     optimality for j = 2, Example 1 (ten points), Question 1
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
verification.log                       output of a run of scripts/verify.sh
TverbergConstraints/MixedRainbow.lean           Mixed rainbow partitions and colored Radon
TverbergConstraints/TypeBRainbow.lean           Type B partitions for prime powers
TverbergConstraints/TypeBSubcomplex.lean        Maps defined on the rainbow complex
TverbergConstraints/LabeledBMZ.lean             Labeled BMZ partitions
TverbergConstraints/CompleteTransversals.lean   Complete transversals
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

# Dimensional colorful Helly theorems and topological variants

> W. Rao, *Dimensional colorful Helly theorems and topological variants*,
> [arXiv:2609.36242](https://arxiv.org/abs/2609.36242).

The formalization covers all numbered results of the paper. For `d + 1` finite families of convex
sets in `ℝ^d` that satisfy the hypothesis of the colorful Helly theorem, the sum of the dimensions
of the intersections of the families is not negative, where the empty set has dimension `−1`
(Theorem 1.5). Theorem 1.7 is the corresponding strengthening of a theorem of M. Kim and A. Lew, and
Theorem 2.4 and Corollary 2.5 are versions for matroids and `d`-Leray complexes. Conjecture 2.6 is
stated as a definition; it holds for `m = 1` and for `k ≥ m + d − 1` (Theorem 2.7), and it does not
hold for `(d, r, m, k) = (d, d + 1, 2, 2)` with `d ≥ 2` (Theorem 2.8).

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`DimensionalHelly`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 (Lovász, cited) | `theorem_1_1` | [`Colorful.lean`](DimensionalHelly/Colorful.lean) |
| Theorem 1.2 (Arocha et al., cited) | `theorem_1_2` | [`GeometricMain.lean`](DimensionalHelly/GeometricMain.lean) |
| Theorem 1.3 (Montejano, Karasev, cited) | `theorem_1_3` | [`GeometricMain.lean`](DimensionalHelly/GeometricMain.lean) |
| Theorem 1.4 (Kim, Lew, cited) | `theorem_1_4` | [`GeometricMain.lean`](DimensionalHelly/GeometricMain.lean) |
| Theorem 1.5 | `theorem_1_5` | [`Colorful.lean`](DimensionalHelly/Colorful.lean) |
| Theorem 1.7 | `theorem_1_7` | [`GeometricMain.lean`](DimensionalHelly/GeometricMain.lean) |
| Theorem 2.2 (Kalai, Meshulam, cited) | `theorem_2_2` | [`TopDimensional.lean`](DimensionalHelly/TopDimensional.lean) |
| Theorem 2.3 (Kim, Lew, cited) | `theorem_2_3` | [`KimLew.lean`](DimensionalHelly/KimLew.lean) |
| Theorem 2.4 | `theorem_2_4` | [`TopDimensional.lean`](DimensionalHelly/TopDimensional.lean) |
| Corollary 2.5 | `corollary_2_5` | [`TopDimensional.lean`](DimensionalHelly/TopDimensional.lean) |
| Theorem 2.7 | `theorem_2_7`, `conjecture_2_6_for_of_le` | [`PositiveCases.lean`](DimensionalHelly/PositiveCases.lean) |
| Theorem 2.8 (i) | `theorem_2_8_i`, `not_conjecture_2_6_for`, `not_conjecture_2_6` | [`Sharpness.lean`](DimensionalHelly/Sharpness.lean) |
| Theorem 2.8 (ii) | `theorem_2_8_ii` | [`Sharpness.lean`](DimensionalHelly/Sharpness.lean) |
| Equation (1) (Kalai, Meshulam, cited) | `TopComb.Leray.isGreatest_homologyBound` | [`Leray/LinkLerayDimension.lean`](../../lib/TopComb/Leray/LinkLerayDimension.lean) |
| Lemmas 3.1, 3.2, 3.3, 3.4, 3.8 | `lemma_3_1`, `lemma_3_2`, `lemma_3_3`, `lemma_3_4`, `lemma_3_8` | [`Preliminaries.lean`](DimensionalHelly/Preliminaries.lean) |
| Observation 3.5, Proposition 3.7 | `observation_3_5`, `proposition_3_7` | [`Preliminaries.lean`](DimensionalHelly/Preliminaries.lean) |
| Lemmas 4.1, 4.3 | `lemma_4_1`, `lemma_4_3` | [`GoodColors.lean`](DimensionalHelly/GoodColors.lean) |
| Lemma 4.2 | `lemma_4_2`, `lemma_4_2_exists`, `lemma_4_2_vertex` | [`Retaining.lean`](DimensionalHelly/Retaining.lean) |
| Theorem 4.4 | `theorem_4_4` | [`GeometricMain.lean`](DimensionalHelly/GeometricMain.lean) |
| Lemma 4.5 | `lemma_4_5_admissible`, `lemma_4_5` | [`GoodColors.lean`](DimensionalHelly/GoodColors.lean) |
| Lemmas 6.1, 6.2 | `lemma_6_1`, `lemma_6_2` | [`Certificates.lean`](DimensionalHelly/Certificates.lean) |
| Propositions 6.3, 6.4, 6.6, Lemma 6.5 | `proposition_6_3`, `proposition_6_4`, `proposition_6_6`, `lemma_6_5` | [`PositiveCases.lean`](DimensionalHelly/PositiveCases.lean) |
| Observation 7.1 | `observation_7_1_i`, `observation_7_1_i_skeleton`, `observation_7_1_ii_isBase`, `observation_7_1_ii_outside`, `observation_7_1_iii` | [`SkeletonJoin.lean`](DimensionalHelly/SkeletonJoin.lean) |

**Counterexample to Conjecture 2.6.** The instance for `d ≥ 2` has `r = d + 1` and `m = k = 2`. The
vertex set `V` has `d + 2` elements and is the union of a set `E` with `d + 1` elements and one
further vertex `q`. The faces of `X` are the sets that do not contain `E`, and the independent sets
of the matroid `M = U_{d,E} ⊕ U_{1,{q}}` are the same sets. A basis is `B = V ∖ {x}` with `x ∈ E`.
The `d`-subset `I = B ∩ E` has `V ∖ Span_M(B ∖ I) = E`, which is not a face and contributes `−1`.
The other `d` subsets `I = B ∖ {y}` with `y ∈ B ∩ E` have `V ∖ Span_M(B ∖ I) = V ∖ {y}`, a maximal
face, and contribute `0`. So the sum over all `d + 1` subsets is `−1`. In the smallest instance
`d = 2`, the complex on `{1, 2, 3, q}` has the facets `{1, 2, q}`, `{1, 3, q}` and `{2, 3, q}`, and
`B = {1, 2, q}` has the 2-subsets `{1, 2}`, `{1, q}`, `{2, q}` with the values `−1`, `0`, `0`.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| dimension, with `dim ∅ = −1` | `TopComb.setDim` | [`ColorfulHelly/SetDimension.lean`](../../lib/TopComb/ColorfulHelly/SetDimension.lean) |
| nerve | `TopComb.Leray.nerveFaces` | [`Leray/Wegner.lean`](../../lib/TopComb/Leray/Wegner.lean) |
| link, `d`-Leray complex, Leray number | `TopComb.Leray.link`, `TopComb.Leray.IsLeray`, `TopComb.Leray.lerayNumber` | [`Leray/Basic.lean`](../../lib/TopComb/Leray/Basic.lean) |
| link-Leray dimension `δ_X` (Definition 2.1) | `TopComb.Leray.linkLerayDim` | [`Leray/LinkLerayDimension.lean`](../../lib/TopComb/Leray/LinkLerayDimension.lean) |
| `ℓ_X(σ)` | `TopComb.Leray.homologyBound` | [`Leray/LinkLerayDimension.lean`](../../lib/TopComb/Leray/LinkLerayDimension.lean) |
| tolerance matroid (Definition 3.6) | `TopComb.Leray.toleranceMatroid` | [`Leray/ToleranceMatroid.lean`](../../lib/TopComb/Leray/ToleranceMatroid.lean) |
| `d`-semi-intersecting (Definition 1.6) | `IsSemiIntersecting` | [`Retaining.lean`](DimensionalHelly/Retaining.lean) |
| `K_I(𝒞)` | `commonInter` | [`Retaining.lean`](DimensionalHelly/Retaining.lean) |
| required pairs, retaining sets | `IsRequired`, `Retains`, `IsMinimalRetaining` | [`Retaining.lean`](DimensionalHelly/Retaining.lean) |
| `V ∖ Span_M(A)` | `outside` | [`Defs.lean`](DimensionalHelly/Defs.lean) |
| Kim–Lew condition | `KimLewCondition` | [`KimLew.lean`](DimensionalHelly/KimLew.lean) |
| Conjecture 2.6 | `KimLewConclusion`, `Conjecture_2_6_for`, `Conjecture_2_6` | [`PositiveCases.lean`](DimensionalHelly/PositiveCases.lean) |
| strengthened Kim–Lew condition | `StrengthenedKimLewCondition` | [`Sharpness.lean`](DimensionalHelly/Sharpness.lean) |
| `X_d(E, Q)`, `K_d(E)`, `U_{a,E}`, `U_{a,E} ⊕ U_{b,Q}` | `skeletonJoin`, `skeleton`, `uniformMatroid`, `sumMatroid` | [`SkeletonJoin.lean`](DimensionalHelly/SkeletonJoin.lean) |

**Families of sets.** A family is indexed by a finite type, so equal sets may occur more than once.
In Theorem 1.7 a coloring is a surjective map from the index set to the set of colors. In Theorem
1.5 there is one index set for each color. In the theorems the space `ℝ^d` is any real
vector space of dimension `d`, and in Section 4 a normed space. In Theorems 1.1 and 1.5 a family may
be empty, and its intersection is the whole space; in Corollary 2.5 a class may be empty.

**Few sets.** As in the paper, Theorem 1.7 includes families with fewer than `d + m` sets. In this
case the hypothesis is that the whole family is `d`-semi-intersecting. The two cases are the two
hypotheses `h` and `h'` of `theorem_1_7`.

**Complexes and matroids.** A complex on a finite vertex set `V` is a set of finite sets that is
closed under taking subsets, and a matroid is Mathlib's `Matroid` with the ground set `V`. The paper
assumes that every vertex is a face and is independent in the matroid. The formal theorems do not
need this. `Conjecture_2_6_for` contains both assumptions, and the examples of Theorem 2.8 satisfy
them.

**Kim–Lew condition.** The `d + m` vertices `u_i` and `v_j` are pairwise different, as in the
strengthened condition, where `|U| = d + m`.

**Coefficients.** The paper uses homology with integer coefficients. The formal statements are for
coefficients in a commutative domain `R`, for example `ℤ` or a field. The theorem of Kalai and
Meshulam is applied over the field of fractions of `R`. A complex that is `d`-Leray over `R` is
`d`-Leray over this field, and the link-Leray dimension over `R` is at least the one over the field
(`TopComb.Leray.linkLerayDim_le_of_isFractionRing`).

## Differences from the paper

**Hypotheses.** Some inequalities of the printed statements follow from the others or are not needed
in the proofs, and the formal statements omit them: `m ≤ r` in Theorems 1.4, 1.7, 2.3, 2.7 and 4.4,
`|𝒞| ≥ r` in Theorem 1.4, `|V| ≥ r` in Theorems 2.3 and 2.7, `d ≥ 1` in Theorems 1.2, 1.3, 1.4 and
2.3 and in Lemmas 6.1 and 6.2, and `r ≥ d + 1` in Theorems 2.3 and 2.8 (ii). The definition
`Conjecture_2_6` has the printed range of parameters.

**Theorem 2.8 (ii).** The pair in `theorem_2_8_ii` satisfies the Kim–Lew condition for the given `k`
and for every `m`, and `V` has `d + r` elements, which is at least `max {m + d, r}` for `m ≤ r`. This
contains the printed parts (a) and (b).

The lemmas and propositions of Sections 3, 4, 6 and 7 omit further inequalities of this kind.

**Section 4.** Retaining sets are compact convex sets, and the minimal ones are shown to be
polytopes. A polytope is minimal among the retaining polytopes if and only if it is minimal among the
retaining compact convex sets, since the convex hull of suitably chosen points of a retaining set is a
retaining polytope. `lemma_4_2` gives a minimal set inside a given retaining set, and
`lemma_4_2_exists` is the printed statement. In Lemma 4.1 the set `Q` is any convex set of dimension
at most `d`. Lemma 4.5 holds for all `d' < d`; the paper states it for the dimension `d'` of `Q`.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Leray/`: Leray numbers, nerves of convex sets, the theorem of Kalai and Meshulam,
  tolerance matroids, the theorem of Kim and Lew, the change of coefficients and the link-Leray
  dimension;
* `TopComb/ColorfulHelly/SetDimension.lean`: the dimension of a set and its relation to the nerve;
* `TopComb/ColorfulHelly/MinimalConvexSet.lean`: minimal compact convex sets that meet given closed
  sets, and their extreme points.

Theorem 2.3 and Lemmas 3.3, 3.4 and 3.8 are results of the library, as is the theorem of G. Wegner
that the nerve of a finite family of convex sets in `ℝ^d` is `d`-Leray.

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
DimensionalHelly/Defs.lean             complements of spans
DimensionalHelly/Preliminaries.lean    Section 3
DimensionalHelly/TopDimensional.lean   Theorems 2.2 and 2.4, Corollary 2.5
DimensionalHelly/Colorful.lean         Theorems 1.1 and 1.5
DimensionalHelly/Retaining.lean        Definition 1.6, Lemma 4.2
DimensionalHelly/GoodColors.lean       Lemmas 4.1, 4.3 and 4.5
DimensionalHelly/Combinatorics.lean    counting for Section 4
DimensionalHelly/Geometric.lean        the induction for Theorem 1.7
DimensionalHelly/GeometricMain.lean    Theorems 1.2, 1.3, 1.4, 1.7 and 4.4
DimensionalHelly/Certificates.lean     Lemmas 6.1 and 6.2
DimensionalHelly/KimLew.lean           the Kim–Lew condition, Theorem 2.3
DimensionalHelly/PositiveCases.lean    Section 6, Conjecture 2.6, Theorem 2.7
DimensionalHelly/SkeletonJoin.lean     Observation 7.1
DimensionalHelly/Sharpness.lean        Theorem 2.8
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

# Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small cover is attained for every n ≥ 4

> Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
> cover is attained for every n ≥ 4*, [arXiv:2611.31219](https://arxiv.org/abs/2611.31219).

All numbered theorems, lemmas, propositions and corollaries of the paper are formalized, with the
consequences for different fields and for the mod `p` Buchstaber invariants after Corollary 7, the
spectra of chromatic numbers after Proposition 13 and the necessary condition of Section 6, with
one qualification: in Proposition 13 orientability enters only through the algebraic condition of
the cited criterion of Nakayama and Nishimura, which is not formalized, see "Differences from the
paper". The rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SmallCoverColoring`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Section 1, `n ≤ χ(P) ≤ 2ⁿ − 1` | `chromaticNumber_le` | [`MainTheorem.lean`](SmallCoverColoring/MainTheorem.lean) |
| Theorem 1 | `theorem_1`, `theorem_1_smallCover`, `theorem_1_exists` | [`MainTheorem.lean`](SmallCoverColoring/MainTheorem.lean) |
| Lemma 2 | `lemma_2`, `lemma_2_codim_three` | [`Truncations.lean`](SmallCoverColoring/Truncations.lean) |
| Section 3, circuit faces and characteristic maps | `isNonsingularLabelling_iff` | [`Resolutions.lean`](SmallCoverColoring/Resolutions.lean) |
| Lemma 3 | `lemma_3`, `lemma_3_persistence` | [`Truncations.lean`](SmallCoverColoring/Truncations.lean) |
| Lemma 4(i) | `lemma_4_i` | [`Truncations.lean`](SmallCoverColoring/Truncations.lean) |
| Lemma 4(ii) | `lemma_4_ii` | [`Truncations.lean`](SmallCoverColoring/Truncations.lean) |
| Lemma 4(iii) | `lemma_4_iii` | [`Truncations.lean`](SmallCoverColoring/Truncations.lean) |
| Theorem 5 | `theorem_5`, `theorem_5_labels` | [`Resolutions.lean`](SmallCoverColoring/Resolutions.lean) |
| Proposition 6 | `proposition_6` | [`Resolutions.lean`](SmallCoverColoring/Resolutions.lean) |
| Corollary 7 | `corollary_7`, `corollary_7_max` | [`FiniteFields.lean`](SmallCoverColoring/FiniteFields.lean) |
| Section 3, fields with `q > r` elements | `corollary_7_separation` | [`FiniteFields.lean`](SmallCoverColoring/FiniteFields.lean) |
| Section 3, mod `p` Buchstaber invariants | `corollary_7_buchstaber` | [`FiniteFields.lean`](SmallCoverColoring/FiniteFields.lean) |
| Theorem 8 | `theorem_8`, `theorem_8_smallCover` | [`FiniteFields.lean`](SmallCoverColoring/FiniteFields.lean) |
| Lemma 10 | `lemma_10`, `lemma_10_saturated` | [`IntegralCase.lean`](SmallCoverColoring/IntegralCase.lean) |
| Theorem 11 | `theorem_11`, `theorem_11_exists`, `theorem_11_quasitoric` | [`IntegralCase.lean`](SmallCoverColoring/IntegralCase.lean) |
| Corollary 12 | `corollary_12`, `corollary_12_preservesFacetIntersections` | [`IntegralCase.lean`](SmallCoverColoring/IntegralCase.lean) |
| Proposition 13 | `proposition_13`, `proposition_13_max`, `proposition_13_smallCover` | [`OrientedCase.lean`](SmallCoverColoring/OrientedCase.lean) |
| Section 5, characteristic maps with image `X` | `exists_of_spanning`, `exists_image_eq` | [`MainTheorem.lean`](SmallCoverColoring/MainTheorem.lean) |
| Section 5, refinements with orientable small covers | `proposition_13_refinement` | [`OrientedCase.lean`](SmallCoverColoring/OrientedCase.lean) |
| Section 6, necessary condition for `2ⁿ − 1` pairwise intersecting facets | `labelTriples_of_pairwise_intersecting` | [`PairwiseIntersecting.lean`](SmallCoverColoring/PairwiseIntersecting.lean) |

**Not formalized:** the facts that the bound `2ⁿ − 1` is attained for `n = 1, 2` and, by the Four
Color Theorem, not for `n = 3`; the description of the facet `F′ ≅ L × Δˢ⁻¹` of a truncated polytope
and the number of its vertices in Section 2; Remark 9, a comment on the proof and on a cited lemma;
Remark 14, which relies on a computer example and on a cited theorem; the computer examples of
Sections 4–6 with their face vectors, which the paper reports without certificates; the criterion of
Nakayama and Nishimura for the orientability of a small cover, which is cited; and the discussion of
the Fano plane and of the earlier example in Section 6.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| simple polytope | `Convex.IsPolytope`, `TopComb.Polytopes.IsSimple` | [`Polytopes/BlindMani.lean`](../../lib/TopComb/Polytopes/BlindMani.lean) |
| facet graph, `χ(P)` | `TopComb.Polytopes.facetIntersectionGraph` | [`Resolution/TruncationSequences.lean`](../../lib/TopComb/QuasitoricManifolds/Resolution/TruncationSequences.lean) |
| cyclic polytope `Cⁿ(m)` | `TopComb.PolytopeTverberg.cyclicPolytope` | [`PolytopeTverberg/Neighborly.lean`](../../lib/TopComb/PolytopeTverberg/Neighborly.lean) |
| dual polytope | `TopComb.Polytopes.IsCombinatoriallyPolar` | [`Polytopes/CombinatorialPolarity.lean`](../../lib/TopComb/Polytopes/CombinatorialPolarity.lean) |
| truncation of a face | `TopComb.Polytopes.IsFaceCut`, `TopComb.Polytopes.upperPart` | [`Polytopes/FaceTruncations.lean`](../../lib/TopComb/Polytopes/FaceTruncations.lean) |
| truncation of a face of codimension at least `m` | `TopComb.QuasitoricManifolds.TruncationStep` | [`Resolution/AdmissibleTruncations.lean`](../../lib/TopComb/QuasitoricManifolds/Resolution/AdmissibleTruncations.lean) |
| characteristic map over `R` | `TopComb.QuasitoricManifolds.IsNonsingularLabelling` | [`Resolution/AdmissibleTruncations.lean`](../../lib/TopComb/QuasitoricManifolds/Resolution/AdmissibleTruncations.lean) |
| circuit, circuit face | `TopComb.QuasitoricManifolds.IsCircuit`, `TopComb.QuasitoricManifolds.IsCircuitFace` | [`Resolution/AdmissibleTruncations.lean`](../../lib/TopComb/QuasitoricManifolds/Resolution/AdmissibleTruncations.lean) |
| admissible truncation | `TopComb.QuasitoricManifolds.IsAdmissibleTruncation`, `TopComb.QuasitoricManifolds.IsAdmissibleLabel` | [`Resolution/AdmissibleTruncations.lean`](../../lib/TopComb/QuasitoricManifolds/Resolution/AdmissibleTruncations.lean) |
| resolution with labels from `X` | `TopComb.QuasitoricManifolds.IsResolution` | [`Resolution/PolytopeResolutions.lean`](../../lib/TopComb/QuasitoricManifolds/Resolution/PolytopeResolutions.lean) |
| quotient labelling `ν_H` | `IsQuotientLabelling`, `circuitFace` | [`Truncations.lean`](SmallCoverColoring/Truncations.lean) |
| original facets keep their intersection graph | `TopComb.QuasitoricManifolds.PreservesFacetIntersections` | [`Resolution/TruncationSequences.lean`](../../lib/TopComb/QuasitoricManifolds/Resolution/TruncationSequences.lean) |
| `N_q(n)` | `projectiveNumber` | [`FiniteFields.lean`](SmallCoverColoring/FiniteFields.lean) |
| mod `p` Buchstaber invariant `s_p`, `ℓ_p` | `TopComb.QuasitoricManifolds.fieldBuchstaberNumber`, `TopComb.QuasitoricManifolds.universalRank` | [`QuasitoricManifolds/FieldBuchstaberNumbers.lean`](../../lib/TopComb/QuasitoricManifolds/FieldBuchstaberNumbers.lean) |
| vector of odd weight | `IsOddVector` | [`OrientedCase.lean`](SmallCoverColoring/OrientedCase.lean) |
| `P` is the orbit space of a small cover or of a quasitoric manifold | `TopComb.QuasitoricManifolds.HasSmallCover`, `TopComb.QuasitoricManifolds.HasQuasitoricSpace` | [`QuasitoricManifolds/OrbitPolytopes.lean`](../../lib/TopComb/QuasitoricManifolds/OrbitPolytopes.lean) |
| locally standard action | `TopComb.QuasitoricManifolds.IsLocallyStandard` | [`QuasitoricManifolds/LocallyStandard.lean`](../../lib/TopComb/QuasitoricManifolds/LocallyStandard.lean) |
| small cover, quasitoric manifold of a characteristic map | `TopComb.QuasitoricManifolds.smallCover`, `TopComb.QuasitoricManifolds.quasitoricSpace` | [`QuasitoricManifolds/Space.lean`](../../lib/TopComb/QuasitoricManifolds/Space.lean) |

**Polytopes and truncations.** A polytope is a set in a real vector space of finite dimension, the
convex hull of a finite set of points, and not a combinatorial type. Its faces are sets. The
truncation of the face `L` by the hyperplane `f = c`, where `f < c` at the vertices of `L` and
`f > c` at the other vertices, is the polytope `upperPart P f c = P ∩ {f ≥ c}`. The old facet `F` is
identified with the facet `F ∩ {f ≥ c}`, so after a sequence of truncations that ends with `P` the
old facet `F` is the set `F ∩ P`.

**Simple polytopes.** `IsSimple P` states that every vertex of `P` has exactly `dim P` neighbours.
This is equivalent to the property that every vertex lies in exactly `dim P` facets, by
`TopComb.Polytopes.isSimpleVertex_iff_ncard_facets`.

**Labellings.** A labelling is a function on all sets, of which only the values at the facets are
used. `IsNonsingularLabelling R P ν` states that for every vertex `v` the family of the labels of
the facets through `v` is linearly independent over `R` and spans; over `ℤ` this means that it is a
basis of the lattice. For the spaces, a characteristic map is a matrix with one column for every
facet, and the two notions agree
(`TopComb.QuasitoricManifolds.isCharacteristic_iff_isNonsingularLabelling`).

**Orbit spaces.** `HasSmallCover P Λ` states that the matrix of the labels `Λ` is a characteristic
function over `ℤ/2`, and that the space `smallCover` that it defines, a quotient of the real
moment-angle complex, is a compact Hausdorff space with an atlas of charts to `ℝⁿ` and with a
continuous action of `{1, −1}ⁿ` that is locally standard, such that there is a homeomorphism `φ` of
the orbit space to `P` that respects the faces: the orbit of the class of `z` lies in the facet `F`
if and only if the coordinate `z F` is `0`, and the isotropy group of a point `x` is generated by
the images of the characters of the labels of the facets that contain `φ x`.
`HasQuasitoricSpace P Λ` is the analogue over `ℤ` for the torus `(S¹)ⁿ` and dimension `2n`. Both are
cases of the structure `TopComb.QuasitoricManifolds.IsManifoldOver`, a property of the space that
the characteristic function defines. An action is locally standard (`IsLocallyStandard`) if every
point has an invariant open neighbourhood with a homeomorphism `c` to an open subset of `ℝⁿ`, or of
`ℂⁿ` for the torus, such that `c (w • y) = α(w) • c(y)`, where `α` is the automorphism of the group
given by an invertible matrix over `ℤ/2` or `ℤ` and the group acts on `ℝⁿ` or `ℂⁿ` coordinate by
coordinate. This and the orbit space are the two conditions in the definition of Davis and
Januszkiewicz; the atlas follows from the first.

**Buchstaber invariants.** `universalRank F K`, the number `ℓ_p` for `F = 𝔽_p`, is the least `ℓ` such
that the vertices of `K` can be labelled by vectors of `F^ℓ` with linearly independent labels on
every simplex. Such a labelling is the same as a nondegenerate simplicial map from `K` to the
universal complex, the complex of the linearly independent subsets of `F^ℓ`.

**Chromatic numbers.** For Corollary 7, `chromaticNumbers F n` is the set of the chromatic numbers of
all simple polytopes of dimension `n` with a characteristic map over the finite field `F`, where
`q` is the number of elements of `F`. This set gives the maximum and the values that are attained.

**Refinements.** "The original facets induce the intersection graph of `Q`" is stated as
`PreservesFacetIntersections Q P`: every facet `F` of `Q` gives the facet `F ∩ P` of `P`, different
facets give different facets, and two of them intersect if and only if they intersect in `Q`. The
property is used in Theorem 8, Theorem 11, Corollary 12 and the refinements in Section 5. In
`corollary_12` the refinements are obtained by truncations of faces of codimension at least `2`, as
in Theorem 11; `corollary_12_preservesFacetIntersections` allows any simple polytope `P` of
dimension `n` with `PreservesFacetIntersections Q P`.

**Resolutions.** `IsResolution k X (P, ν) (P', ν')` states that there is a sequence of admissible
truncations from `(P, ν)` to `(P', ν')` with labels in `X`, such that every truncated face is
contained in the facets of some circuit face of `ν`, and that `ν'` is a characteristic map. In
Theorem 5 the dimension of `P` is the dimension of `U`, and the result is a simple polytope of the
same dimension; the statement about nonzero labels is `theorem_5_labels`.

## Differences from the paper

**Section 2, truncations of facets.** For a facet `L` the paper keeps the polytope and changes the
label. In the formalization the cut by a hyperplane close to `L` replaces `P` by a slightly smaller
polytope, in which a parallel facet takes the place of `L`. This case is relevant only for labels
equal to zero.

**Small covers.** In Theorem 1, Theorem 8 for `q = 2`, Theorem 11 and Proposition 13 the polytope is
the orbit space of the small cover or of the quasitoric manifold that the characteristic map defines;
the statements with this space are `theorem_1_smallCover`, `theorem_1_exists`,
`theorem_8_smallCover`, `theorem_11_quasitoric`, `proposition_13_smallCover` and
`proposition_13_refinement`. The print has no bound on `n` in Theorem 8; `theorem_8` has none either,
and `theorem_8_smallCover` assumes `n ≥ 1`. Every characteristic map over `ℤ/2` or `ℤ` in the package
defines such a space for `n ≥ 1`, by
`TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasSmallCover` and
`TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasQuasitoricSpace`. The homeomorphism of the
orbit space to the polytope respects the faces, and the isotropy groups are the ones given by the
characteristic map. That every small cover over `P` is of this form is a theorem of Davis and
Januszkiewicz, which is cited and not formalized; so the upper bounds are statements about
characteristic maps.

**Theorem 1.** The printed statement starts from the dual `Cⁿ(2ⁿ − 1)*`. `theorem_1` holds for every
polytope `P₀` whose face lattice is dual to the one of a cyclic polytope, with arbitrary parameters
`t₀ < t₁ < …` on the moment curve.

**Lemma 4.** The quotient labelling is a labelling with the property `IsQuotientLabelling`, and it
exists by `exists_isQuotientLabelling`. The hypothesis `u ∉ A` is not needed for the statements and
does not occur.

**Proposition 6.** The hypothesis that no label is zero is not needed and does not occur.

**Proposition 13.** By the cited criterion of Nakayama and Nishimura, a small cover is orientable if
and only if, for a suitable basis of `(ℤ/2)ⁿ`, all values of the characteristic map have an odd
number of nonzero coordinates. In the formalization orientability enters only through this algebraic
condition: the statements are about characteristic maps with values of odd weight, and the criterion
itself and the orientability of the manifold are not formalized.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* [`QuasitoricManifolds/Resolution/`](../../lib/TopComb/QuasitoricManifolds/Resolution) for the
  resolution of labellings (`exists_isResolution`), the chromatic numbers
  (`exists_truncationSteps_chromaticNumber_eq`) and the reduction of determinants over `ℤ`
  (`exists_truncationSteps_isNonsingularLabelling_int`);
* [`Polytopes/FaceTruncations.lean`](../../lib/TopComb/Polytopes/FaceTruncations.lean) and
  [`Polytopes/CyclicPolars.lean`](../../lib/TopComb/Polytopes/CyclicPolars.lean) for the facets of a
  truncated polytope and the polars of cyclic polytopes;
* [`QuasitoricManifolds/OrbitPolytopes.lean`](../../lib/TopComb/QuasitoricManifolds/OrbitPolytopes.lean)
  for the small covers and quasitoric manifolds over simple polytopes, their orbit spaces and isotropy
  groups, with the cubical coordinates on a simple polytope in
  [`QuasitoricManifolds/FacetCoordinates.lean`](../../lib/TopComb/QuasitoricManifolds/FacetCoordinates.lean)
  and the locally standard charts in
  [`QuasitoricManifolds/LocallyStandard.lean`](../../lib/TopComb/QuasitoricManifolds/LocallyStandard.lean);
* [`QuasitoricManifolds/FieldBuchstaberNumbers.lean`](../../lib/TopComb/QuasitoricManifolds/FieldBuchstaberNumbers.lean)
  for the Buchstaber numbers over a field;
* the vendored files on convex polytopes in [`lib/Vendor`](../../lib/Vendor), see the NOTICE there.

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
SmallCoverColoring/Truncations.lean    truncations, Lemmas 2, 3 and 4
SmallCoverColoring/Resolutions.lean    Theorem 5 and Proposition 6
SmallCoverColoring/MainTheorem.lean    Theorem 1 and characteristic maps with a given image
SmallCoverColoring/PairwiseIntersecting.lean
                                       the necessary condition of Section 6
SmallCoverColoring/FiniteFields.lean   Corollary 7 with its consequences and Theorem 8
SmallCoverColoring/IntegralCase.lean   Lemma 10, Theorem 11 and Corollary 12
SmallCoverColoring/OrientedCase.lean   Proposition 13 and the oriented refinements
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

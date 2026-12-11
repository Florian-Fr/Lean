# On affine Tverberg-type results without continuous generalization

> F. Frick, *On affine Tverberg-type results without continuous generalization*,
> [arXiv:1702.05466](https://arxiv.org/abs/1702.05466).

The paper's own results are formalized: Theorems 2.5, 2.7, 2.8, Corollary 2.9, Lemma 2.10,
Theorem 2.12, Corollary 2.13, Theorems 3.4, 4.2, 4.4 and 4.5, together with Lemma 2.11 (Özaydin)
and Theorem 4.1 (Soberón), which the paper quotes. Conjectures 2.1, 2.2 and the first half of
Conjecture 2.3 are formalized as definitions; Conjecture 2.2 is proved and Conjecture 2.1 is
refuted. Theorem 4.5 is formalized with a corrected range, `d ≥ 3` (see "Differences from the
paper"); the cited results the proofs do not need, and
Problem 2.6, are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`AffineTverbergType`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Conjecture 2.1, the AP conjecture is false | `corollary_2_9_not_APConj` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Conjecture 2.2, the affine AP conjecture holds | `affAPConjEq` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Conjecture 2.3, first half (Bukh–Loh–Nivasch) | `TopComb.porInput` | [`Por/Main.lean`](../../lib/TopComb/Por/Main.lean) |
| Conjecture 2.3, continuous relaxation is false | `corollary_2_9_not_topBLN` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.5 | `theorem_2_5` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.7 | `theorem_2_7`, `affAPConjEq`, `affPrescribableEq_of_bounds` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.8 | `theorem_2_8` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Corollary 2.9 | `corollary_2_9`, `corollary_2_9_tup123`, `corollary_2_9_not_APConj`, `corollary_2_9_not_topBLN` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Corollary 2.9, affine form of `TopBLN` | `topBLN_affine` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Lemma 2.10, for every balanced tuple | `lemma_2_10` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Lemma 2.11 (Özaydin, cited) | `lemma_2_11` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.12 | `theorem_2_12`, `theorem_2_12_prescribable` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Corollary 2.13 | `corollary_2_13` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Lemma 3.3 (Volovikov, cited) | `TopComb.Volovikov.volovikovInput` | [`Volovikov/Assembly.lean`](../../lib/TopComb/Volovikov/Assembly.lean) |
| Theorem 3.4 | `theorem_3_4` | [`Section3.lean`](AffineTverbergType/Section3.lean) |
| Theorem 4.1 (Soberón, cited) | `theorem_4_1` | [`Section4.lean`](AffineTverbergType/Section4.lean) |
| Theorem 4.2 | `theorem_4_2` | [`Section4.lean`](AffineTverbergType/Section4.lean) |
| Lemma 4.3 (Dold, cited) | `TopComb.lemma_9_6_cyclic` | [`Prime/Ozaydin.lean`](../../lib/TopComb/Prime/Ozaydin.lean) |
| Theorem 4.4 | `theorem_4_4` | [`Section4.lean`](AffineTverbergType/Section4.lean) |
| Theorem 4.5, composite `r` | `theorem_4_5`, `theorem_4_5_le` | [`Section4.lean`](AffineTverbergType/Section4.lean) |

**Not formalized:** Theorem 2.4 (Bukh–Loh–Nivasch, cited; Theorem 2.5 is proved from Pór's theorem
instead), Problem 2.6 (an open problem), Theorems 3.1 and 3.2 (Jojić–Vrećica–Živaljević, cited, not
used), Lemmas 3.3 and 4.3 in their general form (the forms used are proved in the library), the
remark on `C_{2r}^{*k}` after Theorem 4.4 (informal), the remark after Theorem 4.5 on Basu–Ghosh
(cited), and the second half of Conjecture 2.3 (not used).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Tverberg prescribable, affinely Tverberg prescribable | `TopComb.TopPrescribableEq`, `TopComb.AffPrescribableEq` | [`Prescribable/Exact.lean`](../../lib/TopComb/Prescribable/Exact.lean) |
| Tverberg admissible | `TvAdmissible` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.1, AP conjecture | `APConj` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.2, affine AP conjecture | `AffAPConjEq` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.3, continuous relaxation | `TopBLN`, `TopOccurs` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.3, first half | `TopComb.PorInput` | [`Prescribable/Inputs.lean`](../../lib/TopComb/Prescribable/Inputs.lean) |
| simplex `Δ_N`, `W_r^{⊕d}`, its sphere, deleted join | `TopComb.Simplex`, `TopComb.W`, `TopComb.SW`, `TopComb.J` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| intersecting face images | `TopComb.ImagesMeet` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| symmetric multiple chessboard complex | `TopComb.SigmaSet`, `TopComb.sigmaCx` | [`Spaces/Deleted.lean`](../../lib/TopComb/Spaces/Deleted.lean), [`Spaces/Chessboard.lean`](../../lib/TopComb/Spaces/Chessboard.lean) |
| affine maps on `[r]^{*(n+1)}`, collapsing an orbit | `AdmissiblePrescribable.joinAff`, `AdmissiblePrescribable.CollapsesOrbit` | [`Results/OrbitCollapse.lean`](../2612.02152/AdmissiblePrescribable/Results/OrbitCollapse.lean) |

**Prescribability.** The encodings are the library's (`TopComb`). The paper prescribes faces of
dimensions exactly `dᵢ` (§2). The library's `TopPrescribable` and `AffPrescribable` prescribe
dimensions `≤ dᵢ`; the exact notions are proved equivalent to them (`topPrescribableEq_iff`,
`affPrescribableEq_iff`), by monotonicity in `N` and padding of faces. The first half of
Conjecture 2.3 is `TopComb.PorInput` (library).

**Faces.** `Δ_N` is `Simplex N ⊆ ℝ^{N+1}`; a face is a vertex set `σ : Finset (Fin (N + 1))`, and
`dim σ = dᵢ` is `#σ = dᵢ + 1`. `ImagesMeet f σ` says `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`.

**Affine maps.** An affine map `Δ_N → ℝ^d` is given by its vertex images `p : Fin (N + 1) → ℝ^d`,
which may repeat. The paper's equivalent point-set form is `affPrescribableEq_iff_points`, for
sequences of points (repetitions allowed); this is at least as strong as the form for sets.

**Joins and chessboard complexes.** `(Δ_n)^{*r}_Δ ≅ [r]^{*(n+1)}` is the deleted join `J r n`,
`W_r^{⊕d}` is `W r d` (tuples of vectors with sum zero), its sphere is `SW r d`, and the symmetric
multiple chessboard complex `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is `SigmaSet r N dd` (realization) and
`sigmaCx r N dd` (abstract complex). The `ℤ/r`-action on `[r]^{*(n+1)}` is the `r`-cycle
`finRotate r`; affine maps on it are `joinAff p`; `CollapsesOrbit f z` says `f` is constant on the
orbit of `z`.

**Continuous relaxation of Conjecture 2.3.** `TopBLN r d` asks that every colorful partition
occur, for every continuous map `Δ_N → ℝ^d` with `N` large, along an order embedding of the index
set into the vertices of `Δ_N`.

## Differences from the paper

**Conjecture 2.3 and Theorem 2.7.** The first half of Conjecture 2.3 says that every colorful
partition occurs as a Tverberg partition in every sufficiently long sequence of generic points.
`TopComb.PorInput` states the consequence that the proofs use: for every colorful partition there
is a length `M` such that the sequences of `M` points in which it occurs are dense. The first half
of the conjecture implies it, because generic sequences are dense. `TopComb.porInput` proves this
form for all `r` and `d`. The paper proves that Conjecture 2.3 implies Conjecture 2.2;
`theorem_2_7` assumes only this form. This version is confirmed by the author.

**Lemma 2.11, Corollary 2.13 and Theorems 4.1, 4.2 and 4.4.** The Lean statements omit printed
hypotheses that the proofs do not use. `lemma_2_11` and `theorem_4_4` do not assume `d ≥ 1`.
`corollary_2_13` assumes `d ≤ r` but not `d ≥ 2`. `theorem_4_1` and `theorem_4_2` assume `r ≥ 1`
in place of `r ≥ 2`, and do not assume `d ≥ 1`.

**Lemmas 3.3 and 4.3.** The Lean statements are the cases that the proofs use; the general forms
are not formalized. `TopComb.Volovikov.volovikovInput` is Lemma 3.3 for an elementary abelian
`p`-subgroup of `𝔖_r` acting without fixed points on `Y = S(W_r^{⊕D})`, and an
`((r−1)D−1)`-connected space `X`. `TopComb.lemma_9_6_cyclic` is Lemma 4.3 for `G = ℤ/p` acting on
`K = [p]^{*(n+1)}` with `(p−1)d ≤ n`, and `V = W_p^{⊕d}`. This version is confirmed by the author.

**Theorem 3.4.** The paper's complex on `n` vertices is the complex on the vertices of `Δ_N` in
`theorem_3_4`, with `n = N + 1`. So the statement assumes `n ≥ 1`, as the paper implicitly does,
and the condition `n ≥ m + 2` reads `(r−1)(d+1) ≤ N`. This convention is confirmed by the author.

**Theorem 4.5.** The statement holds for `d ≥ 3` (`theorem_4_5`), as does Theorem 9.8 of
arXiv:2612.02152 (`AdmissiblePrescribable.Final.theorem_9_8`). The printed statement assumes
`d ≥ 1`. For `(r, d) = (4, 1), (4, 2)` and `(9, 1)`, with `n = (r−1)d`, it does not hold. There,
`[r]^{*(n+1)}` is `(n−1)`-connected and `n`-dimensional with a free `ℤ/r`-action. So a continuous
map that collapses no orbit is the same as a `ℤ/r`-map `[r]^{*(n+1)} → S(W_r^{⊕d})`. Such a map
exists if and only if the Euler class `e(W_r^{⊕d})` vanishes in `Hⁿ(Bℤ/r)`. This class is `a·u`
for `(4, 1)`, `2u³` for `(4, 2)` and `24u⁴ = 6u⁴ ≠ 0` (in `ℤ/9`) for `(9, 1)`; here `u` generates
`H²(Bℤ/r; ℤ)` and `a` generates `H¹` with twisted coefficients. None vanishes, so in these cases
every continuous map collapses an orbit. Özaydin's construction, which the proof quotes, gives
the map for `d ≥ 3`. This analysis is an inference and is not checked in Lean. The cases
`d ∈ {1, 2}` with other composite `r` are not covered. `theorem_4_5_le` gives the statement for
every `n ≤ (r−1)d`. This correction is confirmed by the author.

## Dependencies

This package requires [`lib/`](../../lib/README.md) and
[`papers/2612.02152`](../2612.02152/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from 2612.02152 (namespace `AdmissiblePrescribable.Final`): `Final.theorem_9_2` (affine
  prescribability, from Pór), `Final.theorem_4_1` (the lower bound), `Final.theorem_8_1`,
  `Final.lemma_8_2`, `Final.corollary_8_3` (balanced case), `Final.theorem_8_4` (chessboard
  complexes), `Final.theorem_9_4`, `9_5`, `9_7`, `9_8` (orbit collapsing), and the conditional
  `AdmissiblePrescribable.theorem_9_2` for Theorem 2.7;
* from the library: `porInput`, `isClosed_occurs`, `exists_colorful`, `ozaydinInput`;
* from the library, the modules specific to this paper: `TopComb/Prescribable/Exact.lean` (exact
  dimensions, monotonicity in `N`, padding, face inclusions, the point-set form) and
  `TopComb/Prescribable/Balanced.lean` (chessboard complexes of balanced tuples).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. The packages it requires have their own
checks (`../../lib/scripts/verify.sh`, `../2612.02152/scripts/verify.sh`).

## Layout

```
AffineTverbergType/Defs.lean       TvAdmissible, APConj, AffAPConjEq, TopOccurs, TopBLN, tup123
AffineTverbergType/Section2.lean   Theorems 2.5, 2.7, 2.8, Corollary 2.9, Lemmas 2.10, 2.11,
                                   Theorem 2.12, Corollary 2.13
AffineTverbergType/Section3.lean   Theorem 3.4
AffineTverbergType/Section4.lean   Theorems 4.1, 4.2, 4.4, 4.5
Audit.lean                         statements and axiom checks
scripts/verify.sh                  verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

# Fair division and generalizations of Sperner- and KKM-type results

> M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner, *Fair division
> and generalizations of Sperner- and KKM-type results*,
> [arXiv:1701.04955](https://arxiv.org/abs/1701.04955).

This is a thin package. It states, in the paper's numbering, the results of Section 3 that are
proved in the formalization of arXiv:1702.07325 ([`papers/1702.07325`](../1702.07325/README.md),
namespace `SecretPreferences`) and in the shared library ([`lib/`](../../lib/README.md), namespace
`TopComb.FairDivision`), and proves each by the corresponding declaration there: Corollaries 3.4,
3.7 and 3.9 and Theorems 3.6 and 3.8; Theorem 3.3 is proved in the library. The other sections of
the paper and the other results of Section 3 are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FairDivisionKKM`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 3.3, Gale's colorful KKM theorem | `TopComb.FairDivision.colorful_kkm` | [`FairDivision/KKM.lean`](../../lib/TopComb/FairDivision/KKM.lean) |
| Corollary 3.4, envy-free cake division for hungry players | `corollary_3_4` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Theorem 3.6, strong colorful KKM | `theorem_3_6` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Corollary 3.7, secretive cake cutting | `corollary_3_7` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Theorem 3.8, strong colorful KKM for dual covers | `theorem_3_8` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Corollary 3.9, secretive rental harmony | `corollary_3_9` | [`Results.lean`](FairDivisionKKM/Results.lean) |

**Not formalized:** the other sections of the paper, and the other results of Section 3.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| points of the simplex | `stdSimplex` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| KKM and dual KKM covers | `TopComb.FairDivision.IsKKMCover`, `TopComb.FairDivision.IsDualKKMCover`, `TopComb.FairDivision.simplexFace` | [`FairDivision/KKM.lean`](../../lib/TopComb/FairDivision/KKM.lean) |

**Simplex.** Points of the simplex (prices, lengths of consecutive cake pieces) are points of
Mathlib's `stdSimplex ℝ (Fin (d + 1))`.

**KKM covers.** The KKM and dual KKM covers are the library's `IsKKMCover` and `IsDualKKMCover`,
stated with faces `simplexFace`. Their sets are subsets of the ambient space `Fin (d + 1) → ℝ`,
closed there; for subsets of the simplex this is the paper's condition.

**Preferences.** Preferences are set-valued and closed, allowing ties. See the README of
[`papers/1702.07325`](../1702.07325/README.md) ("Definitions") for the details of these
encodings.

## Differences from the paper

The Lean statements have the paper's hypotheses and conclusions.

## Dependencies

This package requires [`lib/`](../../lib/README.md) and
[`papers/1702.07325`](../1702.07325/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from `papers/1702.07325`, `SecretPreferences/FairDivision.lean` and `Rental.lean`:
  `cake_cutting`, `secretive_cake_cutting`, `secretive_roommate`;
* from the library, `TopComb/FairDivision/KKM.lean`: the KKM and dual KKM covers, the strong
  colorful KKM theorems and Gale's colorful KKM theorem.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. The packages it requires have their own checks
(`../1702.07325/scripts/verify.sh`, `../../lib/scripts/verify.sh`).

## Layout

```
FairDivisionKKM/Results.lean   the results of Section 3, in the paper's numbering
Audit.lean                     statements and axiom checks
scripts/verify.sh              verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

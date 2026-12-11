# Achieving rental harmony with a secretive roommate

> F. Frick, K. Houston-Edwards, F. Meunier, *Achieving rental harmony with a secretive roommate*,
> [arXiv:1702.07325](https://arxiv.org/abs/1702.07325).

All three numbered theorems of version 2 of the paper
([arXiv:1702.07325v2](https://arxiv.org/abs/1702.07325v2)) are formalized. The package also
formalizes the strong colorful KKM results and fair-division corollaries of §3 of M. Asada,
F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner, *Fair division and
generalizations of Sperner- and KKM-type results*
([arXiv:1701.04955v1](https://arxiv.org/abs/1701.04955v1)); the package
[`papers/1701.04955`](../1701.04955/README.md) restates them in the numbering of 1701.04955. The
algorithmic parts of both papers are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SecretPreferences`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, secretive rental harmony | `secretive_roommate` | [`Rental.lean`](SecretPreferences/Rental.lean) |
| Theorem 2, multiplicity hulls of triangulation facets | `thm2`, `thm2_facet` | [`Multiplicity.lean`](SecretPreferences/Multiplicity.lean) |
| Theorem 3 (Babson), labels on a common simplex | `thm3` | [`Babson.lean`](SecretPreferences/Babson.lean) |
| Theorem 3.3 of 1701.04955 (Gale), and its dual | `colorful_kkm`, `dual_colorful_kkm` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Corollary 3.4 of 1701.04955, envy-free cake division | `cake_cutting` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Theorem 3.6 of 1701.04955, strong colorful KKM | `strong_colorful_kkm` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Corollary 3.7 of 1701.04955, secretive cake cutting | `secretive_cake_cutting` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Theorem 3.8 of 1701.04955, strong dual colorful KKM | `strong_dual_colorful_kkm` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Corollary 3.9 of 1701.04955, secretive rental harmony | `secretive_roommate` | [`Rental.lean`](SecretPreferences/Rental.lean) |
| Su's rental harmony (cited) | `rental_harmony`, `exists_prices_perm_mem_demand` | [`Rental.lean`](SecretPreferences/Rental.lean) |

**Not formalized:** the explicit path-following algorithm, its runtime, the discrete one-cent
procedure, and Sperner parity, which are algorithmic or not needed by the proofs; the other
sections of 1701.04955 (Sections 2 and 4) and the Bapat statements are outside this package.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| prices and cake-piece lengths | `stdSimplex` | [`Rental.lean`](SecretPreferences/Rental.lean) |
| KKM and dual KKM covers | `IsKKMCover`, `IsDualKKMCover`, `simplexFace` | [`FairDivision/KKM.lean`](../../lib/TopComb/FairDivision/KKM.lean) |
| Sperner labelings | `TopComb.FairDivision.IsSpernerLabeling` | [`FairDivision/Sperner.lean`](../../lib/TopComb/FairDivision/Sperner.lean) |
| label multiplicities, lattice points | `mult`, `IsLatticePoint` | [`Multiplicity.lean`](SecretPreferences/Multiplicity.lean) |

**Prices.** Prices and cake-piece lengths are points of the standard simplex
`stdSimplex ℝ (Fin (m + 1))`: nonnegative real coordinates summing to one. For `m` known roommates
there are `m+1` rooms.

**Rental preferences.** `D i p` is the set of rooms that roommate `i` accepts at prices `p`, so
ties are allowed. The rental hypotheses ([`Rental.lean`](SecretPreferences/Rental.lean)) are:
every known roommate accepts at least one room at every price vector; for each roommate and room,
the set of price vectors at which that room is accepted is closed in the simplex; if some room is
free, every accepted room is free.

**Cake preferences.** Hunger means that every accepted piece has positive length.

**KKM covers.** KKM covers (`IsKKMCover`) use the face-cover condition over every finite subset of
labels, with faces `simplexFace`. Dual KKM covers (`IsDualKKMCover`) use the complementary labels
on every proper face and also require a cover of the whole simplex. The cover sets live in the
ambient coordinate space `Fin (d + 1) → ℝ` and must be closed there. These are the library's
definitions, exported into the `SecretPreferences` namespace.

**Triangulations.** Triangulations are finite Mathlib geometric simplicial complexes whose space
is the entire standard simplex. Sperner labels (`TopComb.FairDivision.IsSpernerLabeling`) lie in
the positive coordinate support of each vertex.

## Differences from the paper

**Theorem 1.** The paper assumes that the roommates do not care about one-cent error margins and
are indifferent among free rooms, and finds a division of the rent that is envy-free up to one
cent. `secretive_roommate` assumes instead, as Su does, that for each roommate and room the set of
price vectors at which the room is accepted is closed; it does not assume indifference among free
rooms. Its conclusion holds exactly: there is one price vector such that, whichever room the
secretive roommate takes, the other roommates can be assigned bijectively to the remaining rooms,
each to a room they accept. Indifference among free rooms follows from these hypotheses, as the
paper remarks (`free_mem_demand`). This version is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Sperner's lemma, existence of a fully labeled facet | `TopComb.FairDivision.sperner` | [`FairDivision/Sperner.lean`](../../lib/TopComb/FairDivision/Sperner.lean) |
| Open-set companion of the closed-cover matching | `TopComb.FairDivision.open_cover_matching` | [`FairDivision/OpenCover.lean`](../../lib/TopComb/FairDivision/OpenCover.lean) |
| KKM covers characterized by positive supports | `isKKMCover_iff` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |

`TopComb.FairDivision.sperner` is the existence form of Sperner's lemma, returning an actual fully
labeled facet. `TopComb.FairDivision.open_cover_matching` uses distance to the complement with a
separate whole-space case. `isKKMCover_iff`: a KKM cover is a closed family covering every point
by a label in its positive support.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `lib/TopComb/FairDivision`, namespace `TopComb.FairDivision`, the reusable core; this package
  exports the library's definitions and restates its theorems with one-line proofs;
* from it, `Surjectivity.lean`: a continuous face-preserving simplex map is onto, from the Tau
  Ceti compact-convex Brouwer theorem and the normalized positive part of `x+p-f(x)`;
* `Weighted.lean`: the rectangular stochastic-matrix inequality and Hall matching, followed by
  normalization of continuous preference weights and a preimage of the barycenter;
* `ClosedCover.lean`: positive distance weights, compactness, and a matching that occurs
  frequently along a convergent subsequence; empty sets receive weight zero explicitly;
* `OpenCover.lean`, `Interpolation.lean` and `Sperner.lean`: Tau Ceti's piecewise affine
  interpolation, common barycentric coordinates, face preservation, and weighted-labeling
  surjectivity;
* `Demand.lean`: `free_mem_demand`, `exists_perm_of_secretive`;
* `KKM.lean`: `simplexFace`, `IsKKMCover`, `IsDualKKMCover`, the strong colorful KKM theorems,
  `colorful_kkm`, `dual_colorful_kkm`; and `Basic.lean`;
* Tau Ceti, `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint` and
  `TauCeti.Analysis.Convex.SimplicialComplex.Interpolation`. The package vendors no code.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library's
[`Audit/FairDivision.lean`](../../lib/Audit/FairDivision.lean) and replays the modules of
`lib/TopComb/FairDivision` and the Tau Ceti Brouwer and interpolation modules used here. The
package uses Mathlib's set-valued simplex API; its deprecation linter is disabled locally in
`Babson.lean`, `FairDivision.lean`, `Multiplicity.lean` and `Rental.lean`, and all other warning
and proof gates remain enabled. [`verification.txt`](verification.txt) is the output of a run.

## Layout

```
SecretPreferences.lean                 root module; to use the package, import SecretPreferences
SecretPreferences/Rental.lean          Theorem 1 of 1702.07325, Su's rental harmony
SecretPreferences/Multiplicity.lean    Theorem 2 of 1702.07325
SecretPreferences/Babson.lean          Theorem 3 of 1702.07325
SecretPreferences/FairDivision.lean    the KKM and cake-cutting results of 1701.04955, §3
SecretPreferences/Basic.lean, Surjectivity.lean, Weighted.lean, ClosedCover.lean, OpenCover.lean,
  Interpolation.lean, Sperner.lean     paper-facing names for the library's fair-division core
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
verification.txt                       output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

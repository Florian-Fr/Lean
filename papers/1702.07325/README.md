# Achieving rental harmony with a secretive roommate

> F. Frick, K. Houston-Edwards, F. Meunier, *Achieving rental harmony with a secretive roommate*,
> [arXiv:1702.07325](https://arxiv.org/abs/1702.07325).

All three numbered theorems of version 2 of the paper
([arXiv:1702.07325v2](https://arxiv.org/abs/1702.07325v2)) are formalized, together with Sperner's
lemma in its parity form (§2), the three-roommate rule of §3, the discrete form of Theorem 1 up to
one-cent error margins (§4) and the example of §6. The package also formalizes the strong colorful
KKM results and the fair-division corollaries of §3 of M. Asada, F. Frick, V. Pisharody, M. Polevy,
D. Stoner, L. H. Tsang, Z. Wellner, *Fair division and generalizations of Sperner- and KKM-type
results* ([arXiv:1701.04955v1](https://arxiv.org/abs/1701.04955v1)), which the package
[`papers/1701.04955`](../1701.04955/README.md) restates in the numbering of 1701.04955,
Lemma 3.1 of that paper, Sperner's lemma, and Theorem 3.5 of that paper, Bapat's colorful
Sperner lemma, with Bapat's count of at least `(d+1)!` colorful pairs of facets and orderings.
The path-following algorithm of §5 and the questions of §6 are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SecretPreferences`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| §2, Sperner's lemma, parity form | `sperner_parity` | [`Parity.lean`](SecretPreferences/Parity.lean) |
| §3, Proof 1, three-roommate rule | `threeRoommateRule_of_ne`, `threeRoommateRule_self_ne`, `threeRoommateRule_fullyLabeled` | [`ThreeRoommates.lean`](SecretPreferences/ThreeRoommates.lean) |
| §3, Sperner's lemma for two labelings | `two_labelings` | [`ThreeRoommates.lean`](SecretPreferences/ThreeRoommates.lean) |
| Theorem 1, secretive rental harmony | `secretive_roommate` | [`Rental.lean`](SecretPreferences/Rental.lean) |
| §4, corner choices `π(i) = i + 1` | `corner_relabeling` | [`Discrete.lean`](SecretPreferences/Discrete.lean) |
| Theorem 1, discrete form of §4 | `theorem_1_discrete` | [`Discrete.lean`](SecretPreferences/Discrete.lean) |
| Theorem 1, up to one-cent error margins | `theorem_1_one_cent` | [`Discrete.lean`](SecretPreferences/Discrete.lean) |
| Theorem 2, multiplicity hulls of triangulation facets | `thm2`, `thm2_facet` | [`Multiplicity.lean`](SecretPreferences/Multiplicity.lean) |
| Theorem 3 (Babson), labels on a common simplex | `thm3` | [`Babson.lean`](SecretPreferences/Babson.lean) |
| §6, the six lattice triangles | `example_hull_iff`, `example_labelings` | [`Example.lean`](SecretPreferences/Example.lean) |
| Lemma 3.1 of 1701.04955, Sperner's lemma | `sperner_parity` | [`Parity.lean`](SecretPreferences/Parity.lean) |
| Theorem 3.5 of 1701.04955 (Bapat), colorful Sperner lemma | `bapat` | [`Bapat.lean`](SecretPreferences/Bapat.lean) |
| §3 of 1701.04955, Bapat's count of `(d+1)!` pairs | `bapat_count` | [`Bapat.lean`](SecretPreferences/Bapat.lean) |
| Theorem 3.3 of 1701.04955 (Gale), and its dual | `colorful_kkm`, `dual_colorful_kkm` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Corollary 3.4 of 1701.04955, envy-free cake division | `cake_cutting` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Theorem 3.6 of 1701.04955, strong colorful KKM | `strong_colorful_kkm` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Corollary 3.7 of 1701.04955, secretive cake cutting | `secretive_cake_cutting` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Theorem 3.8 of 1701.04955, strong dual colorful KKM | `strong_dual_colorful_kkm` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Corollary 3.9 of 1701.04955, secretive rental harmony | `secretive_roommate` | [`Rental.lean`](SecretPreferences/Rental.lean) |
| Su's rental harmony (cited) | `rental_harmony`, `exists_prices_perm_mem_demand` | [`Rental.lean`](SecretPreferences/Rental.lean) |

**Not formalized:** the path-following algorithm of §5 and its termination, which are algorithmic
(the surjectivity they prove is formalized by another argument, from Brouwer's fixed point
theorem); Questions 1 and 2 of §6, which are open-ended questions rather than statements; the
other sections of 1701.04955 (Sections 2 and 4), which are outside this package.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| prices and cake-piece lengths | `TopComb.simplex` | [`Rental.lean`](SecretPreferences/Rental.lean) |
| KKM and dual KKM covers | `IsKKMCover`, `IsDualKKMCover`, `simplexFace` | [`FairDivision/KKM.lean`](../../lib/TopComb/FairDivision/KKM.lean) |
| Sperner labelings | `TopComb.FairDivision.IsSpernerLabeling` | [`FairDivision/Sperner.lean`](../../lib/TopComb/FairDivision/Sperner.lean) |
| label multiplicities, lattice points | `mult`, `IsLatticePoint` | [`Multiplicity.lean`](SecretPreferences/Multiplicity.lean) |
| the nine-entry rule of §3 | `threeRoommateRule` | [`ThreeRoommates.lean`](SecretPreferences/ThreeRoommates.lean) |
| the point `y = (2 − 3ε, 2ε, ε)` of §6 | `exampleY` | [`Example.lean`](SecretPreferences/Example.lean) |

**Prices.** Prices and cake-piece lengths are points of the standard simplex
`TopComb.simplex (Fin (m + 1))`: nonnegative real coordinates summing to one. For `m` known roommates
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
the positive coordinate support of each vertex, so the corner `e_i` has label `i`. The labels and
rooms `1, …, n` of the paper are `0, …, n − 1` in Lean.

**Facets and orderings.** In Bapat's theorem and count, an ordering `v₀, …, v_d` of the vertices
of a facet `σ` is a tuple `v : Fin (d + 1) → ℝ^{d+1}` whose image is `σ`; as `σ` has `d + 1`
vertices, `v` is a bijection onto them. Bapat's count is a lower bound for the `Set.ncard` of
the set of colorful pairs `(σ, v)`; `ncard` is `0` for infinite sets, so the bound also shows
that the set is finite.

## Differences from the paper

**Theorem 1.** The paper assumes that the roommates do not care about one-cent error margins and
are indifferent among free rooms, and finds a division of the rent that is envy-free up to one
cent. `secretive_roommate` assumes instead, as Su does, that for each roommate and room the set of
price vectors at which the room is accepted is closed; it does not assume indifference among free
rooms. Its conclusion holds exactly: there is one price vector such that, whichever room the
secretive roommate takes, the other roommates can be assigned bijectively to the remaining rooms,
each to a room they accept. Indifference among free rooms follows from these hypotheses, as the
paper remarks (`free_mem_demand`). This version is confirmed by the author.

**Theorem 1, one-cent form.** `theorem_1_one_cent` states Theorem 1 with the paper's conditions
1–3 and without closedness. Condition 1 is the hypothesis `hne`. Of condition 2 it uses only that
every free room is acceptable when some room is free (`hfree`), which conditions 1 and 2 together
imply. Condition 3, that the roommates do not care about one-cent error margins, is read as
follows: for every `ε > 0` there is a division `p` of the rent such that, whichever room the
secretive roommate takes, the other roommates can be assigned bijectively to the remaining rooms,
each to a room they accept at a division of the rent within `ε` of `p` in the maximum norm. This
reading is confirmed by the author.

**Example of §6.** The paper takes `ε > 0` small; `example_hull_iff` assumes `0 < ε < 1/3`, and
`example_labelings` uses `ε = 1/10`. The count "exactly six choices of three lattice points" is
stated as a characterization: a set of at most three lattice points of `2 • Δ₂` contains `y` in
its convex hull exactly when it consists of `(2,0,0)`, one of `(0,2,0)`, `(1,1,0)`, and one of
`(1,0,1)`, `(0,0,2)`, `(0,1,1)`. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Sperner's lemma, existence of a fully labeled facet | `TopComb.FairDivision.sperner` | [`FairDivision/Sperner.lean`](../../lib/TopComb/FairDivision/Sperner.lean) |
| Triangulations of the simplex are pseudomanifolds | `TopComb.FairDivision.toSimplexTriangulation` | [`FairDivision/Pseudomanifold.lean`](../../lib/TopComb/FairDivision/Pseudomanifold.lean) |
| Triangulations of the simplex of any mesh | `TopComb.FairDivision.exists_fine_triangulation` | [`FairDivision/FineTriangulation.lean`](../../lib/TopComb/FairDivision/FineTriangulation.lean) |
| Open-set companion of the closed-cover matching | `TopComb.FairDivision.open_cover_matching` | [`FairDivision/OpenCover.lean`](../../lib/TopComb/FairDivision/OpenCover.lean) |
| KKM covers characterized by positive supports | `isKKMCover_iff` | [`FairDivision.lean`](SecretPreferences/FairDivision.lean) |
| Bapat's count, oriented form: the signed count is exactly `(d+1)!` | `TopComb.FairDivision.sum_sign_mul_colorDet` | [`FairDivision/Bapat.lean`](../../lib/TopComb/FairDivision/Bapat.lean) |
| Combinatorial Stokes formula for vertex maps to vectors | `TopComb.FairDivision.sum_sign_mul_det` | [`FairDivision/Bapat.lean`](../../lib/TopComb/FairDivision/Bapat.lean) |

`TopComb.FairDivision.sperner` is the existence form of Sperner's lemma, returning an actual fully
labeled facet. `TopComb.FairDivision.toSimplexTriangulation`: every finite geometric triangulation
of the simplex is pure, has at most two facets on each ridge, and its boundary ridges triangulate
the coordinate facets, so the door-counting argument applies to it.
`TopComb.FairDivision.open_cover_matching` uses distance to the complement with a separate
whole-space case. `isKKMCover_iff`: a KKM cover is a closed family covering every point
by a label in its positive support. `TopComb.FairDivision.sum_sign_mul_colorDet`: weight each
colorful pair `(σ, v)` by the sign of the determinant of the coordinates of `v₀, …, v_d` times
the sign of the color permutation `j ↦ c_j(v_j)`; the weights sum to `(d+1)!`, which gives
Bapat's count (each pair contributes `±1`). This is the form of Bapat's theorem stated by Meunier
and Su (arXiv:1801.02044, §4). Its proof applies
`TopComb.FairDivision.sum_sign_mul_det`: for a map `g` from the vertices to vectors with
constant coordinate sum `s` and `g(v)_a = 0` whenever `v_a = 0`, the facet orderings `w`, weighted
by their orientation, have `∑ det[g(w₀), …, g(w_d)] = (d+1)! s^{d+1}`. The count is a count of
pairs, not of color permutations: a color permutation need not be realized by any pair (`d = 1`,
one interior vertex `m`, `c₀ = (0, 0, 1)`, `c₁ = (0, 1, 1)` on `(e₀, m, e₁)` realize only the
identity, by two pairs).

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
* `Demand.lean`: `free_mem_demand`, `exists_perm_of_secretive`, `exists_pos_rotate_zero`;
* `Pseudomanifold.lean`: triangulations of the simplex as PaperLib `Geometry.SimplexTriangulation`s
  and Sperner parity, through the vendored PaperLib modules `Pseudomanifold`, `Sperner`,
  `KuhnTriangulation` and `SimplexTriangulation` (see `lib/Vendor/PaperLib/NOTICE`);
* `Bapat.lean`: the combinatorial Stokes formula, the inclusion–exclusion over subsets of the
  labelings, and Bapat's theorem and count;
* `FineTriangulation.lean`: triangulations of any mesh, from Tau Ceti's subdivision theorem;
* `KKM.lean`: `simplexFace`, `IsKKMCover`, `IsDualKKMCover`, the strong colorful KKM theorems,
  `colorful_kkm`, `dual_colorful_kkm`; and `Basic.lean`;
* Tau Ceti, `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`,
  `TauCeti.Analysis.Convex.SimplicialComplex.Interpolation` and
  `TauCeti.Analysis.Convex.SimplicialComplex.Subdivision`. The package vendors no code.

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
`lib/TopComb/FairDivision`, the Tau Ceti Brouwer, interpolation and subdivision modules and the
vendored PaperLib modules used here. The package uses Mathlib's set-valued simplex API; its
deprecation linter is disabled locally in `Babson.lean`, `Bapat.lean`, `Discrete.lean`,
`Example.lean`, `FairDivision.lean`, `Multiplicity.lean`, `Parity.lean`, `Rental.lean` and
`ThreeRoommates.lean`, and all other warning and proof gates remain enabled.
[`verification.txt`](verification.txt) is the output of a run.

## Layout

```
SecretPreferences.lean                 root module; to use the package, import SecretPreferences
SecretPreferences/Rental.lean          Theorem 1 of 1702.07325, Su's rental harmony
SecretPreferences/Multiplicity.lean    Theorem 2 of 1702.07325
SecretPreferences/Babson.lean          Theorem 3 of 1702.07325
SecretPreferences/Discrete.lean        Theorem 1 of 1702.07325, discrete and one-cent forms (§4)
SecretPreferences/Parity.lean          Sperner's lemma, parity form (§2)
SecretPreferences/ThreeRoommates.lean  the three-roommate rule and two labelings (§3)
SecretPreferences/Example.lean         the example of §6
SecretPreferences/FairDivision.lean    the KKM and cake-cutting results of 1701.04955, §3
SecretPreferences/Bapat.lean           Bapat's theorem and count (1701.04955, §3)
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

# A Topological Figiel–Lindenstrauss–Milman Theorem and its Applications

> F. Frick, K. Hosseini, E. Myzelev, A. Narnapatti, A. Vasileuski, *A Topological
> Figiel–Lindenstrauss–Milman Theorem and its Applications*,
> [arXiv:2609.10402](https://arxiv.org/abs/2609.10402).

The results of version 2 of the paper ([arXiv:2609.10402v2](https://arxiv.org/abs/2609.10402v2))
are formalized, listed row by row in [`RESULTS.md`](RESULTS.md): the topological FLM inequality
(Theorem 2, its simplicial form and Theorem 12), projective space triangulations (Section 3), the
low-dimensional factorization through Postnikov sections and the vertex bounds (Section 4,
Theorems 7 and 29, Corollaries 8 and 23–28), and the combinatorial and geometric applications of
Section 5. The results of the paper that are proved in the shared library `TopComb` (Borsuk–Ulam
`TopComb.index_sphere`, Lemma 20 `TopComb.Truncated.precomposition`, the box-complex
inequalities, the Adams–Bush–Frick bounds, the Steenrod squares, de Rham's theorem, and the
Delsarte and Kabatiansky–Levenshtein bounds) have rows in the result map under their library
names, written in full. The introduction's transfer from the clique gap to the box-complex
index and coindex is formalized as a polynomial-time reduction of promise problems.

Every result is proved without `sorry` and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Names without a namespace are in
`TopologicalFLM`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

The [result map](RESULTS.md) lists, row by row, the Lean declarations for every result of the
paper, with notes on each statement, and the conventions it uses; the table below summarizes the
main results.

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2, topological FLM inequality | `topologicalFLM`, `topologicalFLM_index`, `Simplicial.simplicialFLM` | [`Main.lean`](TopologicalFLM/Main.lean), [`Bounds.lean`](TopologicalFLM/Bounds.lean), [`SimplicialFLM.lean`](TopologicalFLM/SimplicialFLM.lean) |
| Borsuk–Ulam (cited) | `TopComb.index_sphere` | [`Index/Sphere.lean`](../../lib/TopComb/Index/Sphere.lean) |
| Theorem 12 | `matrixBound` | [`Matrix.lean`](TopologicalFLM/Matrix.lean) |
| Corollary 4, projective space triangulations | `projective_triangulation` | [`Projective.lean`](TopologicalFLM/Projective.lean) |
| Theorem 5 | `projective_triangulation_upper` | [`ProjectiveUpper.lean`](TopologicalFLM/ProjectiveUpper.lean) |
| Theorem 7, factorization through Postnikov sections | `Postnikov.postnikov_factor`, `Postnikov.universal_factor` | [`PostnikovFactor.lean`](TopologicalFLM/PostnikovFactor.lean), [`UniversalFactor.lean`](TopologicalFLM/UniversalFactor.lean) |
| Lemma 20 | `TopComb.Truncated.precomposition` | [`Homotopy/Truncated.lean`](../../lib/TopComb/Homotopy/Truncated.lean) |
| Corollary 24 | `Postnikov.cohomology_surj` | [`CohomologyFactor.lean`](TopologicalFLM/CohomologyFactor.lean) |
| Corollary 25 | `ConnectedCover.principal_uniform` | [`FiniteGroupObstruction.lean`](TopologicalFLM/FiniteGroupObstruction.lean) |
| Corollaries 8 and 26, vertex bounds | `projective_homotopy_triangulation`, `Geometry.real_grassmannian_vertices_verified`, `Geometry.complex_grassmannian_vertices_verified`, `Geometry.flags_vertices_verified`, `Geometry.special_orthogonal_verified`, `Geometry.unitary_vertices_verified`, `Postnikov.aspherical` | [`HomotopyProjective.lean`](TopologicalFLM/HomotopyProjective.lean), [`RealGrassmannVertices.lean`](TopologicalFLM/RealGrassmannVertices.lean), [`GrassmannPluckerPowers.lean`](TopologicalFLM/GrassmannPluckerPowers.lean), [`FlagManifoldBound.lean`](TopologicalFLM/FlagManifoldBound.lean), [`SpinHeight.lean`](TopologicalFLM/SpinHeight.lean), [`UnitaryVertices.lean`](TopologicalFLM/UnitaryVertices.lean), [`Aspherical.lean`](TopologicalFLM/Aspherical.lean) |
| Theorem 29, algorithms | `Algorithms.TapeMachine.FaceWords.theorem29_height_verified`, `Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_verified` | [`VerifiedHeightMachine.lean`](TopologicalFLM/VerifiedHeightMachine.lean), [`VerifiedSingularAlgebra.lean`](TopologicalFLM/VerifiedSingularAlgebra.lean) |
| Theorem 30 | `Sign.shattering_bound` | [`PairShattering.lean`](TopologicalFLM/PairShattering.lean) |
| Corollary 32 | `Box.chromatic_bound` | [`Graphs.lean`](TopologicalFLM/Graphs.lean) |
| Introduction, clique-hardness transfer | `Box.polyTimeReducible_powerCliqueGap_box`, `Box.npHard_powerBoxGaps_of_powerCliqueGap` | [`CliqueHardness.lean`](TopologicalFLM/CliqueHardness.lean) |
| Theorem 36 | `Ball.equilateral_and_lone` | [`Equilateral.lean`](TopologicalFLM/Equilateral.lean) |
| Corollary 37, Vietoris–Rips complexes of spheres | `Rips.whole_sphere` | [`Rips.lean`](TopologicalFLM/Rips.lean) |
| Kabatiansky–Levenshtein bound [44] (cited) | `TopComb.Rips.kabatiansky_levenshtein` | [`SphericalCodes/KabatianskyLevenshtein.lean`](../../lib/TopComb/SphericalCodes/KabatianskyLevenshtein.lean) |

**Not formalized.** Zuckerman's NP-hardness theorem for approximating the clique number within
`n^{1−ε}` is the source hardness used in the introduction. The transfer theorem takes the
corresponding clique-gap hardness as a hypothesis. The running times of earlier algorithms
are cited, and the elementary remark on the number of simplices is left unstated.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `Z/2`-index and coindex | `TopComb.IndexLE`, `TopComb.index`, `TopComb.CoindexGE` | [`Index/Basic.lean`](../../lib/TopComb/Index/Basic.lean), [`Index/Sphere.lean`](../../lib/TopComb/Index/Sphere.lean) |
| vertices and facets of a CW complex | `TopComb.CW.Vertex`, `TopComb.CW.Facet` | [`CW/Cells.lean`](../../lib/TopComb/CW/Cells.lean) |
| strong regularity, cells permuted by `τ` | `CW.StrongRegular`, `CW.PermutesCells` | [`Cells.lean`](TopologicalFLM/Cells.lean) |
| truncated targets | `TopComb.Truncated.IsType` | [`Homotopy/TruncatedAux.lean`](../../lib/TopComb/Homotopy/TruncatedAux.lean) |
| vertex estimate | `Postnikov.Estimates` | [`Detection.lean`](TopologicalFLM/Detection.lean) |

**Conventions.** [`RESULTS.md`](RESULTS.md) states the conventions of these definitions: the
index, finite simplicial complexes and triangulations, truncated targets, the vertex estimate,
universes and indexing.

## Differences from the paper

[`RESULTS.md`](RESULTS.md) records the differences row by row. The main ones are the following.

**Theorem 7 and the vertex estimates of Section 4.** The paper states them with a constant
`C_r = 2^{O(r²)}`, defined from the `ε_r` of Lemma 21. Lemma 21 is proved here with a different
`ε_r`, and `Postnikov.Estimates` uses the explicit constant
`C_r = 2(r+2)(r+1)(2^{r+3}(r+2)!)²`, which is `2^{O(r log r)}` (`Postnikov.constant_eq`,
`Postnikov.constant_bound`).

**Theorem 36.** The Lean `d` is the paper's `d − 1`: `Ball.equilateral_and_lone` and
`Ball.equilateral_set` are stated for a space of dimension `d + 1`, so that, for example, the
printed bound `(d−1)/(4 log²(2N))` reads `d/(4 log²(2N))`.

**The hardness remark.** The Lean statements use promise problems on encoded graphs with an
integer threshold. The input clique threshold is `k ≥ 2` and the output threshold is
`k − 1`. For every `0 ≤ γ < β`, the transfer gives the `n^γ` gap for both box-complex
invariants from the `n^β` clique gap on graphs of sufficiently large order. Graph order
counts distinct declared vertices. The certified machine copies the graph and subtracts one
from the binary threshold.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Linear dependence on `d_∞` for every partial sign matrix | `Sign.vc_bound` | [`VCBound.lean`](TopologicalFLM/VCBound.lean) |
| Same-sign and opposite-sign contacts in Corollary 34 | `signed_contacts` | [`Contacts.lean`](TopologicalFLM/Contacts.lean) |
| de Rham's theorem | `TopComb.Geometry.DeRham.integration_bijective` | [`Cohomology/DeRham/Theorem.lean`](../../lib/TopComb/Cohomology/DeRham/Theorem.lean) |
| de Rham's theorem is compatible with products | `TopComb.Geometry.deRhamToSingular_wedge` | [`Cohomology/DeRham/SingularComparison.lean`](../../lib/TopComb/Cohomology/DeRham/SingularComparison.lean) |

Some statements are stronger than the paper's; see "Beyond the paper" in
[`RESULTS.md`](RESULTS.md).

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* the general part of the formalization, in the shared library `TopComb` (namespace `TopComb`): the
  Z/2-index and Borsuk–Ulam, double covers, flag and box complexes, Vietoris–Rips complexes of
  spheres, CW and simplicial basics, singular and mod-2 cohomology with the characteristic class
  of a double cover, Steenrod squares, de Rham's theorem, truncated types and Postnikov sections;
  the cohomology of projective spaces, Grassmannians, flag manifolds and the classical groups,
  covering spaces and Dold's theorem for finite groups, Morse theory and spherical codes;
* two PaperLib files vendored in the library under `lib/Vendor/PaperLib`, one theorem extracted
  from PaperLib's Sauer–Shelah file (`TopologicalFLM/SauerShelah.lean`), and library modules that
  adapt Tau Ceti proofs; see [NOTICE](NOTICE);
* the vendored [CSLib](../../lib/Vendor/Cslib/NOTICE) and
  [CSLib Frontier](../../lib/Vendor/CslibFrontier/NOTICE) modules for the graph encoding,
  polynomial-time computations, and promise problems.

An earlier release of this formalization that does not use the library is commit `0a85d7b` of
[Florian-Fr/Lean](https://github.com/Florian-Fr/Lean).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
[`Examples.lean`](Examples.lean) (small computational examples). `../../lib/scripts/verify.sh`
does the same for the library, whose `Audit/` files hold the guards of the results proved there.
After the build, `scripts/check-export.sh` independently checks the listed endpoints
([`endpoints.txt`](endpoints.txt), including the library results) with Nanoda. The axiom audit
does not discharge hypotheses in a theorem's signature; run `#check` on a name to see its exact
hypotheses.

## Layout

```
TopologicalFLM/          the paper's results: the FLM inequality and everything built on it,
                         the numbered theorems and corollaries, and the vertex bounds
TopologicalFLM.lean      root module (imports only) of the Lake package topologicalFLM
RESULTS.md               result map
Audit.lean               statements and axiom checks
Examples.lean            small computational examples
endpoints.txt            endpoints for the Nanoda check
scripts/verify.sh        verification of this package
scripts/check-export.sh  independent check of the endpoints with Nanoda
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). See [`NOTICE`](NOTICE) for copied or
adapted upstream code. The Lean code was written by AI coding agents under the direction of
Florian Frick. Its correctness is checked by machine (build, axiom audit, kernel replay); the
correspondence of the Lean statements with the paper is described above.

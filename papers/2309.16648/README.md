# Hausdorff vs Gromov–Hausdorff distances

> H. Adams, F. Frick, S. Majhi, N. McBride, *Hausdorff vs Gromov–Hausdorff distances*,
> [arXiv:2309.16648](https://arxiv.org/abs/2309.16648).

The formalization follows version 5 of the paper
([arXiv:2309.16648v5](https://arxiv.org/abs/2309.16648v5)). It covers the results on the circle
and on the ratio of the two distances: Theorem 2 with its equality case, Theorem 5 and Remark 8.1,
together with Lemmas 2.1, 2.5, 4.1, 4.3, 4.4 and Remark 4.2. The results on Riemannian manifolds
(Theorems 1, 3 and 4 and the statements they use) are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`HausdorffGH`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2(a), the circle | `theorem_2_a`, `theorem_2_a_toReal` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Theorem 2(b), two subsets of the circle | `theorem_2_b`, `theorem_2_b_toReal` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Theorem 2, equality for dense subsets | `theorem_2_a_eq`, `theorem_2_a_eq_toReal` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Theorem 5 | `theorem_5`, `theorem_5_ghDist` | [`Ratio.lean`](HausdorffGH/Ratio.lean) |
| Lemma 2.1, ambient Čech complexes | `lemma_2_1` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Lemma 2.5 | `lemma_2_5` | [`Manifold.lean`](HausdorffGH/Manifold.lean) |
| Lemma 4.1, Vietoris–Rips complexes | `lemma_4_1` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Remark 4.2 | `remark_4_2` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Lemma 4.3, Hausdorff distance | `lemma_4_3` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Lemma 4.4, Čech–Rips equivalence | `lemma_4_4` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Remark 8.1, convex hulls | `remark_8_1_hausdorffEDist_eq`, `remark_8_1`, `remark_8_1_correspondenceEGHDist` | [`Ratio.lean`](HausdorffGH/Ratio.lean) |

**Not formalized:** Theorems 1, 3 and 4, Definition 2.2, Corollary 2.4, Lemmas 7.3 and 7.4 and
Example 7.5, because they need the convexity radius of a Riemannian manifold, the filling radius or
Dekster's extension of Jung's theorem, which no Lean library provides; Definition 7.2 (the function
`α(n, κ)`), which is used only by Theorem 4 and Lemmas 7.3 and 7.4; Remark 5.2 and Corollary 5.3,
which are consequences of Theorem 1 (b); the cited Lemma 2.3 (nerve lemma), Theorem 5.1 (Hausmann's
theorem) and Theorem 7.1 (extended Jung theorem), because the proofs here use the homological nerve
theorem instead and do not use Theorems 5.1 and 7.1; Questions 1–9, which are open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Gromov–Hausdorff distance `d_GH` | `Metric.correspondenceEGHDist` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| Hausdorff distance `d_H` | `Metric.hausdorffEDist`, `Metric.hausdorffDist` | [`Mathlib/Topology/MetricSpace/HausdorffDistance.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean) |
| ambient Čech complex `Č(A; r)` | `AbstractSimplicialComplex.cechComplex` | [`PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| Vietoris–Rips complex `VR(X; r)` | `AbstractSimplicialComplex.vietorisRipsComplex` | [`PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| circle `S¹` of circumference `2π` | `S¹` (notation for `AddCircle (2 * π)`) | [`Circle.lean`](HausdorffGH/Circle.lean) |
| the sets `X ⊆ Z` and the isometry `f` of the proof of Theorem 5 | `ratioX`, `ratioZ`, `ratioPoint`, `(ratioShiftEquiv m).symm` | [`Ratio.lean`](HausdorffGH/Ratio.lean) |

**Distances.** `d_GH(X, Y)` is the correspondence formulation `½ inf_C dis(C)` of the paper
(`correspondenceEGHDist`, vendored from PaperLib), defined for all pseudometric spaces with values
in `[0, ∞]`; on nonempty compact spaces it agrees with Mathlib's `GromovHausdorff.ghDist`. The
Hausdorff distance is Mathlib's `hausdorffEDist`, also with values in `[0, ∞]`; `d_H(X, S¹)` is
`hausdorffEDist X Set.univ`. Subsets are used as subtypes with the restricted metric.

**Complexes.** Čech complexes are ambient: a finite set `σ ⊆ A` is a face of `Č(A; r)` when the
open balls of radius `r` in the ambient space around the points of `σ` have a common point. A face
of `VR(X; r)` is a finite set of diameter less than `r`. Both are abstract simplicial complexes
with their geometric realizations, and the lemmas on interleavings carry a `DecidableEq`
instance on the vertex type, which every type has classically.

**The circle.** `S¹` is `AddCircle (2 * π)` with its quotient metric, which is the geodesic metric
of the circle of circumference `2π`.

**Manifolds.** A connected closed `n`-manifold is a connected compact Hausdorff space with a
charted-space structure modelled on a real normed space of dimension `n`, so without boundary.

## Differences from the paper

**Theorem 2.** The paper states (a) and (b) for all subsets of `S¹`, with real distances.
`theorem_2_a` and `theorem_2_b` state them for all subsets, including the empty set, with values
in `[0, ∞]` and subtraction truncated at `0`; a negative right-hand side of the printed inequality
becomes `0`, and then the statement says nothing. This convention is confirmed by the author.
`theorem_2_a_toReal` and `theorem_2_b_toReal` are the printed real inequalities for nonempty
sets. The equality `d_GH(X, S¹) = d_H(X, S¹)` stated after Theorem 2 under
`d_GH(X, S¹) < π/6` is `theorem_2_a_eq`, and `theorem_2_a_eq_toReal` for nonempty `X`.

**Theorem 5.** The paper states the existence of a compact metric space `Z` and a subset `X ⊆ Z`.
`theorem_5` gives, as the paper's proof constructs them, finite sets `X ⊆ Z` in a Euclidean space
with `X` nonempty and `d_GH(X, Z) < ε · d_H(X, Z)`. `theorem_5_ghDist` gives a compact metric
space `Z` and a nonempty compact subset `X` with Mathlib's real-valued Gromov–Hausdorff distance.

**Lemma 2.5.** The paper states it for homology with `ℤ/2` coefficients, which it uses
throughout. `lemma_2_5` holds for every coefficient module `N` over a ring, `ℤ/2` included.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| `H_k` of a proper open subset vanishes for `k ≥ n` | `TopComb.isZero_singularHomology_opens_of_ne_univ` | [`Manifold/OpenSubset.lean`](../../lib/TopComb/Manifold/OpenSubset.lean) |
| Lemma 2.1 for pseudometric spaces | `TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt` | [`GromovHausdorff/CechInterleaving.lean`](../../lib/TopComb/GromovHausdorff/CechInterleaving.lean) |
| `d_GH ≤ d_H` for isometric embeddings | `TopComb.correspondenceEGHDist_le_hausdorffEDist_range` | [`GromovHausdorff/Hausdorff.lean`](../../lib/TopComb/GromovHausdorff/Hausdorff.lean) |
| `d_H(conv X, conv Y) ≤ d_H(X, Y)` in normed spaces | `TopComb.hausdorffEDist_convexHull_le` | [`GromovHausdorff/ConvexHull.lean`](../../lib/TopComb/GromovHausdorff/ConvexHull.lean) |
| `VR(X; r) = Č(X; r/2)` on circles of any circumference | `TopComb.AddCircle.vietorisRipsComplex_eq_cechComplex` | [`Circle/Arcs.lean`](../../lib/TopComb/Circle/Arcs.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/GromovHausdorff/` (`Hausdorff.lean`, `ConvexHull.lean`, `CechInterleaving.lean`):
  `d_GH ≤ d_H`, Hausdorff distance of convex hulls, and the Čech interleaving of Lemma 2.1;
* `TopComb/Manifold/OpenSubset.lean`: vanishing homology of proper open subsets of manifolds,
  from TauCeti's `TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent`;
* `TopComb/Circle/` (`Arcs.lean`, `Homology.lean`): arcs, contractible intersections of balls, and
  `H₁` of the circle and of its proper open subsets, from TauCeti's
  `Circle.singularHomologyOneIso`;
* vendored code: `PaperLib.Topology.MetricSpace.Correspondence` and
  `PaperLib.AlgebraicTopology.SimplicialComplex.{MetricComplex,NerveTheorem}` in `lib/Vendor/`,
  with the Vietoris–Rips interleavings of Lemmas 4.1 and 4.3, contiguity in singular homology
  and the natural homological nerve theorem for good open covers, copied verbatim from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library's audit
[`Audit/GromovHausdorff.lean`](../../lib/Audit/GromovHausdorff.lean) and replays the six library
modules listed under "Dependencies" and the ten vendored PaperLib modules they import, one
module per process ([`KernelReplay.lean`](KernelReplay.lean)).

## Layout

```
HausdorffGH.lean                  root module; to use the package, import HausdorffGH
HausdorffGH/Ratio.lean            Theorem 5, Remark 8.1
HausdorffGH/Circle.lean           Lemma 4.4, Theorem 2
HausdorffGH/Interleaving.lean     Lemmas 2.1, 4.1, 4.3, Remark 4.2
HausdorffGH/Manifold.lean         Lemma 2.5
Audit.lean                        statements and axiom checks
KernelReplay.lean                 kernel replay of one module, used by scripts/verify.sh
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). For the provenance of the vendored
PaperLib modules see [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE). The
Lean code was written by AI coding agents under the direction of Florian Frick. Its correctness
is checked by machine (build, axiom audit, kernel replay); the correspondence of the Lean
statements with the paper is described above.

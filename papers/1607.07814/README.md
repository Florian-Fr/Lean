# Minkowski complexes and convex threshold dimension

> F. Frick, R. Sanyal, *Minkowski complexes and convex threshold dimension*,
> [arXiv:1607.07814](https://arxiv.org/abs/1607.07814).

All seven numbered results of the paper are formalized: Theorems 1 and 3, Propositions 2 and 7,
Corollary 4 and Lemmas 5 and 6. The package also characterizes the complexes of convex threshold
dimension zero and one.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`Minkowski`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, lattice points and Euler characteristics | `cme_eq_latticePolytope` | [`Euler.lean`](Minkowski/Euler.lean) |
| Proposition 2, coordinate-box realizations of finite complexes | `exists_box_realization` | [`Boxes.lean`](Minkowski/Boxes.lean) |
| Theorem 3, dimension growth under joins | `ctd_join_of_induced`, `ctd_join` | [`Join.lean`](Minkowski/Join.lean) |
| Corollary 4, unbounded convex threshold dimension | `ctd_unbounded` | [`Unbounded.lean`](Minkowski/Unbounded.lean) |
| Lemma 5, face sums on a line | `same_side` | [`Projection.lean`](Minkowski/Projection.lean) |
| Lemma 6, projection to lower dimension | `ctd_lt` | [`Projection.lean`](Minkowski/Projection.lean) |
| Proposition 7, finite and contractible realizations | `exists_finite_realization`, `exists_contractible_realization` | [`Discrete.lean`](Minkowski/Discrete.lean) |

**Not formalized:** Nothing; every numbered result is formalized.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| simplicial complex | `IsLowerSet` | [`Defs.lean`](Minkowski/Defs.lean) |
| Minkowski complex `Δ(P; μ)` | `mcx` | [`Defs.lean`](Minkowski/Defs.lean) |
| summands of a realization | `Admissible` | [`Defs.lean`](Minkowski/Defs.lean) |
| realization in dimension `d` | `RealizableIn` | [`Defs.lean`](Minkowski/Defs.lean) |
| convex threshold dimension | `ctd` | [`Defs.lean`](Minkowski/Defs.lean) |
| join of complexes | `join` | [`Defs.lean`](Minkowski/Defs.lean) |

**Simplicial complexes.** A simplicial complex is a down-closed family of finite subsets of the
vertex type (`IsLowerSet`). The void complex `∅` and the complex `{∅}` consisting only of the
empty face are different complexes.

**Minkowski complexes.** `mcx P μ`, for a finite family `P` of sets containing zero, has as faces
the subfamilies whose Minkowski sum avoids `μ`. The empty subfamily sums to the singleton origin.

**Convex threshold dimension.** The paper realizes complexes by convex bodies containing the
origin, and replaces them by polytopes where convenient. The summands of a realization are compact
convex sets containing the origin (`Admissible`), possibly with empty interior, and `ctd Δ` is the
least dimension of a realization by such summands. The convex threshold dimension is the same
under either reading: `RealizableIn.with_interior` thickens every realization, in the same
dimension, so that the origin is interior to every summand.

## Differences from the paper

**Theorem 3.** The paper states that if `Γ` contains one of the graphs of Figure 1 (two disjoint
edges, the path with four vertices, the four-cycle) as an induced subgraph, then
`ctd(Δ ∗ Γ) ≥ ctd(Δ) + 1` for every simplicial complex `Δ`. `ctd_join_of_induced` states this
with the three graphs as induced subgraphs of the 1-skeleton of `Γ`. `ctd_join` assumes only what
each of the three induced graphs provides: edges `{a,b}` and `{c,e}` of `Γ` on four distinct
vertices, with `{a,c}` and `{b,e}` not in `Γ`. Both assume `∅ ∈ Δ`, as the paper implicitly
does. For the void complex,
which has convex threshold dimension zero and whose join with any complex is again void, the
dimension does not grow (`void_join_counterexample`). This convention is confirmed by the author.

**Proposition 7.** The paper states that every simplicial complex `Δ` is a Minkowski complex
`Δ(X; μ)` of discrete sets `X₁, …, X_n` in `ℝ` containing the origin. `exists_finite_realization`
gives finite sets, which are discrete, so it includes the printed statement.

**Threshold complexes.** The paper says that `ctd Δ = 1` exactly when `Δ` is a threshold complex,
with weights `0 ≤ λᵢ ≤ μ`. `ctd_eq_one_iff_nonnegative_threshold` and `ctd_eq_one_iff_threshold`
([`Threshold.lean`](Minkowski/Threshold.lean)) take the threshold `μ` positive, as the paper
implicitly does. With `μ = 0` all weights are `0`, no set has weight below `0`, and the complex is
void; the void complex has `ctd = 0` (`ctd_eq_zero_iff`). This convention is confirmed by the
author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 1 for finite families with finitely many lattice points | `cme_eq_of_finite` | [`Euler.lean`](Minkowski/Euler.lean) |
| Only the void complex has dimension zero | `ctd_eq_zero_iff` | [`Unbounded.lean`](Minkowski/Unbounded.lean) |
| Positive vertex weights in the dimension-one characterization | `RealizableIn.positive_threshold_weights` | [`Threshold.lean`](Minkowski/Threshold.lean) |

`cme_eq_of_finite` is the identity of Theorem 1 for any finite family whose summands contain zero
and whose total sum has finitely many lattice points.

## Dependencies

This package requires Mathlib directly, with Lean `v4.36.0` and Mathlib at revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the revision pinned in [`lib/`](../../lib/README.md).
It uses:

* Mathlib only, not the shared library; it shares the repository's package directory
  `../../.lake/packages`.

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
Minkowski.lean               root module; to use the package, import Minkowski
Minkowski/Defs.lean          Minkowski complexes, admissible summands, ctd
Minkowski/ConvexBodies.lean  thickening a realization so the origin is interior
Minkowski/Euler.lean         Theorem 1: the alternating lattice count
Minkowski/Boxes.lean         Proposition 2: box realizations
Minkowski/Join.lean          Theorem 3: forbidden induced subgraphs and joins
Minkowski/Unbounded.lean     Corollary 4, dimension zero, joins with the void complex
Minkowski/Projection.lean    Lemmas 5 and 6: lines and dimension reduction
Minkowski/Discrete.lean      Proposition 7: finite and contractible realizations
Minkowski/Threshold.lean     dimension one and threshold complexes
Audit.lean                   statements and axiom checks
scripts/verify.sh            verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.

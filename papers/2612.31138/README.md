# Partitions of mass assignments with hypercubes

> E. Mighdoll, P. Soberón, *Partitions of mass assignments with hypercubes*,
> [arXiv:2612.31138](https://arxiv.org/abs/2612.31138).

The formalization covers all numbered results of the paper: Theorem 1 (for `d + 1` mass assignments
on the `k`-dimensional subspaces of `ℝ^d` there are a subspace `L` that contains a prescribed
`(k − 1)`-dimensional subspace and a hypercube of `L` that halves all masses), Theorem 2 (Chan,
Chen, Frick, Hull), Definition 1 and Lemma 1, and the version of Theorem 1 for balls from the last
section. The printed Lemma 1 is false: `lemma_1_invariance_needed` and `lemma_1_index_sharp` are
counterexamples to it. `lemma_1` is stated with an additional hypothesis and a shifted index, and it
is what the proof of Theorem 1 needs, see "Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`HypercubeHalving`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 | `theorem_1`, `theorem_1_halfspace` | [`Main.lean`](HypercubeHalving/Main.lean) |
| Theorem 2 (Chan, Chen, Frick, Hull, cited) | `theorem_2` | [`NorthFacing.lean`](HypercubeHalving/NorthFacing.lean) |
| Lemma 1 | `lemma_1`, `lemma_1_succ` | [`NorthFacing.lean`](HypercubeHalving/NorthFacing.lean) |
| Lemma 1, the two changes | `lemma_1_invariance_needed`, `lemma_1_index_sharp` | [`Examples.lean`](HypercubeHalving/Examples.lean) |
| Section 4, balls | `remark_balls` | [`Balls.lean`](HypercubeHalving/Balls.lean) |

**Not formalized:** the theorems quoted in the introduction (Stone and Tukey, Schnider and Soberón,
Schnider, Lessure and Soberón), which the proofs do not use; the last one is the case of balls with
prescribed directions above. The remark of Section 4 that further conditions can be imposed by the
vectors `q_k, …, q_d` has no precise statement.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Stiefel manifold `V_k(ℝ^d)` | `Stiefel`, `TopComb.Z2.Stiefel` | [`Index/Spaces.lean`](../../lib/TopComb/Index/Spaces.lean) |
| action of `(ℤ_2)^k` on `V_k(ℝ^d)` | `TopComb.Z2.Stiefel.negAt` | [`Index/Products/Stiefel.lean`](../../lib/TopComb/Index/Products/Stiefel.lean) |
| `R_{d,k} = ℝ^{d−k} × ⋯ × ℝ^{d−1}` | `∀ i : Fin k, Fin (d - k + i) → ℝ` | in the statement of `theorem_2` |
| right action of `O(k)` on `V_k(ℝ^d)` | `rotate` | [`Defs.lean`](HypercubeHalving/Defs.lean) |
| coordinates `ℝ^k → L` of a frame of `L` | `frameMap` | [`Defs.lean`](HypercubeHalving/Defs.lean) |
| mass: hyperplanes are null sets | `TopComb.MassPartition.NullHyperplanes` | [`MassPartition/HalfSpace.lean`](../../lib/TopComb/MassPartition/HalfSpace.lean) |
| mass assignment | `MassAssignment` | [`Defs.lean`](HypercubeHalving/Defs.lean) |
| mass `μ^L` of a subspace | `MassAssignment.onSubspace` | [`Defs.lean`](HypercubeHalving/Defs.lean) |
| hypercube in `L` | `IsHypercube` | [`Defs.lean`](HypercubeHalving/Defs.lean) |
| degenerate hypercube in `L` | `IsDegenerateHypercube` | [`Defs.lean`](HypercubeHalving/Defs.lean) |
| closed half-space of `L` | `IsClosedHalfspace` | [`Defs.lean`](HypercubeHalving/Defs.lean) |
| north direction `N` | `north` | [`NorthFacing.lean`](HypercubeHalving/NorthFacing.lean) |
| north-facing frames `N_{d+1}` (Definition 1) | `northFacing` | [`NorthFacing.lean`](HypercubeHalving/NorthFacing.lean) |
| change of the sign of one vector of a north-facing frame | `negAt` | [`NorthFacing.lean`](HypercubeHalving/NorthFacing.lean) |

**Masses.** The paper calls a finite smooth measure a mass. In Lean a mass is a finite Borel measure
for which every affine hyperplane is a null set. Measures that are absolutely continuous with
respect to Lebesgue measure have this property, so the statements contain those of the paper. In
`remark_balls` the measures are absolutely continuous, so that spheres are null sets. The space of
finite measures on `ℝ^k` is Mathlib's `FiniteMeasure` with the weak topology.

**The mass of a subspace.** `μ.onSubspace L` is a measure on `ℝ^d`, the image of `μ v` under the
isometry `ℝ^k → L` of an orthonormal basis `v` of `L`. By the equivariance of `μ` it does not depend
on `v` (`MassAssignment.onSubspace_range`).

**Hypercubes.** A hypercube of `L` is the set of all `x ∈ L` with `|⟪b_i, x − c⟫| ≤ r` for all `i`,
for an orthonormal basis `b` of `L`, a point `c ∈ L` and `r > 0`. A degenerate hypercube is an
intersection of finitely many closed half-spaces of `L` with pairwise orthogonal normal vectors, as
in the paper.

## Differences from the paper

**Theorem 1.** The printed condition on a mass assignment reads `μ(v · U)(A) = μ(v)(U⁻¹ A)`. For the
right action `v · U` the coordinates in the basis `v · U` are the images of those in the basis `v`
under `U⁻¹`, and the structure `MassAssignment` has the condition `μ(v · U)(A) = μ(v)(U A)`, for
which `μ^L` is defined. The printed condition, for all `v`, `U` and `A`, implies this one
(`apply_rotate_of_inv`), so the theorem covers both readings. `theorem_1_halfspace` gives more than
the printed statement: the set is a hypercube with edges of positive length or a closed half-space
of `L`. The formal proof determines the size of the cube by a perturbed equation followed by a
limit, in place of the midpoint of the interval of halving sizes; this argument does not use
connected supports. The printed proof lists `q_0, …, q_{k−1}` as a basis of `L'`, which has
dimension `k − 1`; the formal proof uses a basis with `k − 1` vectors.

**Theorem 2.** The printed group is `(ℤ_2)^{d+1}`; the formalization uses the group `(ℤ_2)^k` that
acts on `V_k(ℝ^d)` and `R_{d,k}`. The factors of `R_{d,k}` are numbered from `0`.

**Lemma 1.** The printed statement is false, and the package proves this with two counterexamples.
The printed statement assumes that `f` is odd in `v₀` and concludes that
`q_i ∈ span {p_d, p₀, …, p_i}`. In `lemma_1` the map `f` is also invariant under the signs of
`v₁, …, v_d`, and the conclusion is `q_i ∈ span {p_d, p₀, …, p_{i+1}}`. Without the invariance the
statement does not hold for `d ≥ 1`: the map `(det, …, det)` is odd in `v₀` and has no zero
(`lemma_1_invariance_needed`). With the printed index it does not hold for `d ≥ 2`, also for
invariant maps (`lemma_1_index_sharp`): for `q₀ = (1, 0, …, 0)` the map
`(⟪v₀, N⟫, ⟪v₀, q₀⟫, 0, …, 0)` has no zero with `q₀ ∈ span {p_d, p₀}`. The index comes from the
number of conditions: `v_i` can satisfy `i` of them, one of which is `⟪v_i, N⟫ = 0`. Only the vector
`q₀` is concerned: under the hypotheses of `lemma_1` there is a zero with
`q_i ∈ span {p_d, p₀, …, p_i}` for all `1 ≤ i ≤ d` (`lemma_1_succ`). Theorem 1 uses the lemma for an
invariant map and `k − 1` vectors that span `L'`, and for these `lemma_1` gives what is needed.

**Section 4, balls.** The conclusion of `remark_balls` is a closed ball of `L` of positive radius or
a closed half-space of `L` with half of each mass. The quotation in the introduction has only
spheres; for `d = k = 1` and two centred Gaussian measures with different variances no bounded
interval halves both, so the half-spaces are needed. The mass assignments are absolutely continuous.
Section 4 states more generally that the results hold for sets that are symmetric with respect to
`k` pairwise orthogonal hyperplanes. This is covered by `exists_halving_gauge` for the sublevel sets
of a function `N` that is invariant under the signs of the coordinates, if the functions
`gaugeFun N` are continuous and have null level sets; its conclusion is a sublevel set of
`x ↦ N (s x − t e₀)` or a half-space, or that all masses for the frame are zero.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Halving by sublevel sets of a symmetric gauge | `exists_halving_gauge` | [`Gauges.lean`](HypercubeHalving/Gauges.lean) |
| Printed form of the equivariance | `apply_rotate_of_inv` | [`Equivariance.lean`](HypercubeHalving/Equivariance.lean) |
| Borsuk–Ulam for frames with linear conditions | `TopComb.Products.exists_zero_stiefel_orthogonal` | [`Index/Products/StiefelConstrained.lean`](../../lib/TopComb/Index/Products/StiefelConstrained.lean) |
| One more function from a monotone parameter | `TopComb.MassPartition.exists_common_level` | [`MassPartition/CommonLevel.lean`](../../lib/TopComb/MassPartition/CommonLevel.lean) |
| Continuity of masses of moving sets | `TopComb.MassPartition.continuous_signedMass` | [`MassPartition/WeakContinuity.lean`](../../lib/TopComb/MassPartition/WeakContinuity.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Index/Products/Stiefel.lean` and `StiefelExtension.lean`: the theorem of Chan, Chen,
  Frick and Hull (`exists_zero_stiefel_le`) and the equivariant Tietze extension on Stiefel
  manifolds;
* `TopComb/Index/Products/StiefelConstrained.lean`: the same theorem for the vectors in any order
  and for frames with linear conditions (`exists_zero_stiefel_perm`,
  `exists_zero_stiefel_orthogonal`);
* `TopComb/MassPartition/HalfSpace.lean`: measures for which hyperplanes are null sets;
* `TopComb/MassPartition/WeakContinuity.lean` and `CommonLevel.lean`: continuity of masses for the
  weak topology, and common levels of `n + 1` functions.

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
HypercubeHalving/Defs.lean           frames, mass assignments, hypercubes
HypercubeHalving/Equivariance.lean   the two forms of the equivariance
HypercubeHalving/NorthFacing.lean    Theorem 2, Definition 1, Lemma 1
HypercubeHalving/Examples.lean       two examples for Lemma 1
HypercubeHalving/Lowering.lean       from frames of ℝ^{d+1} to frames of ℝ^d
HypercubeHalving/Levels.lean         a level that halves d + 1 mass assignments
HypercubeHalving/Gauges.lean         sublevel sets of symmetric gauges
HypercubeHalving/CubeFunctions.lean  the gauge of cubes
HypercubeHalving/Main.lean           Theorem 1
HypercubeHalving/Balls.lean          the version for balls
Audit.lean                           statements and axiom checks
scripts/verify.sh                    verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.

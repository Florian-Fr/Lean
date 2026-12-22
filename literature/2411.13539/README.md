# When the Gromov–Hausdorff distance between finite-dimensional space and its subset is finite?

I. N. Mikhailov, A. A. Tuzhilin, *When the Gromov–Hausdorff distance between finite-dimensional
space and its subset is finite?*, arXiv preprint (v1, 20 November 2024).

Source: arXiv:2411.13539 — https://arxiv.org/abs/2411.13539

Formalized in this collection; the authors of the paper were not involved.

A subset of Euclidean space is at finite Gromov–Hausdorff distance from the space exactly when the
radii of the balls missing it are bounded; in infinite dimensions this fails. Theorem 3.1 in ℝⁿ,
Example 3.1 and the infinite-dimensional phenomenon of Remark 3.1 on real ℓ².

Formalization: Paper package 2607.18447 (NormedGH), via Corollary 3.5 of arXiv:2607.18447; the
conclusion of Theorem 3.1 is credited to the paper, the proof is by another route.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `NormedGH.mikhailov_tuzhilin_theorem_3_1` | proved | For A ⊆ ℝⁿ (nonempty, as printed; the hypothesis is not used): the Gromov–Hausdorff distance between ℝⁿ and A is finite iff the supremum of the radii of balls in ℝⁿ ∖ A is finite. |
| Example 3.1 | `NormedGH.mikhailov_tuzhilin_example_3_1` | proved | ℓ² is isometric to its hyperplane A = {x₀ = 0}, and for every ε > 0 some point of ℓ² is at distance more than ε from A, so A is not an ε-net (stated slightly more strongly than printed). |
| Remark 3.1 (finite dimension is essential) | `NormedGH.shift_range_unbounded_holes` | proved | For the same hyperplane of ℓ² the Gromov–Hausdorff distance to ℓ² is 0 while the empty balls have unbounded radii. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NormedGH.mikhailov_tuzhilin_theorem_3_1` | [Lean file](../../papers/2607.18447/NormedGH/Holes.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.mikhailov_tuzhilin_example_3_1` | [Lean file](../../papers/2607.18447/NormedGH/Holes.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.shift_range_unbounded_holes` | [Lean file](../../papers/2607.18447/NormedGH/Holes.lean) | [Audit](../../papers/2607.18447/Audit.lean) |

## Differences from the paper

The hole radius is the supremum of radii r > 0 of open balls missing A; the paper uses closed balls
and allows r = 0. The two suprema are equal, and they agree on finiteness in every case.

The Gromov–Hausdorff distance is the correspondence form (half the infimum of distortions, with
values in [0, ∞]); the paper uses metric realizations and identifies the two by its Claim 2.1 for
arbitrary metric spaces. The library proves the identification only for nonempty compact spaces.

The Lean equivalence also holds for empty A (both sides infinite).

The same file states the equivalence for every finite-dimensional real normed space
(NormedGH.finite_gh_iff_bounded_holes). That generality is Corollary 3.5 of arXiv:2607.18447; the
paper poses it as an open question. Only the Euclidean case is credited to this paper.


## Not formalized

- The remaining remarks of §3 and the questions of the introduction are not formalized.

## Sources consulted

- https://arxiv.org/abs/2411.13539v1 (TeX and PDF: Theorem 3.1, p. 4; Example 3.1 and Remark 3.1, p.
  6; §2 for closed balls and Claim 2.1; read on 2026-12-21)

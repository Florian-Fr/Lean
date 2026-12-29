# Helly numbers of Algebraic Subsets of ℝ^d

Jesús A. De Loera, Reuben N. La Haye, Deborah Oliveros, Edgardo Roldán-Pensado, *Helly numbers of
Algebraic Subsets of ℝ^d*, arXiv (2015).

Source: arXiv:1508.02380 — https://arxiv.org/abs/1508.02380

Formalized in this collection; the authors of the paper were not involved.

The S-Helly number of a set S in ℝ^d is the least h such that finitely many convex sets have a
common point in S if every h of them do. The paper bounds it for dense sets in the plane, for the
integer points outside a sublattice of the plane, for modules over a dense group of real numbers,
and for the integer points outside finitely many translated sublattices. A general criterion gives
colorful versions. Theorems 1.1 to 1.4 with the sharpness in Theorems 1.1 and 1.2, the bound for
dimension one, Theorem 5.3 and Corollary 5.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 1, dimension one | `TopComb.AlgebraicHelly.line` | proved | The S-Helly number of every subset S of the real line is at most 2. |
| Theorem 1.1 | `TopComb.AlgebraicHelly.dense_plane` | proved | The S-Helly number of a dense subset S of the plane is at most 4. |
| Theorem 1.1, sharpness | `TopComb.AlgebraicHelly.dense_sharp` | proved | There is a dense subset of the plane for which the bound 3 does not hold. The example is the plane without the origin. |
| Theorem 1.2 | `TopComb.AlgebraicHelly.planar_grid` | proved | The Helly number of the integer points of the plane outside a sublattice is at most 6. The formal statement holds for every set of removed points that is closed under x − y + z, so also for translates of sublattices. |
| Theorem 1.2, sharpness | `TopComb.AlgebraicHelly.grid_sharp` | proved | There is a proper sublattice of ℤ² for which the bound 5 does not hold. The example is 2ℤ². |
| Theorem 1.3 | `TopComb.AlgebraicHelly.dense_module` | proved | Let G be a dense subgroup of ℝ and S a subgroup of a space of dimension d ≥ 1 that spans the space and is closed under multiplication by elements of G. Then the S-Helly number is at most 2d. |
| Theorem 1.4 | `TopComb.AlgebraicHelly.sublattices` | proved | The Helly number of the integer points of ℝ^d outside k translated sublattices is at most C_k · 2^d. Here C_k is the largest number of vertices of a complete graph whose edges are covered by k triangle-free graphs. |
| Theorem 5.3 | `TopComb.AlgebraicHelly.colorful` | proved | A monotone and orderable property of convex sets with a positive Helly bound h is h-colorable. |
| Corollary 5.4, discrete sets | `TopComb.AlgebraicHelly.discrete_color` | proved | The property to contain at least k ≥ 1 points of a discrete set is h-colorable for every positive Helly bound h. |
| Corollary 5.4 (1) | `TopComb.AlgebraicHelly.hit_color` | proved | For a discrete set S with finite Helly number the property to meet S is colorable for its least positive Helly bound. |
| Corollary 5.4 (2) | `TopComb.AlgebraicHelly.lattice_color` | proved | The property to contain at least k ≥ 1 integer points has a finite Helly number and is colorable for its least positive Helly bound. |
| Corollary 5.4 (3) | `TopComb.AlgebraicHelly.difference_color` | proved | The same for at least k ≥ 1 integer points outside finitely many translated sublattices. |
| Corollary 5.4, a Helly bound for (2) and (3) | `TopComb.AlgebraicHelly.quantitative` | proved | For at least r integer points outside k translated sublattices the Helly number is at most C_m · 2^d with m = k + r − 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AlgebraicHelly.line` | [Lean file](../../lib/TopComb/AlgebraicHelly/Lines.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.dense_plane` | [Lean file](../../lib/TopComb/AlgebraicHelly/Slices.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.dense_sharp` | [Lean file](../../lib/TopComb/AlgebraicHelly/Sharp.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.planar_grid` | [Lean file](../../lib/TopComb/AlgebraicHelly/Parity.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.grid_sharp` | [Lean file](../../lib/TopComb/AlgebraicHelly/Sharp.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.dense_module` | [Lean file](../../lib/TopComb/AlgebraicHelly/Slices.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.sublattices` | [Lean file](../../lib/TopComb/AlgebraicHelly/Parity.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.colorful` | [Lean file](../../lib/TopComb/AlgebraicHelly/Color.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.discrete_color` | [Lean file](../../lib/TopComb/AlgebraicHelly/Rainbow.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.hit_color` | [Lean file](../../lib/TopComb/AlgebraicHelly/Rainbow.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.lattice_color` | [Lean file](../../lib/TopComb/AlgebraicHelly/Rainbow.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.difference_color` | [Lean file](../../lib/TopComb/AlgebraicHelly/Rainbow.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |
| `TopComb.AlgebraicHelly.quantitative` | [Lean file](../../lib/TopComb/AlgebraicHelly/Parity.lean) | [Audit](../../lib/Audit/AlgebraicHelly.lean) |

## Differences from the paper

A Helly bound h is tested on all subfamilies with at most h members, including the empty subfamily.
For nonempty families and h ≥ 1 this is the condition of the paper.

Theorem 1.3 has the condition d ≥ 1. That S spans the space is assumed throughout in the
introduction of the paper.

Theorems 1.1 and 1.3 are proved together by induction on the dimension: a minimal subfamily whose
interiors have no common point forces the intersection into an affine subspace. The paper uses a
pentagon argument for Theorem 1.1 and the theorem of Steinitz for Theorem 1.3.

Theorem 1.2 is proved with parity classes and midpoints, as in the proof of Theorem 1.4. The paper
uses a quantitative theorem of Doignon type and the area of lattice triangles.

The formal proofs for lattices choose supporting points directly. The paper uses polytopes with
vertices or faces marked by points of S.

In Theorem 1.4 the constant C_k is described by coverings with triangle-free graphs. It is one less
than the Ramsey number for triangles in k colors, which the paper uses.

Orderable means in the formal statement that there are nested convex cuts with the two printed
properties. The half-spaces with a fixed normal direction are an instance.

Discrete means that every compact set contains only finitely many points of the set. The color
classes are nonempty, and the numbers of points in Corollary 5.4 are positive. The convex sets need
not be closed.

In the proof of Corollary 5.4 the property is ordered only for the points of S in the convex hull of
finitely many chosen points. The paper orders it for all convex sets.


## Not formalized

- Example 4.3, which shows that the bound of Theorem 1.3 is best possible.
- Proposition 2.4 on the Helly number of a union of two sets.
- The bound 2^m for subgroups with m generators, which Section 4 derives from the theorem of
  Doignon.
- The equality in Lemma 3.1, which holds for subsets of the line with at least two points.
- The examples of sets with infinite Helly number in Section 3 and the Examples 4.1 and 4.2 with
  lower bounds for subgroups.
- The statements on the prime numbers after Theorem 1.2 in Section 3, and the two conjectures.

## Sources consulted

- arXiv:1508.02380v1 (full text)

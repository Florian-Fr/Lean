# Vietoris–Rips Contractibility for Dense Subsets of Finite-Dimensional Normed Spaces

Qingsong Wang, Ling Zhou, *Vietoris–Rips Contractibility for Dense Subsets of Finite-Dimensional
Normed Spaces*, arXiv (2024).

Source: arXiv:2406.08664 — https://arxiv.org/abs/2406.08664

Formalized in this collection; the authors of the paper were not involved.

A subset of a finite-dimensional normed space is δ-dense if every point of the space is at distance
at most δ from the subset. Its open Vietoris–Rips complex is contractible at every scale larger than
δ/(1 − J), where J is the largest possible ratio of circumradius to diameter for finite sets in the
space. For locally finite subsets the closed complex is contractible also at the scale δ/(1 − J).
For the integer lattice with the ℓ¹ metric the bound is improved to max{n, n(n − 1)/2}. There are
explicit bounds for all ℓᵖ metrics, and the exact scales are determined for the maximum metric and
in dimensions one and two. Theorems 1, 2, 3 and 5, Corollaries 4, 18, 20, 22, 25, 27, 29, 34 and 35,
Propositions 23 and 26, and Lemmas 17, 19, 21 and 24. This includes the two bounds for Jung
constants that the paper cites.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.DenseRips.open_contractible` | proved | The open complex of a δ-dense subset of a finite-dimensional normed space is contractible for r > δ/(1 − J). |
| Theorem 2 | `TopComb.DenseRips.lattice_contractible` | proved | For a δ-dense affine lattice of full rank the open complex is contractible for r > δ/(1 − J) and the closed complex for r ≥ δ/(1 − J). |
| Theorem 2, proof by the distance spectrum | `TopComb.DenseRips.closed_lattice_via_spectrum` | proved | The closed case is also derived from Theorem 1 as in the paper, because only finitely many distances occur below each bound. |
| Theorem 3, finite exponents | `TopComb.DenseRips.grid_finite_p` | proved | For 1 ≤ p < ∞ the complexes of the integer lattice with the ℓᵖ metric are contractible for r > r(p, n) in the open case and r ≥ r(p, n) in the closed case. |
| Theorem 3, formula (1) | `TopComb.DenseRips.lpBound_formula` | proved | The number j(p, n) in the bound is the minimum of the two terms printed in the paper. The exponent 1/max(p, p′) is written as min(1/p, 1 − 1/p). |
| Theorem 3, maximum metric | `TopComb.DenseRips.grid_top` | proved | For p = ∞ the open complex is contractible if and only if r > 1, and the closed complex if and only if r ≥ 1. |
| Theorem 3, limit | `TopComb.DenseRips.tendsto_lpScale` | proved | For fixed n ≥ 1 the scales r(p, n) converge to 1 as p tends to infinity. |
| Corollary 4 | `TopComb.DenseRips.grid_one` | proved | For the ℓ¹ metric the open complex of the integer lattice is contractible for r > max{n, n(n − 1)/2} and the closed complex for r ≥ max{n, n(n − 1)/2}. |
| Theorem 5 | `TopComb.DenseRips.closed_contractible` | proved | The closed complex of a locally finite δ-dense subset is contractible for r ≥ δ/(1 − J). |
| Lemma 17 | `TopComb.DenseRips.jung_le_dimension` | proved | The bound of Bohnenblust: J ≤ n/(n + 1) in dimension n. |
| Introduction, lower bound | `TopComb.DenseRips.half_le_jung` | proved | J ≥ 1/2 in every nonzero space. |
| Corollary 18 | `TopComb.DenseRips.open_dimension` | proved | The open complex is contractible for r > (n + 1)δ. |
| Corollary 34 | `TopComb.DenseRips.closed_dimension` | proved | For locally finite subsets the closed complex is contractible for r ≥ (n + 1)δ. |
| Lemma 19, finite exponents | `TopComb.DenseRips.jung_lp` | proved | For 1 ≤ p < ∞ the constant J of the ℓᵖ space of dimension n is at most j(p, n). This contains an inequality of Ivanov and Pichugov. |
| Lemma 19, maximum metric | `TopComb.DenseRips.jung_top` | proved | For p = ∞ the constant is 1/2. |
| Corollary 20, finite exponents | `TopComb.DenseRips.open_lp` | proved | The bound for the open complex of δ-dense subsets with the number j(p, n). |
| Corollary 20, maximum metric | `TopComb.DenseRips.open_top` | proved | For p = ∞ the open complex is contractible for r > 2δ. |
| Lemma 21 and Corollary 22 | `TopComb.DenseRips.jung_taxicab` | proved | The constant is 1/2 for the ℓ¹ metric in the plane. |
| Corollary 22 | `TopComb.DenseRips.open_taxicab` | proved | For δ-dense subsets of the plane with the ℓ¹ metric the open complex is contractible for r > 2δ. |
| Proposition 23 | `TopComb.DenseRips.FiniteSpectrum.scales` | proved | If only finitely many distances occur below each bound, every closed complex is an open complex at a slightly larger scale, and every open complex is a closed complex at a slightly smaller scale. |
| Theorem 2, distances in lattices | `TopComb.DenseRips.affine_spectrum` | proved | In an affine lattice only finitely many distances occur below each bound. |
| Lemma 24, integer lattice | `TopComb.DenseRips.covers_grid` | proved | For finite p the integer lattice is δ-dense with δ half of the p-th root of n. |
| Lemma 24, finite exponents | `TopComb.DenseRips.covers_rectangle` | proved | A lattice of boxes with side lengths h is δ-dense with δ half of the ℓᵖ norm of h. |
| Lemma 24, maximum metric | `TopComb.DenseRips.covers_rectangle_top` | proved | For p = ∞ this holds with half of the largest side length. |
| Corollary 25, finite exponents | `TopComb.DenseRips.rectangle_finite_p` | proved | The bounds for lattices of boxes for 1 ≤ p < ∞. |
| Corollary 25, maximum metric | `TopComb.DenseRips.rectangle_top` | proved | For p = ∞ the exact scale is the largest side length. |
| Proposition 26 | `TopComb.DenseRips.gap_contractible` | proved | If no distance lies strictly between a and b, 2δ < b and Ja + δ < b, then the closed complexes are contractible for a ≤ r < b and the open complexes for a < r ≤ b. |
| Corollary 27 | `TopComb.DenseRips.grid_integral` | proved | For positive integers p the bound for the integer lattice is improved to the p-th root of the integer M(p, n). |
| Corollary 27, comparison | `TopComb.DenseRips.gapCut_lt` | proved | For n ≥ 2 the improved scale is smaller than r(p, n). |
| Corollary 29, dimension one | `TopComb.DenseRips.grid_line` | proved | For n = 1 and all p the open complex is contractible if and only if r > 1, and the closed complex if and only if r ≥ 1. |
| Corollary 29, dimension two | `TopComb.DenseRips.grid_plane` | proved | For n = 2 and finite p the open complex is contractible if and only if r is larger than the p-th root of 2, and the closed complex if and only if r is at least this number. |
| Corollary 29, necessity | `TopComb.DenseRips.square_retract` | proved | Below this scale the boundary of a unit square is a retract of the complex. |
| Corollary 35 | `TopComb.DenseRips.closed_plane` | proved | For locally finite δ-dense subsets of the plane with the ℓᵖ metric the closed complex is contractible for r ≥ cδ with the constant c(p) of the paper. |
| Proof of Theorems 1 and 5 | `TopComb.DenseRips.contractible_of_centers` | proved | A complex that is determined by its edges is contractible if vertices without an edge are far apart, every face lies in a ball of radius R around some point, and every bounded region has a finite net of vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.DenseRips.open_contractible` | [Lean file](../../lib/TopComb/DenseRips/Dense.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.lattice_contractible` | [Lean file](../../lib/TopComb/DenseRips/Lattice.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.closed_lattice_via_spectrum` | [Lean file](../../lib/TopComb/DenseRips/Spectrum.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.grid_finite_p` | [Lean file](../../lib/TopComb/DenseRips/Threshold.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.lpBound_formula` | [Lean file](../../lib/TopComb/DenseRips/LpJung.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.grid_top` | [Lean file](../../lib/TopComb/DenseRips/Threshold.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.tendsto_lpScale` | [Lean file](../../lib/TopComb/DenseRips/Limits.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.grid_one` | [Lean file](../../lib/TopComb/DenseRips/Integers.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.closed_contractible` | [Lean file](../../lib/TopComb/DenseRips/Dense.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.jung_le_dimension` | [Lean file](../../lib/TopComb/DenseRips/Jung.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.half_le_jung` | [Lean file](../../lib/TopComb/DenseRips/Jung.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.open_dimension` | [Lean file](../../lib/TopComb/DenseRips/Lattice.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.closed_dimension` | [Lean file](../../lib/TopComb/DenseRips/Lattice.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.jung_lp` | [Lean file](../../lib/TopComb/DenseRips/LpJung.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.jung_top` | [Lean file](../../lib/TopComb/DenseRips/LpJung.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.open_lp` | [Lean file](../../lib/TopComb/DenseRips/Limits.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.open_top` | [Lean file](../../lib/TopComb/DenseRips/Limits.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.jung_taxicab` | [Lean file](../../lib/TopComb/DenseRips/Signs.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.open_taxicab` | [Lean file](../../lib/TopComb/DenseRips/Signs.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.FiniteSpectrum.scales` | [Lean file](../../lib/TopComb/DenseRips/Spectrum.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.affine_spectrum` | [Lean file](../../lib/TopComb/DenseRips/Spectrum.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.covers_grid` | [Lean file](../../lib/TopComb/DenseRips/Threshold.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.covers_rectangle` | [Lean file](../../lib/TopComb/DenseRips/Rectangle.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.covers_rectangle_top` | [Lean file](../../lib/TopComb/DenseRips/Rectangle.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.rectangle_finite_p` | [Lean file](../../lib/TopComb/DenseRips/Rectangle.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.rectangle_top` | [Lean file](../../lib/TopComb/DenseRips/Rectangle.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.gap_contractible` | [Lean file](../../lib/TopComb/DenseRips/Lattice.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.grid_integral` | [Lean file](../../lib/TopComb/DenseRips/Gap.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.gapCut_lt` | [Lean file](../../lib/TopComb/DenseRips/Gap.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.grid_line` | [Lean file](../../lib/TopComb/DenseRips/Limits.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.grid_plane` | [Lean file](../../lib/TopComb/DenseRips/Plane.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.square_retract` | [Lean file](../../lib/TopComb/DenseRips/Square.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.closed_plane` | [Lean file](../../lib/TopComb/DenseRips/Signs.lean) | [Audit](../../lib/Audit/DenseRips.lean) |
| `TopComb.DenseRips.contractible_of_centers` | [Lean file](../../lib/TopComb/DenseRips/Certificate.lean) | [Audit](../../lib/Audit/DenseRips.lean) |

## Differences from the paper

Theorems 1 and 5 have a different proof. The paper embeds the normed space in a hyperconvex space,
where the complex is the nerve of a cover by balls, restricts the balls to a convex tube around the
space and uses nerve theorems for infinite covers. The formal proof covers a compact convex set, a
ball times a cube, by finitely many closed convex sets. Their nerve is a contractible subcomplex
that contains any given finite set of faces.

Theorem 2 is a special case of Theorem 5 in the formal proof. The argument of the paper with the
distance spectrum is formalized as well.

The bounds of Bohnenblust and of Ivanov and Pichugov are cited in the paper and proved here. The
proofs use the theorem of Helly, weighted power inequalities and the theorem of Knaster, Kuratowski
and Mazurkiewicz.

Corollary 4 is proved directly from Proposition 26 and the bound n/(n + 1), and not as the case p =
1 of Corollary 27.

In dimension two the complexes below the exact scale are not contractible because the boundary of a
square is a retract. The paper uses the homology of the grid graph.


## Not formalized

- The intermediate results on hyperconvex spaces and tubes: Lemmas 11, 13 and 31 and Propositions
  12, 14, 32 and 33. The closed cover nerve theorem of Nagórko, which the paper cites, is not
  needed.
- The remark that Theorem 1 holds for every normed space whose constant is less than 1.
- The comparisons with earlier bounds in Remark 28.
- The limit of the bounds in Corollary 25 as p tends to infinity.
- The remarks on optimality in dimension three, which use a cited lower bound of Virk, and at the
  end of the paper.

## Sources consulted

- arXiv:2406.08664v2 (full text)

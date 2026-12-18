# Neighborly and cyclic polytopes

David Gale, *Neighborly and cyclic polytopes*, Convexity, Proceedings of Symposia in Pure
Mathematics VII, 225–232, American Mathematical Society (1963).

Source: https://paisajes.matcuer.unam.mx/IMG/pdf/1963-gale-neighborly-cyclic-polytopes.pdf — https://paisajes.matcuer.unam.mx/IMG/pdf/1963-gale-neighborly-cyclic-polytopes.pdf

Formalized in this collection; the authors of the paper were not involved.

Describes neighborly polytopes on the moment curve, their face structure, and Petrie polytopes.
Theorems 1 and 3, the neighborliness and facet criterion for moment-curve polytopes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Polytope.isNeighborly_cyclicPts` | proved | For sorted distinct parameters and d≤N, the convex hull of N+1 moment curve points in ℝ^(2d) is d-neighborly. |
| Theorem 3 | `TopComb.Polytope.gale_evenness` | proved | For a D-element set of indices, with 1≤D≤N, it is in the boundary complex iff every two omitted indices have an even number of selected indices between them. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytope.isNeighborly_cyclicPts` | [Lean file](../../lib/TopComb/Polytope/Cyclic.lean) | [Audit](../../lib/Audit/Polytope.lean) |
| `TopComb.Polytope.gale_evenness` | [Lean file](../../lib/TopComb/Polytope/Cyclic.lean) | [Audit](../../lib/Audit/Polytope.lean) |

## Differences from the paper

Theorem 3 as printed uses D even (2m); Lean proves the criterion in odd dimensions as well. Theorem
1 uses a sorted enumeration and explicit d≤N; its paper formulation assumes a finite set of distinct
parameters. The original paper focuses on even dimensions, so odd-dimensional neighborliness should
not be described as an omission from Theorem 1.

The cyclic polytope is the convex hull of γ(t₀), …, γ(t_N) on the moment curve γ(s) = (s, …, s^D)
for any strictly increasing real parameters, not only 1, …, N+1. Being a facet is stated as
membership in the boundary complex: the D-set is the set of maximizers of a nonzero linear
functional on the points (a hyperplane meets the moment curve in at most D points). Neighborliness
is stated as: every nonempty set of at most d vertices of C_{2d}(N+1) is exactly the set of
maximizers of a nonzero linear functional (IsNeighborly (cyclicPts (2d) t) d).


## Not formalized

- The other theorems and enumerative results of §1, the classification questions in §2 and all
  Petrie-polytope results in §3 are not mapped.

## Sources consulted

- https://paisajes.matcuer.unam.mx/IMG/pdf/1963-gale-neighborly-cyclic-polytopes.pdf (§1, Theorems 1
  and 3, pp. 226–227)
- arXiv:1607.01003, Section 5 (secondary statement of the evenness criterion and neighborliness)
- G. M. Ziegler, Lectures on Polytopes, Lecture 0 (secondary)

# The maximum diameter of pure simplicial complexes and pseudo-manifolds

Francisco Criado, Francisco Santos, *The maximum diameter of pure simplicial complexes and
pseudo-manifolds*, Discrete Comput. Geom. 58:3 (2017), 643–649.

Source: arXiv:1603.06238 — https://arxiv.org/abs/1603.06238

Formalized in this collection; the authors of the paper were not involved.

The combinatorial diameter of a pure simplicial complex is the diameter of its dual graph, whose
vertices are the facets and whose edges are the pairs of facets with a common ridge. For strongly
connected complexes of dimension d − 1 with n vertices, its maximum is of order n^(d − 1) for fixed
d. A doubling of the vertices shows the same for pseudo-manifolds without boundary. Theorem 1.2, the
upper bound in Theorem 1.1, Remark 1.3, Theorem 1.6, Corollary 1.7 and Theorem 2.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.Corridor.pure_diameter` | proved | For every d ≥ 2 there are arbitrarily large m and strongly connected pure complexes of dimension d − 1 with exactly n = (d + 2)m vertices and diameter at least n^(d − 1) / (d + 2)^(d − 1). |
| Theorem 1.2, d = 1 | `TopComb.Corridor.singletons` | proved | The bound of Theorem 1.2 for complexes of dimension 0. |
| Theorem 1.1, upper bound | `TopComb.Corridor.upper` | proved | For d ≥ 2, the diameter of a strongly connected pure complex of dimension d − 1 with n vertices, multiplied by d − 1, is at most the binomial coefficient of n over d − 1. |
| Remark 1.3 | `TopComb.Corridor.all_large` | proved | For every d ≥ 2 and all sufficiently large n there is an induced path of length at least n^(d − 1) / (2(d + 2))^(d − 1) in the Johnson graph of the subsets with d elements of a set with n elements. |
| Theorem 1.6 | `TopComb.Corridor.double` | proved | For d ≥ 2 and a strongly connected pure complex of dimension d − 1 with n vertices and diameter δ, there is a pseudo-manifold without boundary of dimension d − 1 with 2n vertices and diameter at least δ + 2. |
| Corollary 1.7 | `TopComb.Corridor.pseudo_diameter` | proved | For every d ≥ 2 there are arbitrarily large m and pseudo-manifolds without boundary of dimension d − 1 with exactly n = 2(d + 2)m vertices and diameter at least n^(d − 1) / (2(d + 2))^(d − 1). |
| Theorem 2.4 | `TopComb.Corridor.johnson` | proved | For every d ≥ 2 and all sufficiently large n, the Johnson graph has an induced path that visits at least a fraction 1/(16^d · n) of its vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Corridor.pure_diameter` | [Lean file](../../lib/TopComb/Corridor/Windows.lean) | [Audit](../../lib/Audit/Corridor.lean) |
| `TopComb.Corridor.singletons` | [Lean file](../../lib/TopComb/Corridor/Double.lean) | [Audit](../../lib/Audit/Corridor.lean) |
| `TopComb.Corridor.upper` | [Lean file](../../lib/TopComb/Corridor/Upper.lean) | [Audit](../../lib/Audit/Corridor.lean) |
| `TopComb.Corridor.all_large` | [Lean file](../../lib/TopComb/Corridor/Johnson.lean) | [Audit](../../lib/Audit/Corridor.lean) |
| `TopComb.Corridor.double` | [Lean file](../../lib/TopComb/Corridor/Double.lean) | [Audit](../../lib/Audit/Corridor.lean) |
| `TopComb.Corridor.pseudo_diameter` | [Lean file](../../lib/TopComb/Corridor/Double.lean) | [Audit](../../lib/Audit/Corridor.lean) |
| `TopComb.Corridor.johnson` | [Lean file](../../lib/TopComb/Corridor/Johnson.lean) | [Audit](../../lib/Audit/Corridor.lean) |

## Differences from the paper

The dimension of the complexes is d − 1, as in Section 1 of the paper. The abstract has the same
order of growth n^(d − 1) with dimension d.

The complexes in Theorem 1.2 come from another construction. The formal proof uses a sequence with d
+ 2 colors in cyclic order, in which each color has its own period and the periods are pairwise
coprime. The paper uses a linear recurrence over a finite field with a primitive polynomial that has
no zero coefficients.

The bounds in Theorem 1.2 and Corollary 1.7 hold without the terms −3 and −1 for d ≥ 2.

Theorem 1.6 and Corollary 1.7 are stated for d ≥ 2. A pseudo-manifold without boundary of dimension
0 has exactly two vertices and diameter 1, so that the two statements do not extend to d = 1.

Theorem 1.6 follows the construction in the paper. The step to a complex whose dual graph is a path,
which the paper cites, is proved with an induced path that cannot be extended, so that all vertices
are used.

In Theorem 2.4 the printed fraction is c^(−d). By the upper bound in Theorem 1.1 the fraction of the
vertices of the Johnson graph on an induced path is at most of order 1/n. The formal statement has
the fraction c^(−d)/n with c = 16.


## Not formalized

- The lower bound of order (n/d)^(2d/3) in Theorem 1.1, which the paper cites. It applies to d ≥ 3,
  since the upper bound is n for d = 2.
- Theorem 2.3 on complexes whose dual graph is a cycle, with Theorem 2.1 and Lemma 2.2 on linear
  recurrences and primitive polynomials.
- Remark 3.1 on complexes whose dual graph is a cycle.
- The comparison of the lower and the upper bound for large d, and the remarks on the Hirsch
  conjecture, on duoids and on hypercubes.

## Sources consulted

- arXiv:1603.06238v1 (full text)

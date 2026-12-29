# On the connectivity of manifold graphs

Anders Björner, Kathrin Vorwerk, *On the connectivity of manifold graphs*, arXiv (2012).

Source: arXiv:1207.5381 — https://arxiv.org/abs/1207.5381

Formalized in this collection; the authors of the paper were not involved.

A pure simplicial complex is banner if it satisfies a condition on cliques that is weaker than being
flag. The paper attaches to every such complex a number b that measures how far one has to pass to
links until all of them are banner. It shows that the graph of a d-dimensional normal pseudomanifold
is (2d − b)-connected. This lies between a theorem of Barnette on all pseudomanifolds and a theorem
of Athanasiadis on flag pseudomanifolds. Theorems 1.1 and 4.1, Propositions 3.2 and 3.7, and the
range of the number b, with the theorem of Barnette in the simplicial case as a consequence.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.BannerComplexes.isVertexConnected_of_isNormalPseudomanifold` | proved | The graph of a finite n-dimensional normal pseudomanifold with n ≥ 1 is (2n − b)-connected, where b is its banner number. |
| Theorem 1.1, all pseudomanifolds | `TopComb.BannerComplexes.isVertexConnected_of_isPseudomanifold` | proved | The same holds for every finite closed pseudomanifold of dimension n ≥ 1, without a condition on the links. |
| Theorem 4.1 | `TopComb.BannerComplexes.isVertexConnected_of_isPureBanner` | proved | The graph of a banner normal pseudomanifold of dimension n ≥ 1 is 2n-connected. |
| Proposition 3.2 (Athanasiadis) | `TopComb.BannerComplexes.isVertexConnected_two_mul_of_isFlag` | proved | The graph of a flag pseudomanifold of dimension n ≥ 1 is 2n-connected. |
| Proposition 3.7, banner complexes | `TopComb.BannerComplexes.IsPureBanner.link_singleton` | proved | The link of a vertex in a banner complex of dimension n + 1 ≥ 2 is banner. |
| Section 3, flag complexes | `TopComb.BannerComplexes.isPureBanner_of_isFlag` | proved | A flag complex of dimension at most n, where n ≥ 1, is banner in dimension n. |
| Section 5, the range of b | `TopComb.BannerComplexes.pureBannerNumber_le` | proved | The banner number of an n-dimensional normal pseudomanifold with n ≥ 1 is at most n − 1. |
| Section 5, the value zero | `TopComb.BannerComplexes.pureBannerNumber_eq_zero_iff` | proved | The banner number is zero if and only if the complex is banner or the boundary of a triangle. |
| Section 1, the theorem of Barnette | `TopComb.BannerComplexes.isVertexConnected_succ_of_isNormalPseudomanifold` | proved | The graph of an n-dimensional normal simplicial pseudomanifold with n ≥ 1 is (n + 1)-connected. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BannerComplexes.isVertexConnected_of_isNormalPseudomanifold` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.isVertexConnected_of_isPseudomanifold` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.isVertexConnected_of_isPureBanner` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.isVertexConnected_two_mul_of_isFlag` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.IsPureBanner.link_singleton` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.isPureBanner_of_isFlag` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.pureBannerNumber_le` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.pureBannerNumber_eq_zero_iff` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |
| `TopComb.BannerComplexes.isVertexConnected_succ_of_isNormalPseudomanifold` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/BannerPseudomanifolds.lean) |

## Differences from the paper

The proof is different. The library derives the theorem from the connectivity theorem of Adiprasito,
Goodarzi and Varbaro for minimal cycles, with coefficients modulo two. The paper constructs
independent paths.

The links do not have to be connected. The statement for normal pseudomanifolds follows from the one
for all pseudomanifolds.

The banner number of the boundary of a triangle is zero by the definition of the paper, since the
links of the empty face are considered as well. This complex is not banner. The paper states that
the number is zero if and only if the complex is banner.

The complexes have dimension at least one.


## Not formalized

- Proposition 3.8 on cones, suspensions and balls with a cone over the boundary.
- Strongly banner complexes and Examples 3.4, 3.5, 3.6 and 3.9.
- Lemmas 2.1, 2.3, 4.2, 4.3, 4.4 and 5.2, which are steps of the proof with independent paths. The
  theorem of Menger is a part of the library TauCeti.

## Sources consulted

- arXiv:1207.5381v3 (full text)

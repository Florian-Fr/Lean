# Subword complexes in Coxeter groups

Allen Knutson, Ezra Miller, *Subword complexes in Coxeter groups*, arXiv preprint; to appear in Adv.
Math. (2003).

Source: arXiv:math/0309259 — https://arxiv.org/abs/math/0309259

Formalized in this collection; the authors of the paper were not involved.

The simplicial complexes whose facets are the complements of the reduced words for a fixed element
in a given word of a Coxeter group. The structure of subword complexes: they are vertex decomposable
(Theorem 2.5), and they are balls or spheres (Theorem 3.7 and Corollary 3.8).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.5 | `TopComb.SubwordComplex.isVertexDecomposable_subwordComplex` | proved | Every subword complex is vertex decomposable. |
| Theorem 2.5, shellability | `TopComb.SubwordComplex.isShellable_subwordComplex` | proved | Every subword complex of dimension d ≥ 0 is shellable. |
| Lemma 2.2 | `TopComb.SubwordComplex.isPure_subwordComplex` | proved | All facets have dimension \|Q\| − ℓ(w) − 1. |
| Lemma 3.4, the Demazure product | `TopComb.SubwordComplex.isGreatest_demazureProd` | proved | The Demazure product of a word is the greatest product of a subword in the Bruhat order. |
| Theorem 3.7, the boundary | `TopComb.SubwordComplex.mem_pseudomanifoldBoundary_iff` | proved | A face F lies in the boundary if and only if the Demazure product of the complement of F is different from w. |
| Theorem 3.7 and Corollary 3.8, spheres | `TopComb.SubwordComplex.isCombinatorialSphere_iff` | proved | If the word Q contains a reduced word for w, the complex is a sphere if and only if the Demazure product of Q is w. |
| Theorem 3.7 and Corollary 3.8, balls | `TopComb.SubwordComplex.isCombinatorialBall_iff` | proved | In the other case the complex is a ball. |
| Corollary 3.8, as a homeomorphism | `TopComb.SubwordComplex.nonempty_homeomorph_sphere` | proved | The polyhedron is homeomorphic to the unit sphere if the Demazure product of Q is w. |
| Lemma 3.6 (G. Danaraj, V. Klee) | `TopComb.isCombinatorialBall_or_isCombinatorialSphere_of_isShellable` | proved | A shellable complex of dimension d ≥ 1 in which every face of codimension one lies in at most two facets is a ball or a sphere. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SubwordComplex.isVertexDecomposable_subwordComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Basic.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.SubwordComplex.isShellable_subwordComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Basic.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.SubwordComplex.isPure_subwordComplex` | [Lean file](../../lib/TopComb/SubwordComplexes/Basic.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.SubwordComplex.isGreatest_demazureProd` | [Lean file](../../lib/TopComb/SubwordComplexes/Words.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.SubwordComplex.mem_pseudomanifoldBoundary_iff` | [Lean file](../../lib/TopComb/SubwordComplexes/BallsAndSpheres.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.SubwordComplex.isCombinatorialSphere_iff` | [Lean file](../../lib/TopComb/SubwordComplexes/BallsAndSpheres.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.SubwordComplex.isCombinatorialBall_iff` | [Lean file](../../lib/TopComb/SubwordComplexes/BallsAndSpheres.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.SubwordComplex.nonempty_homeomorph_sphere` | [Lean file](../../lib/TopComb/SubwordComplexes/BallsAndSpheres.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |
| `TopComb.isCombinatorialBall_or_isCombinatorialSphere_of_isShellable` | [Lean file](../../lib/TopComb/SubwordComplexes/ShellableBalls.lean) | [Audit](../../lib/Audit/SubwordComplexes.lean) |

## Differences from the paper

The topological statements are for complexes of dimension d = |Q| − ℓ(w) − 1 ≥ 0. The paper regards
the complex with only the empty face as a sphere of dimension −1.

The conclusion in Lean is that the complex is a combinatorial ball or sphere: it is PL homeomorphic
to a simplex or to the boundary of a simplex.

The hypothesis that Q contains a reduced word for w is written as an inequality in the Bruhat order.
Without it the complex is empty.


## Not formalized

- Theorems 4.1 and 4.4: two formulas for the Hilbert series of the face ring of a subword complex.
- Corollaries 5.4 and 5.5: two formulas for double Grothendieck polynomials.

## Sources consulted

- https://arxiv.org/abs/math/0309259v1 (full text; Definition 2.1, Lemmas 2.2 and 3.4, Theorems 2.5,
  3.7, 4.1 and 4.4, Corollaries 3.8, 5.4 and 5.5)

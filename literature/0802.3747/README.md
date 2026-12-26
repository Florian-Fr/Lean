# Lower bound theorem for normal pseudomanifolds

Bhaskar Bagchi, Basudeb Datta, *Lower bound theorem for normal pseudomanifolds*, Expo. Math. 26
(2008), 327–351.

Source: arXiv:0802.3747 — https://arxiv.org/abs/0802.3747

Formalized in this collection; the authors of the paper were not involved.

The lower bounds for the number of faces of each dimension of a normal pseudomanifold with a given
number of vertices, with the characterization of equality. The lower bound theorem for normal
pseudomanifolds with the equality case (Theorem 3), and the rigidity statement of Theorem 2 in the
setting of generic rigidity.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3, 1 ≤ j < d | `TopComb.Rigidity.choose_mul_faceCount_zero_le` | proved | C(d + 1, j) f_0 ≤ f_j + j C(d + 2, j + 1) for every finite normal pseudomanifold of dimension d. |
| Theorem 3, j = d | `TopComb.Rigidity.mul_faceCount_zero_le_facets` | proved | d f_0 ≤ f_d + (d + 2)(d − 1) for d ≥ 1. |
| Theorem 3, equality for 1 ≤ j < d | `TopComb.Rigidity.isStacked_iff_faceCount_eq` | proved | For d ≥ 3 equality holds for the number of j-dimensional faces if and only if the pseudomanifold is a stacked sphere. |
| Theorem 3, equality for j = d | `TopComb.Rigidity.isStacked_iff_faceCount_facets_eq` | proved | For d ≥ 3 equality holds for the number of facets if and only if the pseudomanifold is a stacked sphere. |
| Theorem 2, first part (compare) | `TopComb.Rigidity.genericallyRigid_of_isNormalPseudomanifold` | proved-weaker | The graph of a normal pseudomanifold of dimension d ≥ 2 is generically (d + 1)-rigid. The paper uses the notion of rigidity of M. Gromov. Its introduction derives Gromov’s rigidity from generic rigidity in this range. |
| Theorem 2, second part (compare) | `TopComb.Rigidity.isStacked_iff_faceCount_one_eq` | proved | For d ≥ 3 a normal pseudomanifold has exactly (d + 1) f_0 − C(d + 2, 2) edges if and only if it is a stacked sphere. By Definition 6.2 of the paper this number of edges is the condition added to rigidity in the notion of a minimally rigid complex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Rigidity.choose_mul_faceCount_zero_le` | [Lean file](../../lib/TopComb/Rigidity/LowerBound.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.mul_faceCount_zero_le_facets` | [Lean file](../../lib/TopComb/Rigidity/LowerBound.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isStacked_iff_faceCount_eq` | [Lean file](../../lib/TopComb/Rigidity/StackedEquality.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isStacked_iff_faceCount_facets_eq` | [Lean file](../../lib/TopComb/Rigidity/StackedEquality.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.genericallyRigid_of_isNormalPseudomanifold` | [Lean file](../../lib/TopComb/Rigidity/Pseudomanifold.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isStacked_iff_faceCount_one_eq` | [Lean file](../../lib/TopComb/Rigidity/StackedEquality.lean) | [Audit](../../lib/Audit/Rigidity.lean) |

## Differences from the paper

The inequalities are written without subtraction: the subtracted term of the paper is added on the
other side.

The proof is different. The paper works with a combinatorial notion of rigidity due to M. Gromov.
Lean proves the bound for the edges by generic rigidity of the graph, after G. Kalai and A.
Fogelsanger.


## Not formalized

- Theorem 1: a normal pseudomanifold of dimension d ≥ 4 is a stacked sphere if and only if it is
  simply connected and all vertex links are stacked spheres.
- Theorem 2 for the rigidity of M. Gromov (Definition 6.1).
- Proposition 9.1: the face numbers of k-stacked spheres. Conjectures 1 and 2 of the paper are not
  treated.

## Sources consulted

- https://arxiv.org/abs/0802.3747v3 (full text; Definitions 4.1, 4.3, 6.1 and 6.2, Theorems 1, 2 and
  3)

# Topological Complexity of H-Spaces

Gregory Lupton, Jérôme Scherer, *Topological Complexity of H-Spaces*, arXiv (2011).

Source: arXiv:1106.3399 — https://arxiv.org/abs/1106.3399

Formalized in this collection; the authors of the paper were not involved.

An H-space is a space with a continuous multiplication that has a unit up to homotopy. For a
connected H-space X that is a CW complex, the topological complexity is equal to the
Lusternik–Schnirelmann category of X, and the higher topological complexity of order n + 1 is equal
to the category of the power Xⁿ. For a space Y that acts on X there is an upper bound for the higher
topological complexity of X. It uses the category of Yⁿ and the sectional category of the shear map
of the action. Theorems 1 and 2, Lemma 2.1 and the difference map of Section 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.HSpaceComplexity.hSpace_complexity` | proved | For a connected H-space X that is a CW complex and every n ≥ 0, the topological complexity of order n + 1 is the category of Xⁿ. |
| Theorem 1, n = 1 | `TopComb.HSpaceComplexity.hSpace_ordinary` | proved | For a connected H-space X that is a CW complex, the topological complexity is the category of X. |
| Theorem 1, unit up to free homotopy | `TopComb.HSpaceComplexity.complexity_eq_category` | proved | The equality of Theorem 1 for a multiplication on a connected CW complex whose two unit laws hold up to homotopies that may move the unit. |
| Theorem 2 | `TopComb.HSpaceComplexity.action_bound` | proved | Let Y be a path-connected space that acts on X with a strict right unit. The topological complexity of X of order n + 1 is at most (s + 1)(c + 1) − 1, where s is the sectional category of the shear map from X × Yⁿ to Xⁿ⁺¹ and c is the category of Yⁿ. |
| Theorem 2, n = 1 | `TopComb.HSpaceComplexity.action_ordinary` | proved | The bound for the topological complexity of X, for a path-connected space Y. |
| Theorem 2, category with a base point | `TopComb.HSpaceComplexity.action_bound_based` | proved | The bound for all spaces Y, where c is the sectional category of the map from a point to the unit in Yⁿ. The unit law may hold up to homotopy. |
| Theorem 2, n = 1, category with a base point | `TopComb.HSpaceComplexity.action_ordinary_based` | proved | The case n = 1 of this bound, for a strict right unit. |
| Theorem 2, spaces that are not connected | `TopComb.HSpaceComplexity.discrete_action` | proved | The discrete group of order two acts on itself by translation. The sectional category of the shear map is 0 and the category of the group is 1, but the topological complexity is infinite. |
| Lemma 2.1 | `TopComb.HSpaceComplexity.category_le_complexity` | proved | The category of Xⁿ is at most the topological complexity of X of order n + 1, for every nonempty space X. |
| Section 3, difference map | `TopComb.HSpaceComplexity.hSpace_difference` | proved | A connected H-space X that is a CW complex has a continuous map D from X × X to X such that the product of x and D(x, y) is homotopic to y, as a map of x and y. |
| Section 3, difference map for a left unit | `TopComb.HSpaceComplexity.difference` | proved | The same for a multiplication on a connected CW complex with only a left unit up to homotopy. |
| Section 4, actions with a difference map | `TopComb.HSpaceComplexity.shear_zero` | proved | If an action has a difference map, then the sectional category of all its shear maps is 0. |
| Section 1, motion planners | `TopComb.HSpaceComplexity.planner_iff` | proved | A subset of Xⁿ⁺¹ has a continuous motion planner with the prescribed intermediate points if and only if it has one up to homotopy. |
| Section 1, diagonal | `TopComb.HSpaceComplexity.complexity_eq` | proved | The topological complexity of order n + 1 is the sectional category of the diagonal map from X to Xⁿ⁺¹. |
| Section 1, n = 1 | `TopComb.HSpaceComplexity.complexity_one` | proved | The topological complexity of order 2 is the topological complexity. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HSpaceComplexity.hSpace_complexity` | [Lean file](../../lib/TopComb/HSpaceComplexity/Theorems.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.hSpace_ordinary` | [Lean file](../../lib/TopComb/HSpaceComplexity/Theorems.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.complexity_eq_category` | [Lean file](../../lib/TopComb/HSpaceComplexity/Theorems.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.action_bound` | [Lean file](../../lib/TopComb/HSpaceComplexity/Action.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.action_ordinary` | [Lean file](../../lib/TopComb/HSpaceComplexity/Theorems.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.action_bound_based` | [Lean file](../../lib/TopComb/HSpaceComplexity/Action.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.action_ordinary_based` | [Lean file](../../lib/TopComb/HSpaceComplexity/Theorems.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.discrete_action` | [Lean file](../../lib/TopComb/HSpaceComplexity/Disconnected.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.category_le_complexity` | [Lean file](../../lib/TopComb/HSpaceComplexity/Action.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.hSpace_difference` | [Lean file](../../lib/TopComb/HSpaceComplexity/Difference.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.difference` | [Lean file](../../lib/TopComb/HSpaceComplexity/Difference.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.shear_zero` | [Lean file](../../lib/TopComb/HSpaceComplexity/Theorems.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.planner_iff` | [Lean file](../../lib/TopComb/HSpaceComplexity/Motion.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.complexity_eq` | [Lean file](../../lib/TopComb/HSpaceComplexity/Motion.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |
| `TopComb.HSpaceComplexity.complexity_one` | [Lean file](../../lib/TopComb/HSpaceComplexity/Theorems.lean) | [Audit](../../lib/Audit/HSpaceComplexity.lean) |

## Differences from the paper

The category, the sectional category and the topological complexity are one less than the least
number of open sets in a cover, as in the paper, and have the value ∞ if there is no finite cover.

In Theorem 2 the space Y is path-connected. The paper does not state this. It uses that the category
of a space is the sectional category of the inclusion of a point, which holds for path-connected
spaces. If the category in the bound is replaced by this sectional category, the formal bound holds
for all spaces Y.

The difference map is constructed directly. Over neighborhoods of the differences of successive
skeleta the left translations are homotopic to the identity, and the local solutions are glued with
a cutoff function. The paper uses a theorem of James on the homotopy classes of maps from a CW
complex to an H-space.

Theorem 1 is derived from the bound of Theorem 2, as described after the proof of Theorem 2, and
from Lemma 2.1. The proof in Section 3 uses the same steps for the multiplication.

In Theorem 2 the open sets of a cover for the shear map are divided further with a cover of Yⁿ. The
paper describes the same step with pullbacks of path fibrations.

The unit laws hold up to homotopies that fix the unit, and a second version allows homotopies that
move it. The paper assumes a strict unit without loss of generality.

Powers of spaces have the product topology. For the CW complexes no cell structure on the product is
used.


## Not formalized

- Proposition 3.1 except for its second inequality, which is Lemma 2.1.
- Corollary 3.4 on the topological complexity of a product of two H-spaces, and Corollary 3.5 on the
  equality of the topological complexity of order n of X^k and of order k + 1 of X^(n − 1). Both are
  consequences of Theorem 1.
- Proposition 3.7, by which the diagonal is the fiber inclusion of a map from Xⁿ⁺¹ to Xⁿ, and the
  second proof of Theorem 1.
- Lemma 4.3 except for the direction from a difference map to a section of the shear map, Lemma 4.4
  on homotopy-transitive actions, and Remark 4.5.
- The values for Lie groups, for products with the sphere of dimension 7 and for tori in Section 3,
  and the open questions in Section 5.

## Sources consulted

- arXiv:1106.3399v1 (full text)

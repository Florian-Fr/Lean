# Splitting multidimensional necklaces

Mark de Longueville, Rade T. Živaljević, *Splitting multidimensional necklaces*, Adv. Math. 218
(2008), 926–939.

Source: arXiv:math/0610800 — https://arxiv.org/abs/math/0610800

Formalized in this collection; the authors of the paper were not involved.

Alon's necklace theorem is extended from the interval to the cube. For n continuous probability
measures and numbers m_1 + … + m_d = n(k - 1) the cube can be cut by m_i hyperplanes perpendicular
to e_i, for all i, and the boxes can be distributed among k persons such that every person gets 1/k
of every measure. The space of all labelled divisions is highly connected. Theorems 4 and 7, Lemma
1, the remark on signed measures, and Theorem 5 with its corollary for products of simplices.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 7 | `TopComb.MultiNecklace.exists_fair_division` | proved | The higher-dimensional necklace theorem for probability measures on the cube for which all hyperplanes perpendicular to the axes are null sets, with exactly m_i cuts in direction i. |
| Theorem 7, measures with densities | `TopComb.MultiNecklace.exists_fair_division_of_absolutelyContinuous` | proved | The same for absolutely continuous probability measures. |
| Theorem 4 | `TopComb.MultiNecklace.exists_fair_division_square` | proved | Two persons and the square, with m₁ vertical and m₂ horizontal cuts, m₁ + m₂ = n. |
| Section 6, signed measures | `TopComb.MultiNecklace.exists_fair_division_signedMeasure` | proved | The theorem for finite signed measures whose total variation vanishes on all hyperplanes perpendicular to the axes. |
| Lemma 1 | `TopComb.MultiNecklace.HasFairDivisions.mul` | proved | If fair divisions exist among k₁ and among k₂ persons, then they exist among k₁k₂ persons. |
| Theorem 5, products of simplices | `TopComb.MultiNecklace.exists_topologicalShelling` | proved-weaker | The cells of the space of labelled divisions can be ordered such that each cell meets the union of the preceding ones in a contractible set or in its boundary. The paper has all convex polytopes. |
| Corollary 1 and Theorem 3 | `TopComb.MultiNecklace.isConnBelow_configurationSpace` | proved | The space of labelled divisions with m_i cuts in direction i is (m_1 + … + m_d - 1)-connected. |
| Section 3, the action on the labels | `TopComb.MultiNecklace.ConfigurationSpace.eq_one_of_smul_eq` | proved | The action of a group on the space of divisions labelled by its elements is free. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MultiNecklace.exists_fair_division` | [Lean file](../../lib/TopComb/MultiNecklace/Main.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |
| `TopComb.MultiNecklace.exists_fair_division_of_absolutelyContinuous` | [Lean file](../../lib/TopComb/MultiNecklace/Main.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |
| `TopComb.MultiNecklace.exists_fair_division_square` | [Lean file](../../lib/TopComb/MultiNecklace/Main.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |
| `TopComb.MultiNecklace.exists_fair_division_signedMeasure` | [Lean file](../../lib/TopComb/MultiNecklace/Main.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |
| `TopComb.MultiNecklace.HasFairDivisions.mul` | [Lean file](../../lib/TopComb/MultiNecklace/FairDivision.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |
| `TopComb.MultiNecklace.exists_topologicalShelling` | [Lean file](../../lib/TopComb/MultiNecklace/Connectivity.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |
| `TopComb.MultiNecklace.isConnBelow_configurationSpace` | [Lean file](../../lib/TopComb/MultiNecklace/Connectivity.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |
| `TopComb.MultiNecklace.ConfigurationSpace.eq_one_of_smul_eq` | [Lean file](../../lib/TopComb/MultiNecklace/ConfigurationSpace.lean) | [Audit](../../lib/Audit/MultiNecklace.lean) |

## Differences from the paper

The proof of the necklace theorem uses divisions into successive slabs, which are parametrized by a
deleted join, and a theorem of Özaydin and Volovikov for prime powers k. The connectivity of the
space of divisions is proved separately.

In the shelling the cells are ordered by the number of labels different from a fixed one, in place
of the lexicographic order.

A continuous measure is read as a measure for which the hyperplanes perpendicular to the axes are
null sets.


## Not formalized

- Theorem 5 for polytopes that are not products of simplices.
- Proposition 1 on wedges of spheres and the remark on the Euler characteristic.
- The structure of a cell complex on the space of divisions and its dimension.

## Sources consulted

- arXiv:math/0610800v1 (full text)

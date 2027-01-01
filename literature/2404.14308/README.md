# Extensions of discrete Helly theorems for boxes

Timothy Edwards, Pablo Soberón, *Extensions of discrete Helly theorems for boxes*, arXiv (2024).

Source: arXiv:2404.14308 — https://arxiv.org/abs/2404.14308

Formalized in this collection; the authors of the paper were not involved.

By a theorem of Halman, finitely many axis-parallel boxes in d-dimensional space have a common point
in a given set S if this holds for any 2d of them. The paper gives versions with colors, with a
prescribed number of points of S, for measures, for matroids, for families in which only a positive
share of the subfamilies of size d + 1 or 2d meets in S, a (p, q)-theorem, and versions for H-convex
sets. All numbered results are formalized. Theorem 1.4 is proved with the further hypothesis that
each box contains a point of S, and Theorem 3.2 with the exponent 1/(2d) in place of 1/(2d − 1); in
both cases four intervals on the line show that the printed statement does not hold without the
change. Theorems 1.1 to 1.4, Corollaries 2.1 and 2.2, Definition 2.3, Lemma 2.4, Theorems 2.6 and
2.8, Theorems 3.1 to 3.3, Lemmas 4.2, 4.3 and 4.6, Theorem 4.4, and Definition 5.1 with Theorems 5.2
to 5.5 and the remarks after Theorem 5.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.DiscreteBoxes.colorfulHalman` | proved | Let 2d nonempty finite families of boxes be given such that any 2d boxes, one from each family, have at least n common points in S. Then the boxes of one of the families have at least n common points in S. |
| Theorem 2.8 | `TopComb.DiscreteBoxes.veryColorfulHalman` | proved | The same for several sets of points, each with its own number of points: one family satisfies all conditions. |
| Theorem 3.1 | `TopComb.DiscreteBoxes.isCollapsible_sNerve` | proved | For a finite family of boxes the complex of the subfamilies with a common point in S is (2d − 1)-collapsible. |
| Proof of Theorems 1.2 and 2.8 | `TopComb.DiscreteBoxes.exists_transversal_subset` | proved | Among 2d nonempty finite families of boxes there are a family and a choice of one box from each family such that the intersection of the chosen boxes lies in every box of this family. |
| Proof of Theorems 1.2 and 2.8, chains | `TopComb.DiscreteBoxes.ChainPresentation.exists_transversal_subset` | proved | The same for sets that are intersections of k conditions, if the conditions of each kind are ordered by inclusion and there are at least k families. |
| Theorem 3.1, chains | `TopComb.DiscreteBoxes.ChainPresentation.isCollapsible_sNerve` | proved | The complex of the subfamilies with a common point in S is (k − 1)-collapsible for finite families of such sets. |
| Section 3, nerve | `TopComb.DiscreteBoxes.mem_sNerve` | proved | A set of boxes is a face of the complex exactly if the boxes have a common point in S. |
| Theorem 1.1 | `TopComb.DiscreteBoxes.halman` | proved | If a finite family has at least 2d boxes and any 2d of them have a common point in S, then all boxes have a common point in S. |
| Theorem 2.6 | `TopComb.DiscreteBoxes.halman_of_le` | proved | The same with subfamilies of at most 2d boxes, for an arbitrary set S and families of any size. |
| Theorem 1.3 | `TopComb.DiscreteBoxes.fractionalHalman` | proved | For d ≥ 1 and α > 0 there is β > 0 such that, if at least α times the number of all (d + 1)-element subfamilies have a common point in S, then some point of S lies in at least β \|F\| boxes of the family F. |
| Theorem 1.4 | `TopComb.DiscreteBoxes.piercingHalman` | proved-weaker | For d + 1 ≤ q ≤ p there is c such that, if each box contains a point of S and among any p boxes some q have a common point in S, then at most c points of S meet every box. |
| Theorem 1.4, the hypothesis on single boxes | `TopComb.DiscreteBoxes.exists_intervals_piercing_obstruction` | proved | For d = 1, p = 4 and q = 3 the intervals [0, 2], [1, 4], [2, 4], [3, 4] and S = {3} satisfy the (p, q)-condition, and no subset of S meets [0, 2]. |
| Corollary 2.1 | `TopComb.DiscreteBoxes.quantitativeHalman` | proved | If any 2d boxes of a family with at least 2d members have at least n common points in S, then all boxes have at least n common points in S. |
| Corollary 2.2 | `TopComb.DiscreteBoxes.measureHalman` | proved | If any 2d boxes have an intersection of measure at least 1, then the intersection of all boxes has measure at least 1, for every measure. |
| Definition 2.3 | `TopComb.DiscreteBoxes.boxHull_eq_sInter` | proved | The box hull of a set, given by its coordinate ranges, is the intersection of all boxes that contain the set. |
| Lemma 2.4 | `TopComb.DiscreteBoxes.exists_mem_boxHull_sdiff` | proved | A set with at least 2d + 1 points, finite or not, has a point in the box hull of the other points. |
| Theorem 3.2 | `TopComb.DiscreteBoxes.fractionalHalman_two_mul` | proved-weaker | If at least α times the number of all 2d-element subfamilies have a common point in S, then at least (1 − (1 − α)^(1/(2d))) \|F\| boxes have a common point in S. |
| Theorem 3.2, the printed exponent | `TopComb.DiscreteBoxes.exists_intervals_fractional_obstruction` | proved | For d = 1 the intervals [0, 2], [1, 4], [2, 4], [3, 4] and S = {2, 3} have five of six pairs with a common point in S, but no point of S lies in more than three intervals. The printed exponent 1/(2d − 1) would require all four. |
| Theorem 3.3 | `TopComb.DiscreteBoxes.matroidHalman` | proved | For a matroid on the index set whose independent sets index boxes with a common point in S, there is a set T of indices of full rank whose complement has rank at most 2d − 1 and whose boxes have a common point in S. |
| Lemma 4.2 | `TopComb.DiscreteBoxes.exists_mem_boxHull_of_intermixed` | proved | If finitely many labeled points are 1/(2d)-box-intermixed with respect to their labels, then one of the points lies in the box hull of each label class. |
| Lemma 4.3 | `TopComb.DiscreteBoxes.intermixing` | proved | For r families of points of S indexed by a common set I, either a point of S lies in all their box hulls, or two of the families have disjoint box hulls after the second is restricted to at least \|I\|/(2d) indices. |
| Theorem 4.4 | `TopComb.DiscreteBoxes.weakColorfulHalman` | proved | For r ≥ 1 there is t such that, for d + 1 families of t boxes each, if every choice of one box from each family has a common point in S, then r boxes of one family have a common point in S. |
| Lemma 4.6 | `TopComb.DiscreteBoxes.exists_inter_or_disjoint_pairs` | proved | In a complete multipartite labeling by points of S, either r vertices of one part have box hulls with a common point of S, or a complete multipartite subhypergraph with q vertices in each part separates every r vertices of this part by two disjoint box hulls. |
| Theorem 5.2 | `TopComb.DiscreteBoxes.halman_hConvex` | proved | For an indexed family of k normals, if any k of at least k H-convex sets have a common point in S, then all of them have a common point in S. |
| Theorem 5.3 | `TopComb.DiscreteBoxes.colorfulHalman_hConvex` | proved | For k nonempty finite families of H-convex sets, if every choice of one set from each family has at least n common points in S, then the sets of one family have at least n common points in S. |
| After Theorem 5.3, measures | `TopComb.DiscreteBoxes.measureHalman_hConvex` | proved | The version of Corollary 2.2 for H-convex sets with k in place of 2d. |
| After Theorem 5.3, collapsibility | `TopComb.DiscreteBoxes.isCollapsible_sNerve_hConvex` | proved | The complex of the subfamilies of H-convex sets with a common point in S is (k − 1)-collapsible. |
| After Theorem 5.3, fractional version for k-tuples | `TopComb.DiscreteBoxes.fractionalHalman_card_hConvex` | proved | The version of Theorem 3.2 for H-convex sets with the exponent 1/k. |
| Theorem 5.4 | `TopComb.DiscreteBoxes.matroidHalman_hConvex` | proved | The version of Theorem 3.3 for H-convex sets with the bound k − 1. |
| Theorem 5.5 | `TopComb.DiscreteBoxes.fractionalHalman_hConvex` | proved | The version of Theorem 1.3 for H-convex sets: (d + 1)-tuples suffice, and β depends only on α, d and k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.DiscreteBoxes.colorfulHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Colorful.lean) | [Audit](../../lib/Audit/DiscreteBoxes.lean) |
| `TopComb.DiscreteBoxes.veryColorfulHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Colorful.lean) | [Audit](../../lib/Audit/DiscreteBoxes.lean) |
| `TopComb.DiscreteBoxes.isCollapsible_sNerve` | [Lean file](../../lib/TopComb/DiscreteBoxes/Collapse.lean) | [Audit](../../lib/Audit/DiscreteBoxes.lean) |
| `TopComb.DiscreteBoxes.exists_transversal_subset` | [Lean file](../../lib/TopComb/DiscreteBoxes/Colorful.lean) | [Audit](../../lib/Audit/DiscreteBoxes.lean) |
| `TopComb.DiscreteBoxes.ChainPresentation.exists_transversal_subset` | [Lean file](../../lib/TopComb/DiscreteBoxes/Colorful.lean) | [Audit](../../lib/Audit/DiscreteBoxes.lean) |
| `TopComb.DiscreteBoxes.ChainPresentation.isCollapsible_sNerve` | [Lean file](../../lib/TopComb/DiscreteBoxes/Collapse.lean) | [Audit](../../lib/Audit/DiscreteBoxes.lean) |
| `TopComb.DiscreteBoxes.mem_sNerve` | [Lean file](../../lib/TopComb/DiscreteBoxes/Collapse.lean) | [Audit](../../lib/Audit/DiscreteBoxes.lean) |
| `TopComb.DiscreteBoxes.halman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Helly.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.halman_of_le` | [Lean file](../../lib/TopComb/DiscreteBoxes/Helly.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.fractionalHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Fractional.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.piercingHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Fractional.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.exists_intervals_piercing_obstruction` | [Lean file](../../lib/TopComb/DiscreteBoxes/Intervals.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.quantitativeHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Helly.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.measureHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Helly.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.boxHull_eq_sInter` | [Lean file](../../lib/TopComb/DiscreteBoxes/Hull.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.exists_mem_boxHull_sdiff` | [Lean file](../../lib/TopComb/DiscreteBoxes/Hull.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.fractionalHalman_two_mul` | [Lean file](../../lib/TopComb/DiscreteBoxes/NerveBounds.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.exists_intervals_fractional_obstruction` | [Lean file](../../lib/TopComb/DiscreteBoxes/Intervals.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.matroidHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/NerveBounds.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.exists_mem_boxHull_of_intermixed` | [Lean file](../../lib/TopComb/DiscreteBoxes/Hull.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.intermixing` | [Lean file](../../lib/TopComb/DiscreteBoxes/Hull.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.weakColorfulHalman` | [Lean file](../../lib/TopComb/DiscreteBoxes/Fractional.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.exists_inter_or_disjoint_pairs` | [Lean file](../../lib/TopComb/DiscreteBoxes/Hull.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.halman_hConvex` | [Lean file](../../lib/TopComb/DiscreteBoxes/Helly.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.colorfulHalman_hConvex` | [Lean file](../../lib/TopComb/DiscreteBoxes/Helly.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.measureHalman_hConvex` | [Lean file](../../lib/TopComb/DiscreteBoxes/Helly.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.isCollapsible_sNerve_hConvex` | [Lean file](../../lib/TopComb/DiscreteBoxes/NerveBounds.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.fractionalHalman_card_hConvex` | [Lean file](../../lib/TopComb/DiscreteBoxes/NerveBounds.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.matroidHalman_hConvex` | [Lean file](../../lib/TopComb/DiscreteBoxes/NerveBounds.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |
| `TopComb.DiscreteBoxes.fractionalHalman_hConvex` | [Lean file](../../lib/TopComb/DiscreteBoxes/Fractional.lean) | [Audit](../../lib/Audit/DiscreteBoxesCompletion.lean) |

## Differences from the paper

The results are presented as new in the paper.

Theorem 1.4 as printed has no hypothesis on single boxes. If a box contains no point of S, then no
subset of S meets it, while the (p, q)-condition can still hold: for d = 1, p = 4 and q = 3 the
intervals [0, 2], [1, 4], [2, 4], [3, 4] and S = {3} are an example. The formal statement adds that
each box contains a point of S, and it gives at most c points, since S may have fewer than c points.

Theorem 3.2 prints β = 1 − (1 − α)^(1/(2d − 1)). For d = 1 this is β = α. The intervals [0, 2], [1,
4], [2, 4], [3, 4] with S = {2, 3} have α = 5/6, so the printed statement asks for four intervals
with a common point of S; no point of S lies in more than three. The formal statement has the
exponent 1/(2d), which is what the fractional Helly theorem of Kalai gives for (2d − 1)-collapsible
complexes.

Lemma 4.3 introduces S as another set of points. The formal statement takes all points of the
families from S, as in the application in the proof of Theorem 1.3. In the second alternative only
one of the two families is restricted to the subset of indices, which is a stronger conclusion.

The text of Theorems 1.2 and 2.8 takes the index of the color from [n], where n is a number of
points in Theorem 1.2. The formal statement takes it from the 2d colors, as in the printed proof.
For d = 1, n = 1, S = {0, 1} the families {[0, 0], [1, 1]} and {[0, 1]} satisfy the hypothesis, and
only the second has a common point in S. In Theorem 5.3 the printed range is [n], and the formal
statement uses the k color classes. In Lemma 4.3 the intersection in alternative (1) is read over
all r families.

The families in Theorems 1.2, 2.8 and 5.3 are nonempty. In the paper this is implicit.

The set S is arbitrary in all statements; the paper takes a finite or discrete set in several of
them. The boxes are products of arbitrary intervals, and boxes may be repeated. In Theorems 1.1, 5.2
and Corollaries 2.1 and 2.2 the family has at least 2d or k members. The measure results hold for
every measure, without absolute continuity or finiteness. The matroid conclusions also give a set of
full rank.

In Section 5 the normals of H-convex sets form an arbitrary finite indexed family of vectors. Unit
length and the condition that they do not lie in a closed half sphere are not needed.

The formal proof of Theorems 1.2 and 2.8 chooses for each of the 2d directions a box with the
strongest condition among the colors that are left. The paper takes a choice of 2d − 1 boxes that
maximizes the first points of S in the lexicographic order.

In the proof of Theorem 3.1 both arguments remove the points of S one after the other. The paper
uses one collapse for each point. The formal proof uses a sequence of collapses, because several
minimal subfamilies can have this point as their only common point in S. For S = {0, 1} and the
intervals [1, 1] and [1, 2] each interval alone is such a subfamily for the point 1.

For Theorems 1.3, 1.4 and 5.5 the formal proof bounds the Radon number of boxes on S and uses an
abstract fractional Helly theorem for families with bounded dual VC dimension. The paper follows
Bárány and Matoušek with Lemmas 4.2, 4.3 and 4.6, Theorem 4.4 and the theorem of Erdős and
Simonovits. Lemmas 4.2, 4.3 and 4.6 and Theorem 4.4 are formalized as separate statements.


## Not formalized

- The theorem of Erdős and Simonovits (Theorem 4.5), which is cited, as a separate statement.
- Proposition 2.7, the derivation of Lemma 2.4 from Theorem 1.1, as a separate implication. Lemma
  2.4 is proved by its argument.
- The remark on the sharpness of Lemma 2.4, the example showing that d-tuples do not suffice in
  Theorem 1.3, and the remark on homothetic simplices in Section 5.

## Sources consulted

- arXiv:2404.14308v1 (full text)

# What makes a neural code convex?

Carina Curto, Elizabeth Gross, Jack Jeffries, Katherine Morrison, Mohamed Omar, Zvi Rosen, Anne
Shiu, Nora Youngs, *What makes a neural code convex?*, SIAM Journal on Applied Algebra and Geometry
1(1), 222–238 (2017).

Source: arXiv:1508.00150 — https://arxiv.org/abs/1508.00150

Formalized in this collection; the authors of the paper were not involved.

Characterizes neural codes without local obstructions; for every simplicial complex there is a
unique minimal code with no local obstructions. Codes that contain all intersections of facets are
convex, and these are the convex codes on at most four neurons. Theorem 1.3, Lemma 1.4, Corollary
1.6, Propositions 1.7 and 1.8, Lemma 2.5, Proposition 2.6 and parts of Supplementary Texts S1 and
S3.

Formalization: Paper package 1803.11516 (NeuralCodes).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `NeuralCodes.theorem_1_3` | proved | For every simplicial complex K there is a unique code D with ∅ ∈ D and simplicial complex K such that a code C ∋ ∅ with complex K has no local obstruction iff D ⊆ C. The code is K’s nonempty faces with noncontractible link, together with ∅, as in the printed “Moreover”. |
| Lemma 1.4 | `NeuralCodes.lemma_1_4` | proved | Every nonempty word of the minimal code lies in some facet and is the intersection of the facets containing it. |
| Corollary 1.6 | `NeuralCodes.Code.IsMaxInterComplete.locallyGood` | proved | A max-intersection-complete code has no local obstruction. |
| Proposition 1.7 | `NeuralCodes.isConvex_iff_isMaxInterComplete` | proved | For n ≤ 4 a code is convex iff it is max-intersection-complete. |
| Proposition 1.7 (no local obstruction) | `NeuralCodes.locallyGood_iff_isMaxInterComplete` | proved | For n ≤ 4 a code has no local obstruction iff it is max-intersection-complete. |
| Proposition 1.8 | `NeuralCodes.Code.IsMaxInterComplete.isConvex` | proved | Max-intersection-complete codes are convex. |
| Proposition 1.8 (dimension) | `NeuralCodes.Code.IsMaxInterComplete.exists_realization` | proved | With k facets there is an open convex realization in ℝ^(k+1). |
| Lemma 2.5 | `NeuralCodes.exists_realization_two` | proved | A code with ∅ and a unique maximal word is realized by open convex sets in the plane. |
| Proposition 2.6 | `NeuralCodes.exists_realization_two_of_disjoint` | proved | A code with ∅ and pairwise disjoint facets is realized by open convex sets in the plane. |
| Supplementary Text S1 (minimal code) | `NeuralCodes.minimumCode_eq_maxIntersections` | proved | For n ≤ 4 the minimal code consists of ∅ and the intersections of facets. |
| Supplementary Text S1 (last proposition) | `NeuralCodes.isConvex_iff_of_minimumCode_eq` | proved | If the minimal code consists of all intersections of facets, convexity and max-intersection-completeness agree. |
| Supplementary Text S3 (k-dimensional faces) | `NeuralCodes.lt_of_isConvexRealizable` | proved | If every k + 1 neurons lie in a common word and the full word is missing, a realization by convex sets has dimension greater than k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NeuralCodes.theorem_1_3` | [Lean file](../../papers/1803.11516/NeuralCodes/MinimumCode.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.lemma_1_4` | [Lean file](../../papers/1803.11516/NeuralCodes/MinimumCode.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.Code.IsMaxInterComplete.locallyGood` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.isConvex_iff_isMaxInterComplete` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.locallyGood_iff_isMaxInterComplete` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.Code.IsMaxInterComplete.isConvex` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.Code.IsMaxInterComplete.exists_realization` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.exists_realization_two` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.exists_realization_two_of_disjoint` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.minimumCode_eq_maxIntersections` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.isConvex_iff_of_minimumCode_eq` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.lt_of_isConvexRealizable` | [Lean file](../../papers/1803.11516/NeuralCodes/MaxIntersection.lean) | [Audit](../../papers/1803.11516/Audit.lean) |

## Differences from the paper

Local obstructions are the combinatorial ones of Chen–Frick–Shiu (arXiv:1803.11516, Definition
2.14). The paper defines them through RF relationships of a realization, which additionally require
U_σ ∩ U_i ≠ ∅ for i ∈ τ; pair by pair the notions differ, but “no local obstruction” is equivalent
under both (Proposition 4.8 of the paper; proposition_2_18 of 1803.11516).

Codes contain the empty word throughout, including in the uniqueness range, as the paper always
assumes (§1.1).

The explicit description of the minimal code holds by definition of minimumCode.

The paper takes Proposition 1.8 from Cruz, Giusti, Itskov and Kronholm. The Lean proof cuts a ball
by half-spaces and assigns the caps to the intersections of facets.


## Not formalized

- The part of the minimal code that is detected by reduced homology and its description by Betti
  numbers (Hochster’s formula).
- The bound from the fractional Helly theorem in Supplementary Text S3.
- The tables of codes on at most four neurons and the examples.

## Sources consulted

- https://arxiv.org/abs/1508.00150v4 (TeX and PDF of v4: Theorem 1.3, Lemma 1.4, Corollary 1.6,
  Propositions 1.7 and 1.8, Lemma 2.5, Proposition 2.6, Supplementary Texts S1 and S3)
- Bibliography of arXiv:1803.11516 (journal reference)

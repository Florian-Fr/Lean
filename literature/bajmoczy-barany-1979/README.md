# On a common generalization of Borsuk's and Radon's theorem

E. G. Bajmóczy, I. Bárány, *On a common generalization of Borsuk's and Radon's theorem*, Acta
Mathematica Academiae Scientiarum Hungaricae 34(3–4), 347–350 (1979).

Source: doi:10.1007/BF01896131 — https://doi.org/10.1007/BF01896131

Formalized in this collection; the authors of the paper were not involved.

Generalizes Borsuk–Ulam and Radon to convex polytope boundaries and opposite support faces; extends
to compact convex bodies and set-valued maps. Theorems 1–4 for polytopes, convex bodies and
set-valued maps, and the corollary on facets for simplices.

Formalization: TopComb and paper package papers/2309.14539 (ColorfulBU); AI coding agents under the
direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.exists_disjoint_exposed_faces` | proved | A continuous map from the boundary of a (d+1)-dimensional polytope to ℝᵈ maps points of two disjoint faces to one point; the faces are the two support faces of a linear functional. |
| Theorems 2, 2′ and 3 | `TopComb.exists_opposite_points` | proved | A continuous map from the boundary of a compact convex set of dimension d + 1 to ℝᵈ identifies two points at which some nonzero linear functional attains its maximum and its minimum. |
| Theorem 4 | `TopComb.exists_opposite_points_setValued` | proved | The same for upper semicontinuous maps with nonempty compact convex values: the values at two opposite points intersect. |
| Corollary on the images of the facets, for simplices | `TopComb.exists_mem_image_facets` | proved | The images of the facets of a (d+1)-simplex under a continuous map from its boundary to ℝᵈ have a common point. |
| Theorem 1 (simplex case) | `ColorfulBU.theorem_4_1` | proved-weaker | Continuous map Δ_{d+1}→R^d admits complementary disjoint faces with meeting images. Original Theorem 1 instead permits all full-dimensional (d+1)-polytopes and a map on the boundary only. |
| Theorem 1 (simplex case), as the case r = 2 of the topological Tverberg theorem | `TopComb.topological_tverberg` | proved-weaker | With r = 2 (a prime power): every map (Fin (d+2) → ℝ) → ℝ^d continuous on Δ_{d+1} has two nonempty disjoint faces whose images meet. There is no separate library statement for r = 2. |
| Theorem 1 (simplex case), as in Matoušek, Theorem 5.1.2 | `UsingBorsukUlam.theorem_5_1_2` | proved-weaker | Topological Radon theorem for every d ≥ 0: a map continuous on Δ_{d+1} has disjoint nonempty faces F₁, F₂ with f(F₁) ∩ f(F₂) ≠ ∅. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_disjoint_exposed_faces` | [Lean file](../../lib/TopComb/Convex/OppositePoints.lean) | [Audit](../../lib/Audit/OppositePoints.lean) |
| `TopComb.exists_opposite_points` | [Lean file](../../lib/TopComb/Convex/OppositePoints.lean) | [Audit](../../lib/Audit/OppositePoints.lean) |
| `TopComb.exists_opposite_points_setValued` | [Lean file](../../lib/TopComb/Convex/OppositePoints.lean) | [Audit](../../lib/Audit/OppositePoints.lean) |
| `TopComb.exists_mem_image_facets` | [Lean file](../../lib/TopComb/Convex/OppositePoints.lean) | [Audit](../../lib/Audit/OppositePoints.lean) |
| `ColorfulBU.theorem_4_1` | [Lean file](../../papers/2309.14539/ColorfulBU/Simplex.lean) | [Audit](../../papers/2309.14539/Audit.lean) |
| `TopComb.topological_tverberg` | [Lean file](../../lib/TopComb/Tverberg/Tverberg.lean) | [Audit](../../lib/Audit/Tverberg.lean) |
| `UsingBorsukUlam.theorem_5_1_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter5.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter5.lean) |

## Differences from the paper

The statements follow the description of Theorems 1–4 in an earlier comparison with the printed
paper; the wording of these declarations has not been compared with the print.

The domain is a compact convex set in a real vector space of finite dimension greater than that of
the target; Theorem 1 asks for a polytope with interior points, given as the convex hull of a finite
set.

ColorfulBU.theorem_4_1 is the strongest of the simplex forms: the two faces are complementary.


## Not formalized

- The corollary on facets for polytopes other than simplices, if the paper states it in this
  generality.

## Sources consulted

- https://www.renyi.hu/~barany/cikkek/2.pdf (original printed Theorems 1–4, pp. 347–350)
- https://link.springer.com/article/10.1007/BF01896131
- J. Matoušek, Using the Borsuk–Ulam Theorem, Theorem 5.1.2 (topological Radon theorem, attributed
  to this paper)
- https://arxiv.org/abs/1605.05141 (Skopenkov, §1.1)

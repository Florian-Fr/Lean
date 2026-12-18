# On a common generalization of Borsuk's and Radon's theorem

E. G. Bajmóczy, I. Bárány, *On a common generalization of Borsuk's and Radon's theorem*, Acta
Mathematica Academiae Scientiarum Hungaricae 34(3–4), 347–350 (1979).

Source: doi:10.1007/BF01896131 — https://doi.org/10.1007/BF01896131

Formalized in this collection; the authors of the paper were not involved.

Generalizes Borsuk–Ulam and Radon to convex polytope boundaries and opposite support faces; extends
to compact convex bodies and set-valued maps. Only the topological Radon theorem for a simplex, a
special case of Theorem 1, is formalized.

Formalization: Paper package papers/2309.14539 (ColorfulBU), AI coding agents under the direction of
Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (simplex case) | `ColorfulBU.theorem_4_1` | proved-weaker | Continuous map Δ_{d+1}→R^d admits complementary disjoint faces with meeting images. Original Theorem 1 instead permits all full-dimensional (d+1)-polytopes and a map on the boundary only. |
| Theorem 1 (simplex case), as the case r = 2 of the topological Tverberg theorem | `TopComb.topological_tverberg` | proved-weaker | With r = 2 (a prime power): every map (Fin (d+2) → ℝ) → ℝ^d continuous on Δ_{d+1} has two nonempty disjoint faces whose images meet. There is no separate library statement for r = 2. |
| Theorem 1 (simplex case), as in Matoušek, Theorem 5.1.2 | `UsingBorsukUlam.theorem_5_1_2` | proved-weaker | Topological Radon theorem for every d ≥ 0: a map continuous on Δ_{d+1} has disjoint nonempty faces F₁, F₂ with f(F₁) ∩ f(F₂) ≠ ∅. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulBU.theorem_4_1` | [Lean file](../../papers/2309.14539/ColorfulBU/Simplex.lean) | [Audit](../../papers/2309.14539/Audit.lean) |
| `TopComb.topological_tverberg` | [Lean file](../../lib/TopComb/Tverberg/Tverberg.lean) | [Audit](../../lib/Audit/Tverberg.lean) |
| `UsingBorsukUlam.theorem_5_1_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter5.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter5.lean) |

## Differences from the paper

The survey's attribution of a simplex theorem is narrower than the primary paper; Theorem 1 is for
arbitrary polytopes. Lean requires continuity on the full simplex rather than just boundary
(extension to Euclidean target is possible), and does not provide general opposite-face/point
statements.

Of the three simplex forms, ColorfulBU.theorem_4_1 is the strongest: the two faces are
complementary, spanned by a set J of vertices and by its complement, with points x, y in them and f
x = f y.


## Not formalized

- Theorem 1 for arbitrary polytopes; Theorems 2 and 2′ on opposite faces/points; Theorem 3 for
  arbitrary compact convex C with interior; Theorem 4 for upper semicontinuous compact-convex-valued
  maps; corollary on simultaneous intersection of images of facets not separately mapped.

## Sources consulted

- https://www.renyi.hu/~barany/cikkek/2.pdf (original printed Theorems 1–4, pp. 347–350)
- https://link.springer.com/article/10.1007/BF01896131
- J. Matoušek, Using the Borsuk–Ulam Theorem, Theorem 5.1.2 (topological Radon theorem, attributed
  to this paper)
- https://arxiv.org/abs/1605.05141 (Skopenkov, §1.1)

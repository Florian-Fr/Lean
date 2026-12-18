# A generalization of Carathéodory's theorem

I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Mathematics 40(2–3), 141–152
(1982).

Source: doi:10.1016/0012-365X(82)90115-7 — https://doi.org/10.1016/0012-365X(82)90115-7

Formalized in this collection; the authors of the paper were not involved.

Colorful Carathéodory theorem, with additional consequences in convex geometry. Theorem 2.1 in the
finite-set, origin-centered form.

Formalization: papers/1710.07722.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `ColorfulKomiya.theorem_3_1` | proved | For k+1 finite sets X_i in ℝᵏ with 0 in every convex hull, selects one x_i from each with 0 in the hull of the selections. The printed sets can be arbitrary and the point a arbitrary; ordinary Carathéodory reduces each set to finite and translation sends a to 0. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.theorem_3_1` | [Lean file](../../papers/1710.07722/ColorfulKomiya/ColorfulCaratheodory.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

The Lean statement has finite input sets and normalizes a=0. Generality in the paper is recovered by
translation and ordinary Carathéodory; no separate wrapper was located.

The finite-set form is the one stated in Theorem 3.1 of arXiv:1710.07722, where it is derived from
the colorful polytopal KKMS theorem of that paper; the introduction there states the theorem for
arbitrary subsets.


## Not formalized

- Other main results in Section 2, sharpness example, and applications in Sections 3–6 not mapped.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/0012365X82901157/pdf#page=1 (Theorem 2.1, p.
  141)
- https://www.sciencedirect.com/science/article/pii/0012365X82901157
- https://arxiv.org/abs/1710.07722 (Theorem 3.1 and introduction, restatement attributed to the
  paper)

# KKM meets colorful Carathéodory

Alexander Polyanskii, *KKM meets colorful Carathéodory*, arXiv preprint (v1, 16 October 2026).

Source: arXiv:2610.22829 — https://arxiv.org/abs/2610.22829

Formalized in this collection; the authors of the paper were not involved.

New proofs of Bárány's colorful Carathéodory theorem and of the very colorful Carathéodory theorem
through a triangulation and the classical KKM lemma. Theorem 2 (the colorful Carathéodory theorem,
due to Bárány), for arbitrary sets.

Formalization: Paper package 1710.07722 (ColorfulKomiya); the statement is Bárány's, credited here
as the paper's Theorem 2, and the proof is Frick–Zerbib's.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `ColorfulKomiya.colorful_caratheodory_sets` | proved | If a point z lies in the convex hull of each of d+1 arbitrary subsets X_i of ℝ^d, there are x_i ∈ X_i with z in the convex hull of the x_i; repeated points and infinite sets are allowed, as the introduction of the paper remarks. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.colorful_caratheodory_sets` | [Lean file](../../papers/1710.07722/ColorfulKomiya/ArbitraryColors.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

The theorem is Bárány's (record barany-1982), as the paper says; the paper's contribution is a new
proof. The Lean proof is not the paper's triangulation argument: it translates z to 0, takes finite
Carathéodory witnesses for each color and applies Theorem 3.1 of arXiv:1710.07722, derived from
Frick–Zerbib's colorful KKMS theorem. Only the conclusion is credited.


## Not formalized

- Theorem 4 (the very colorful Carathéodory theorem) and the triangulation proof are not formalized.

## Sources consulted

- https://arxiv.org/abs/2610.22829v1 (TeX of v1: Theorem 2 and the introduction, which states that
  the results remain true for infinite sets; Theorem 4 in the last section; read on 2026-12-21)

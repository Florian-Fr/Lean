# Rips complexes as nerves and a Functorial Dowker-Nerve Diagram

Žiga Virk, *Rips complexes as nerves and a Functorial Dowker-Nerve Diagram*, Mediterranean Journal
of Mathematics 18(2) (2021).

Source: arXiv:1906.04028 — https://arxiv.org/abs/1906.04028

Formalized in this collection; the authors of the paper were not involved.

Rips complexes are homotopy equivalent to nerves of suitable covers; a functorial Dowker–nerve
diagram. Theorem 3.9 (open and closed scales).

Formalization: Paper package 2206.08812 (VietorisThickening) with the TopComb Dowker duality
(lib/TopComb/Nerve/Dowker.lean).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.9 (strict scale) | `VietorisThickening.virk_theorem_3_9_lt_support` | proved | If a nonempty finite σ ⊆ X lies in a member of the family U exactly when diam σ < r, then for r > 0 the strict Rips complex and the nerve of the nonempty members have homotopy equivalent realizations. |
| Theorem 3.9 (closed scale) | `VietorisThickening.virk_theorem_3_9_le_support` | proved | The same with diam σ ≤ r, for r ≥ 0. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `VietorisThickening.virk_theorem_3_9_lt_support` | [Lean file](../../papers/2206.08812/VietorisThickening/RipsNerve.lean) | [Audit](../../papers/2206.08812/Audit.lean) |
| `VietorisThickening.virk_theorem_3_9_le_support` | [Lean file](../../papers/2206.08812/VietorisThickening/RipsNerve.lean) | [Audit](../../papers/2206.08812/Audit.lean) |

## Differences from the paper

The cover hypothesis is implied (singletons have diameter 0); the closed version also allows r = 0.

The nerve keeps repeated nonempty members as separate vertices and drops empty ones (Definition 3.4,
Remark 3.3); realizations carry the weak topology, as in the paper.

The printed closed half of Theorem 3.9 says “some element of U” where U′ is meant; it is read as U′.

The proof is Dowker duality for arbitrary vertex types (lib/TopComb/Nerve/Dowker.lean), the paper's
argument.


## Not formalized

- The functorial Dowker–nerve diagram of §5 is not formalized.

## Sources consulted

- https://arxiv.org/abs/1906.04028 (TeX e-print: Definitions 3.4–3.8, Remark 3.3 and Theorem 3.9;
  read on 2026-12-21)
- Bibliography of arXiv:2512.23108 (journal reference)

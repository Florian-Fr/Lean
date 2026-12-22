# A simple proof of the Borsuk–Ulam theorem for Z_p-actions

Mahender Singh, *A simple proof of the Borsuk–Ulam theorem for Z_p-actions*, Topology Proceedings 36
(2010), 249–253.

Source: arXiv:1008.1134 — https://arxiv.org/abs/1008.1134

Formalized in this collection; the authors of the paper were not involved.

If Sⁿ and Sᵐ carry free ℤ_p-actions and there is an equivariant map Sⁿ → Sᵐ, then n ≤ m. The
Borsuk–Ulam theorem for free ℤ_p-actions (the paper's main statement).

Formalization: TopComb library (lib/TopComb/Dimension/FreeSphereMaps.lean); the conclusion is
credited to the paper, the proof is Dold's.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Borsuk–Ulam theorem for ℤ_p-actions (unnumbered in the arXiv text) | `TopComb.le_of_free_cyclic_sphere_map` | proved | For p prime and arbitrary continuous free actions of ℤ/p on Sⁿ and Sᵐ (not necessarily linear), an equivariant map Sⁿ → Sᵐ forces n ≤ m. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.le_of_free_cyclic_sphere_map` | [Lean file](../../lib/TopComb/Dimension/FreeSphereMaps.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

The source freeness hypothesis is kept to match the printed statement but is not used;
TopComb.le_of_equivariantMap_sphere proves the inequality for every nontrivial finite group acting
freely on the target.

The proof is Dold's (through covering dimension and connectivity), not the paper's cohomological
lifting argument; the paper's contribution is its proof, so only the conclusion is credited.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/1008.1134v1 (TeX of v1, 6 August 2010: the unnumbered “Borsuk–Ulam Theorem”;
  journal reference on the abstract page; read on 2026-12-21)

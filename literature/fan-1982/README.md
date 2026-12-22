# Evenly distributed subsets of Sⁿ and a combinatorial application

K. Fan, *Evenly distributed subsets of Sⁿ and a combinatorial application*, Pacific Journal of
Mathematics 98(2), 323–325 (1982).

Source: https://msp.org/pjm/1982/98-2/pjm-v98-n2-p06-s.pdf — https://msp.org/pjm/1982/98-2/pjm-v98-n2-p06-s.pdf

Formalized in this collection; the authors of the paper were not involved.

An evenly distributed family on the sphere forces an alternating selection in strictly increasing
colors. Both numbered theorems.

Formalization: FanCovering, paper package 2509.07247.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 323 | `FanCovering.theorem_1` | proved | Every open hemisphere contains a member of the family of nonempty closed sets. If no open hemisphere contains A ∪ (−B) for two members of one class, m ≥ n + 2 and n + 2 increasing classes admit representatives in one open hemisphere after alternating signs. |
| Theorem 2, p. 324 | `FanCovering.theorem_2` | proved | For a finite set of size at least 2k + n, an intersecting coloring of its k-subsets has m ≥ n + 2. In a selection from n + 2 increasing classes the odd and even unions are disjoint. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FanCovering.theorem_1` | [Lean file](../../papers/2509.07247/FanCovering/EvenDistribution.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `FanCovering.theorem_2` | [Lean file](../../papers/2509.07247/FanCovering/EvenDistribution.lean) | [Audit](../../papers/2509.07247/Audit.lean) |

## Differences from the paper

Both statements have n,m ≥ 1 and Theorem 2 has k ≥ 1. The paper already uses finitely many ordered
classes 1 through m. Lean numbers them from zero, so even indices in the first selection carry the
minus sign. Empty color classes are harmless. For equal arguments the first prohibition is automatic
by antipodality and the second by k ≥ 1.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://msp.org/pjm/1982/98-2/pjm-v98-n2-p06-s.pdf (Theorems 1 and 2, pp. 323–324)

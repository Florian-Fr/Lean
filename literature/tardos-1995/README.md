# Transversals of 2-intervals, a topological approach

Gábor Tardos, *Transversals of 2-intervals, a topological approach*, Combinatorica 15(1), 123–134
(1995).

Source: doi:10.1007/BF01294464 — https://doi.org/10.1007/BF01294464

Formalized in this collection; the authors of the paper were not involved.

Sharp transversal bound for separated 2-intervals. The upper bound τ≤2ν from the d=2 separated
d-interval theorem.

Formalization: Paper package 1710.07722.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 (upper bound) | `ColorfulKomiya.theorem_1_2_sep` | proved-weaker | For d=2 this bound gives 2ν points for a finite separated family. Tardos’s Theorem 1.2 states the maximum f(2,k)=2k, including sharpness. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.theorem_1_2_sep` | [Lean file](../../papers/1710.07722/ColorfulKomiya/Separated.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

The Lean statement is a universal upper bound for finite families with matching number at most ν,
rather than an equality for the extremal function.


## Not formalized

- Sharpness constructions and topological Theorem 3.1 not mapped.

## Sources consulted

- https://www.renyi.hu/~tardos/2int.pdf (Theorem 1.2)
- https://combinatorica.hu/issues.htm

# A Generalized Kneser Conjecture

K. S. Sarkaria, *A Generalized Kneser Conjecture*, Journal of Combinatorial Theory, Series B 49,
236–240 (1990).

Source: doi:10.1016/0095-8956(90)90029-Y — https://doi.org/10.1016/0095-8956(90)90029-Y

Formalized in this collection; the authors of the paper were not involved.

Generalizes the chromatic theorem from pairwise disjoint subsets to j-wise disjoint tuples, with a
sharp threshold. The j=2 special case currently matched; the j-wise form is not established by this
comparison.

Formalization: TopComb; AI coding agents under the direction of Florian Frick..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (1.1), j=2 | `TopComb.familyChromatic_kSets` | proved | Paper assumes N(j−1)−1≥M(p−1)+p(S−1), yielding a monochromatic j-wise disjoint tuple of p S-subsets; when j=2, the Lean exact chromatic formula at n=N, r=p, k=S implies this threshold and sharpness. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.familyChromatic_kSets` | [Lean file](../../lib/TopComb/Kneser/AlmostBounds.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

The printed result is for j-wise disjointness (intersection of every j members empty). The matched
proof is only j=2; the survey's cited minimal-nonface/embedding statements do not by themselves
establish the printed general j-wise coloring theorem.

Lange–Ziegler §5 show that the reduction to prime uniformity needs a further argument when the
largest prime factor is not greater than j−1, so the general theorem is stated here with that
qualification; the j=2 case has no such restriction. The statement needs care over multiset versus
set-valued tuples.


## Not formalized

- Theorem (1.1) for j>2 and the j>2 sharpness construction of §3.3 not matched. Sarkaria's Z2 index
  inequality is a distinct result as presented in Matoušek; citation to this paper for it needs
  verification.

## Sources consulted

- https://kssarkaria.org/docs/GeneralizedKneser.pdf (Theorem (1.1), §3.3)
- https://arxiv.org/pdf/math/0504607 (Lange–Ziegler, On generalized Kneser hypergraph colorings, §5,
  explaining the limitation of the proof in Sarkaria §3.2)

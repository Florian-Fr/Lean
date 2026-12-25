# Tverberg partitions and Borsuk–Ulam theorems

K. S. Sarkaria, *Tverberg partitions and Borsuk–Ulam theorems*, Pacific Journal of Mathematics
196(1), 231–241 (2000).

Source: Pacific J. Math. 196 (2000), no. 1, 231–241 — https://msp.org/pjm/2000/196-1/pjm-v196-n1-p11-s.pdf

Formalized in this collection; the authors of the paper were not involved.

Studies the real representations E of a finite group G, dim E = N, for which every continuous G-map
from the join of N + 1 copies of G to E has a zero, and derives Tverberg-type theorems. 2.4, 2.5,
Theorems 2–5, 2.8.3 and 2.9.1; Theorems 2 and 5 in terms of equivariant maps.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| 2.4, linear Borsuk–Ulam theorem, p. 235 | `TopComb.exists_zero_of_affine_groupDeletedJoin` | proved | For every finite group G and representation without nonzero fixed vectors, an affine G-map from the join has a zero. |
| 2.5, p. 235 (Liulevicius, Dold) | `TopComb.hasBorsukUlamProperty_of_free` | proved | If G ≠ 1 acts freely on E ∖ 0, then E has the Borsuk–Ulam property. |
| Theorem 2 (2.6.3), p. 237 | `TopComb.WeightSphere.hasBorsukUlamProperty_rep_iff` | proved | The complex representation of ℤ/m with weights l₁, …, l_n, n ≥ 1, has the Borsuk–Ulam property if and only if m does not divide l₁ ⋯ l_n. |
| Theorem 3 (2.8.1), p. 239 | `TopComb.topological_tverberg` | proved | The topological Tverberg theorem for prime powers. |
| Theorem 4 (2.8.2), p. 239 | `TopComb.hasBorsukUlamProperty_of_elementaryAbelian` | proved | Representations of (ℤ/p)^k without nonzero fixed vectors have the Borsuk–Ulam property. |
| 2.8.3, p. 239 | `TopComb.finrank_le_of_sphereMap` | proved | If there is a continuous equivariant map S(F) → S(E) for representations of (ℤ/p)^k and E has no nonzero fixed vectors, then dim F ≤ dim E. |
| 2.9.1, p. 240 | `TopComb.exists_ne_zero_of_not_isPrimePow_card` | proved | If \|G\| is not a prime power, there is a continuous G-map from the join to the reduced regular representation without zeros. |
| Theorem 5 (2.9.3), p. 240 | `TopComb.hasBorsukUlamProperty_wsub_iff` | proved-weaker | For q ≥ 2 the representation of the symmetric group Σ_q used for the Tverberg theorem has the Borsuk–Ulam property if and only if q is a prime power. The printed statement concerns its Euler class. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_zero_of_affine_groupDeletedJoin` | [Lean file](../../lib/TopComb/Kneser/CompleteBox.lean) | [Audit](../../lib/Audit/JoinRepresentation.lean) |
| `TopComb.hasBorsukUlamProperty_of_free` | [Lean file](../../lib/TopComb/Volovikov/JoinRepresentation.lean) | [Audit](../../lib/Audit/JoinRepresentation.lean) |
| `TopComb.WeightSphere.hasBorsukUlamProperty_rep_iff` | [Lean file](../../lib/TopComb/Volovikov/CyclicRepresentation.lean) | [Audit](../../lib/Audit/RepresentationJoins.lean) |
| `TopComb.topological_tverberg` | [Lean file](../../lib/TopComb/Tverberg/Tverberg.lean) | [Audit](../../lib/Audit/Tverberg.lean) |
| `TopComb.hasBorsukUlamProperty_of_elementaryAbelian` | [Lean file](../../lib/TopComb/Volovikov/JoinRepresentation.lean) | [Audit](../../lib/Audit/JoinRepresentation.lean) |
| `TopComb.finrank_le_of_sphereMap` | [Lean file](../../lib/TopComb/Volovikov/JoinRepresentation.lean) | [Audit](../../lib/Audit/JoinRepresentation.lean) |
| `TopComb.exists_ne_zero_of_not_isPrimePow_card` | [Lean file](../../lib/TopComb/Volovikov/JoinRepresentationComposite.lean) | [Audit](../../lib/Audit/RepresentationJoins.lean) |
| `TopComb.hasBorsukUlamProperty_wsub_iff` | [Lean file](../../lib/TopComb/Volovikov/JoinRepresentationComposite.lean) | [Audit](../../lib/Audit/RepresentationJoins.lean) |

## Differences from the paper

The join E_N(G) is the deleted join groupDeletedJoin G (Fin (N+1)).

Theorem 2 is stated for the representation in diagonal form, with weights in ℤ/m; the paper uses the
multiplicities m_ℓ of ω^ℓ.

Theorem 5 is stated in the paper for the Euler class; by its Theorem 1 this is equivalent to the
statement on equivariant maps for the join.

Theorem 2 is proved by the degrees of equivariant maps to spheres instead of Chern classes.


## Not formalized

- Theorem 1 (2.6.2): the Borsuk–Ulam property holds if and only if the Euler class in H^N(G; Ẑ) with
  twisted coefficients is nonzero; hence the formulations of Theorems 2 and 5 by characteristic
  classes.

## Sources consulted

- https://msp.org/pjm/2000/196-1/pjm-v196-n1-p11-s.pdf (printed paper, pp. 231–241; 2.4, 2.5,
  Theorems 1–5, 2.8.3, 2.9.1)

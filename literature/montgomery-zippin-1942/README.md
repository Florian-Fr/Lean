# A theorem on Lie groups

Deane Montgomery, Leo Zippin, *A theorem on Lie groups*, Bulletin of the American Mathematical
Society 48(6), 448–452 (1942).

Source: doi:10.1090/S0002-9904-1942-07699-3 — https://doi.org/10.1090/S0002-9904-1942-07699-3

Formalized in this collection; the authors of the paper were not involved.

Nearby compact subgroups of a Lie group are subconjugate to a given compact subgroup. Theorem 1 and
its Corollary for compact ambient Lie groups.

Formalization: TopComb and Bredon book.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 448, and Corollary, p. 451 | `TopComb.subconjugateNear_of_lieGroup` | proved-weaker | Given any identity neighborhood U and a closed subgroup H, there is an identity neighborhood W ⊆ U such that each subgroup K ⊆ WH satisfies u⁻¹Ku ⊆ H for some u ∈ U. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.subconjugateNear_of_lieGroup` | [Lean file](../../lib/TopComb/TransformationGroups/SliceTheorem.lean) | [Audit](../../lib/Audit/SliceTheorem.lean) |

## Differences from the paper

The proof takes the inverse image of a neighborhood of the identity coset in G/H and obtains a fixed
coset uH. The Corollary explicitly allows u in any prescribed identity neighborhood by shrinking the
neighborhood of H afterwards.

The predicate SubconjugateNear in NearbySubgroups.lean uses WH in place of an open O containing H.
For compact H, continuity of multiplication and a finite subcover give W with WH ⊆ O. Intersect W
with U. Conversely one may pass to an open identity neighborhood inside W and multiply by H. Neither
formulation requires K closed.

The Lean theorem assumes G compact and H closed. The original argument only needs H compact in the
Lie group G. Theorem 2 treats another setting with connected subgroups.


## Not formalized

- The noncompact ambient case and Theorem 2.

## Sources consulted

- https://www.ams.org/journals/bull/1942-48-06/S0002-9904-1942-07699-3/S0002-9904-1942-07699-3.pdf
  (printed title and Theorem 1, p. 448, proof and Corollary, p. 451, Theorem 2, p. 452)

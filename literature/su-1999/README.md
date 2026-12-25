# Rental Harmony: Sperner's Lemma in Fair Division

F. E. Su, *Rental Harmony: Sperner's Lemma in Fair Division*, The American Mathematical Monthly
106(10), 930–942 (1999).

Source: doi:10.1080/00029890.1999.12005142 — https://doi.org/10.1080/00029890.1999.12005142

Formalized in this collection; the authors of the paper were not involved.

Sperner's lemma gives envy-free divisions of a cake, of chores and of the rent for the rooms of a
house, and procedures for approximate envy-free divisions. The Rental Harmony Theorem, its forms
with rebates and with condition (2′), envy-free cake division, chore division, and the approximate
forms with owner labelings of triangulations.

Formalization: papers/1702.07325.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Rental Harmony Theorem (unnumbered, Section 6) | `SecretPreferences.rental_harmony` | proved | A normalized price vector lies in the nonnegative simplex. Each tenant has nonempty demand, every demand set for a specific room is closed in this simplex, and whenever a free room exists every demanded room is free. Lean yields a permutation assigning each tenant a demanded room. |
| Rental harmony with condition (2′), Section 8 | `TopComb.FairDivision.rental_harmony_of_not_most_expensive` | proved | Every tenant accepts some room at all normalized nonnegative prices, nobody chooses a most expensive room if there is a free room, and the preference sets are closed; then the tenants accept different rooms at some prices. |
| Rental Harmony Theorem (library form) | `TopComb.FairDivision.rental_harmony_of_miserly` | proved | The case in which a tenant accepts only free rooms if there is a free room. |
| Approximate rental harmony (Section 7) | `TopComb.FairDivision.rental_harmony_approx` | proved | For preferences that need not be closed and ε > 0 there are price vectors, one for each tenant, at mutual distance less than ε, at which the tenants accept different rooms. |
| Theorem on envy-free cake division (unnumbered, Section 3, p. 6; n people in Section 4) | `TopComb.FairDivision.envy_free_cake` | proved | Hungry people with closed preferences: [0, 1] has a division into d + 1 intervals such that the d + 1 people prefer different pieces. |
| Approximate envy-free cake division (Section 5) | `TopComb.FairDivision.envy_free_cake_approx` | proved | The form without closedness, for divisions at mutual distance less than ε. |
| Simmons’ procedure (Sections 3 and 4) | `TopComb.FairDivision.exists_facet_envyFree` | proved | In a finite triangulation whose vertices have owners, different ones on each face, some facet has owners who prefer different pieces. |
| Triangulations with owners (Sections 3 and 4) | `TopComb.FairDivision.exists_owner_triangulation` | proved | Such triangulations exist with arbitrarily small faces, by iterated barycentric subdivision. |
| Chore division (Section 8) | `TopComb.FairDivision.envy_free_chores` | proved | Closed preferences, and everybody prefers only empty pieces if there is one: some division has different preferred pieces for all people. |
| Rebates, Section 7 (remark after the proof) | `TopComb.FairDivision.rental_harmony_with_rebates` | proved | Every tenant contributes C and the prices p_j ≤ C with sum R < (d + 1) C may be negative. If every tenant accepts some room at all such prices, nobody accepts a room without a rebate, and the preference sets are closed, then the tenants accept different rooms at some prices. |
| Section 8, tenants who prefer a free room to a room at 1/(n − 1) of the rent | `TopComb.FairDivision.rental_harmony_of_prefers_free` | proved | With n = d + 1 rooms and the rent 1: if a tenant accepts a room j while a free room is available only when d · p_j < 1, there are prices at which the tenants accept different rooms. |
| Approximate chore division, Section 8 | `TopComb.FairDivision.envy_free_chores_approx` | proved | For preferences that need not be closed and ε > 0 there are divisions, one for each person, at mutual distance less than ε, at which the people prefer different pieces. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `SecretPreferences.rental_harmony` | [Lean file](../../papers/1702.07325/SecretPreferences/Rental.lean) | [Audit](../../papers/1702.07325/Audit.lean) |
| `TopComb.FairDivision.rental_harmony_of_not_most_expensive` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.rental_harmony_of_miserly` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.rental_harmony_approx` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.envy_free_cake` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.envy_free_cake_approx` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.exists_facet_envyFree` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.exists_owner_triangulation` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.envy_free_chores` | [Lean file](../../lib/TopComb/FairDivision/RentalHarmony.lean) | [Audit](../../lib/Audit/RentalHarmony.lean) |
| `TopComb.FairDivision.rental_harmony_with_rebates` | [Lean file](../../lib/TopComb/FairDivision/RentalRebates.lean) | [Audit](../../lib/Audit/RentalRebates.lean) |
| `TopComb.FairDivision.rental_harmony_of_prefers_free` | [Lean file](../../lib/TopComb/FairDivision/RentalRebates.lean) | [Audit](../../lib/Audit/RentalRebates.lean) |
| `TopComb.FairDivision.envy_free_chores_approx` | [Lean file](../../lib/TopComb/FairDivision/RentalRebates.lean) | [Audit](../../lib/Audit/RentalRebates.lean) |

## Differences from the paper

Price normalization and set-valued demands are explicit: there are n = d + 1 tenants and rooms, the
total rent is 1, and A i j is the set of the prices at which tenant i accepts room j. The hypotheses
are Good House, Miserly Tenants and Closed Preference Sets.

In the theorem on cakes the hypothesis on hungry people is that everybody prefers some piece of
positive length at every division; the paper assumes that people prefer any piece of positive length
to an empty one.

The approximate statements are existence statements about facets of a finite triangulation with
owners. The paper finds the facet by following a path through rooms and trap-doors; the path is not
modeled as an algorithm.


## Not formalized

- The path-following search as a procedure.

## Sources consulted

- https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/Rental-harmony.pdf (author version,
  Sections 1–8; page numbers in the labels refer to it)
- https://scholarship.claremont.edu/hmc_fac_pub/663/

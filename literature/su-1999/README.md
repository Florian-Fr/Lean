# Rental Harmony: Sperner's Lemma in Fair Division

F. E. Su, *Rental Harmony: Sperner's Lemma in Fair Division*, The American Mathematical Monthly
106(10), 930–942 (1999).

Source: doi:10.1080/00029890.1999.12005142 — https://doi.org/10.1080/00029890.1999.12005142

Formalized in this collection; the authors of the paper were not involved.

Existence and approximation of envy-free rent allocation when rooms have heterogeneous preferences.
Rental Harmony Theorem.

Formalization: papers/1702.07325.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Rental Harmony Theorem (unnumbered, Section 6) | `SecretPreferences.rental_harmony` | proved | A normalized price vector lies in the nonnegative simplex. Each tenant has nonempty demand, every demand set for a specific room is closed in this simplex, and whenever a free room exists every demanded room is free. Lean yields a permutation assigning each tenant a demanded room. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `SecretPreferences.rental_harmony` | [Lean file](../../papers/1702.07325/SecretPreferences/Rental.lean) | [Audit](../../papers/1702.07325/Audit.lean) |

## Differences from the paper

Price normalization and set-valued demands are explicit; conditions coincide with Good House,
Miserly Tenants and Closed Preference Sets.

There are n = m + 1 tenants and rooms, total rent normalized to 1, and D i p is the set of rooms
tenant i accepts at prices p; {p ∈ Δ : j ∈ D i p} is closed in ℝⁿ. Several free rooms at once are
allowed; the tenants' indifference among free rooms, which arXiv:1702.07325 notes as a consequence
of the second and third conditions, is derived (SecretPreferences.free_mem_demand). The theorem is
proved there from the secretive-roommate theorem of that paper.


## Not formalized

- The weaker condition (2′) in Section 8, negative rents, approximation algorithm and other
  fair-division applications not mapped.

## Sources consulted

- https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/Rental-harmony.pdf (Rental Harmony
  Theorem and Section 8)
- https://scholarship.claremont.edu/hmc_fac_pub/663/
- https://www.tandfonline.com/doi/abs/10.1080/00029890.1999.12005142
- https://arxiv.org/abs/1702.07325 (introduction, restatement of the theorem and its three
  conditions)

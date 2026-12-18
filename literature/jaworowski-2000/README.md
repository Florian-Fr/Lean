# Periodic coincidence for maps of spheres

Jan Jaworowski, *Periodic coincidence for maps of spheres*, Kobe Journal of Mathematics 17, 21–26
(2000).

Source: https://da.lib.kobe-u.ac.jp/da/kernel/E0003690/E0003690.pdf — https://da.lib.kobe-u.ac.jp/da/kernel/E0003690/E0003690.pdf

Formalized in this collection; the authors of the paper were not involved.

Coincidence of images along periodic orbits of a free periodic self-map of a sphere. Antipodal
involution instance of the Theorem and Corollary.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem and Corollary (q=p=2; standard antipodal action) | `TopComb.AntipodalCoincidence.exists_antipodal_coincidence` | proved-weaker | Printed result assumes q dim Y≤m for a free periodic map of order q, with coincidence on p-orbits for a prime factor p of q. At q=2 the antipodal map satisfies the hypotheses and the result specializes to Lean's equality f(x)=f(−x). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AntipodalCoincidence.exists_antipodal_coincidence` | [Lean file](../../lib/TopComb/AntipodalCoincidence/Theorem.lean) | [Audit](../../lib/Audit/AntipodalCoincidence.lean) |

## Differences from the paper

Only the standard antipodal involution and finite simplicial targets are stated; arbitrary free
involutions and arbitrary periodic prime or composite orders are not covered.


## Not formalized

- The generic free-periodic-map theorem for q>2, even the prime-order generalization, is absent.

## Sources consulted

- https://da.lib.kobe-u.ac.jp/da/kernel/E0003690/E0003690.pdf (Theorem and Corollary, pp. 22–23)

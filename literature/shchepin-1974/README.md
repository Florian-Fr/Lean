# On a problem of L. A. Tumarkin

E. V. Shchepin, *On a problem of L. A. Tumarkin*, Soviet Mathematics Doklady 15, 1024–1026; Russian
original Doklady Akademii Nauk SSSR 217(1), 42–43 (1974).

Source: https://www.mathnet.ru/eng/dan38394 — https://www.mathnet.ru/eng/dan38394

Formalized in this collection; the authors of the paper were not involved.

Determines the dimensional threshold at which the Urysohn width of a Euclidean-metric sphere is less
than its diameter; obtains antipodal coincidence at the critical dimension. The unnumbered theorem
on Urysohn widths, both directions, with antipodal coincidence and sharpness.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (pp. 42–43) | `TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two_iff` | proved | For n ≥ 1 the k-th Urysohn width of the unit sphere Sⁿ, with the Euclidean distance, equals 2 if and only if k ≤ n/2. |
| Theorem (k > n/2) | `TopComb.AntipodalCoincidence.urysohnWidth_sphere_lt_two` | proved | For k > n/2 the width is less than 2. |
| Sharpness construction | `TopComb.AntipodalCoincidence.exists_map_without_antipodal_coincidence` | proved | For n < 2k there are a finite complex K of dimension at most k and a continuous map Sⁿ → \|K\| that identifies no two antipodal points. |
| Antipodal coincidence (step of the proof) | `TopComb.AntipodalCoincidence.exists_antipodal_coincidence` | proved | For n ≥ 1 and 2k ≤ n every continuous map from Sⁿ to a finite simplicial complex of dimension at most k identifies two antipodal points. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two_iff` | [Lean file](../../lib/TopComb/AntipodalCoincidence/UrysohnWidth.lean) | [Audit](../../lib/Audit/UrysohnWidth.lean) |
| `TopComb.AntipodalCoincidence.urysohnWidth_sphere_lt_two` | [Lean file](../../lib/TopComb/AntipodalCoincidence/UrysohnWidth.lean) | [Audit](../../lib/Audit/UrysohnWidth.lean) |
| `TopComb.AntipodalCoincidence.exists_map_without_antipodal_coincidence` | [Lean file](../../lib/TopComb/AntipodalCoincidence/UrysohnWidth.lean) | [Audit](../../lib/Audit/UrysohnWidth.lean) |
| `TopComb.AntipodalCoincidence.exists_antipodal_coincidence` | [Lean file](../../lib/TopComb/AntipodalCoincidence/Theorem.lean) | [Audit](../../lib/Audit/AntipodalCoincidence.lean) |

## Differences from the paper

The width is the infimum, over continuous maps to finite simplicial complexes of dimension at most
k, of the supremum of the diameters of the fibres.

For sharpness the target is a cone over a join of k copies of three points, which is a triangulation
of a product of k triods.

K is an abstract simplicial complex on a finite vertex type, |K| its realization in barycentric
coordinates and Sⁿ the unit sphere of ℝ^(n+1). The case n = 0 is excluded for the coincidence, since
a map from S⁰ onto two vertices has none.


## Not formalized

- The auxiliary bouquet lemma as a separate statement.

## Sources consulted

- https://www.mathnet.ru/eng/dan38394
- https://www.mathnet.ru/php/getFT.phtml?jrnid=dan&option_lang=eng&paperid=38394&what=fullt (Russian
  original, unnumbered Theorem, pp. 42–43)
- https://www.mathnet.ru/links/a5b87bccabdc35a834bba6dd748efb0c/rm10043_eng.pdf (Russian
  Mathematical Surveys biographical article, p. 561)
- https://da.lib.kobe-u.ac.jp/da/kernel/E0003690/E0003690.pdf (Jaworowski 2000, introduction and
  ref. 7)
- Z. Chase, B. Chornomaz, S. Moran, A. Yehudayoff, Local Borsuk–Ulam, stability, and replicability,
  arXiv:2311.01599, Theorem 5 (secondary statement of the coincidence theorem, attributed to
  Shchepin and Jaworowski)

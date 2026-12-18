# On a problem of L. A. Tumarkin

E. V. Shchepin, *On a problem of L. A. Tumarkin*, Soviet Mathematics Doklady 15, 1024–1026; Russian
original Doklady Akademii Nauk SSSR 217(1), 42–43 (1974).

Source: https://www.mathnet.ru/eng/dan38394 — https://www.mathnet.ru/eng/dan38394

Formalized in this collection; the authors of the paper were not involved.

Determines the dimensional threshold at which the Urysohn width of a Euclidean-metric sphere is less
than its diameter; obtains antipodal coincidence at the critical dimension. Positive antipodal
coincidence consequence of the Urysohn-width theorem, not its sharpness or metric-width formulation.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (positive coincidence direction, pp. 42–43) | `TopComb.AntipodalCoincidence.exists_antipodal_coincidence` | proved-weaker | The printed unnumbered theorem gives width 2 at k≤n/2 and width <2 at k>n/2. Its proof explicitly establishes that each continuous map from S^(2k) to a k-dimensional simplicial complex identifies antipodes. Lean proves this coincidence for all n≥2k with n≥1, for finite abstract simplicial targets; it does not express Urysohn width itself. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AntipodalCoincidence.exists_antipodal_coincidence` | [Lean file](../../lib/TopComb/AntipodalCoincidence/Theorem.lean) | [Audit](../../lib/Audit/AntipodalCoincidence.lean) |

## Differences from the paper

The finite target restriction and coincidence formulation avoid a metric-width definition; the
printed width theorem also quantifies the width and establishes sharpness.

K is an abstract simplicial complex on a finite vertex type whose faces have at most k+1 vertices,
|K| its realization in barycentric coordinates and Sⁿ the unit sphere in ℝ^(n+1); the hypotheses are
2k ≤ n and n ≥ 1. The case n = 0 is excluded since a map from S⁰ onto two vertices has no
coincidence. The proof restricts to the equatorial sphere of dimension 2⌊n/2⌋ and, for n = 2k,
passes to fine edgewise subdivisions of K.


## Not formalized

- Urysohn-width equality/inequality as such, the sharpness construction S^(2n+1) → product of n+1
  triods avoiding antipodal coincidences, and the auxiliary bouquet lemma.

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

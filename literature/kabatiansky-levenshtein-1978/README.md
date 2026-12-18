# On Bounds for Packings on a Sphere and in Space

G. A. Kabatiansky, V. I. Levenshtein, *On Bounds for Packings on a Sphere and in Space*, Problems of
Information Transmission 14(1), 1–17; Russian original Problemy Peredachi Informatsii 14(1), 3–25
(1978).

Source: https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=1518&wshow=paper — https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=1518&wshow=paper

Formalized in this collection; the authors of the paper were not involved.

Develops zonal-function packing bounds; derives an asymptotic bound for spherical codes and
Euclidean sphere-packing density. Theorem 4, the basic asymptotic upper bound on spherical-code
size.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4 (equation (54)) | `TopComb.Rips.kabatiansky_levenshtein` | proved | For fixed minimum angle δ∈(0,π/2) and b>klRate(sin δ), all sufficiently large d have every code in S^d of size≤exp(bd). With s=sin δ, a=(1+s)/(2s), c=(1−s)/(2s), the rate is a log a−c log c, in natural logarithms. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Rips.kabatiansky_levenshtein` | [Lean file](../../lib/TopComb/SphericalCodes/KabatianskyLevenshtein.lean) | [Audit](../../lib/Audit/SphericalCodes.lean) |

## Differences from the paper

The printed statement uses the unit sphere of n-dimensional space (S^(n−1)) and asymptotic log
M(n,δ)/n; Lean uses S^d and an eventual bound for every b above the rate. The dimension shift and
positive slack encode the same limsup inequality.

klRate s = ((1+s)/(2s)) · H((1−s)/(1+s)) with the natural-log binary entropy H; this equals a log a
− c log c at s = sin δ. The library applies the linear programming bound with the parameters of the
paper and comes from the formalization of arXiv:2609.10402.


## Not formalized

- Other bounds in the article, including the Euclidean packing-density application and finer cap
  optimization; the Hamming bound is not mapped.

## Sources consulted

- https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=1518&wshow=paper
- https://www.mathnet.ru/links/74b5f7fdd8c6fbc6cc8027aea4559ab3/ppi1518.pdf#page=18 (Russian
  original, Theorem 4, equation (54))
- H. Cohn, Y. Zhao, Sphere packing bounds via spherical codes, arXiv:1212.5966, inequality (2.6),
  derived there from Theorem 4 (secondary)

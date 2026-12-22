# On the van Kampen–Flores theorem

A. Yu. Volovikov, *On the van Kampen–Flores theorem*, Matematicheskie Zametki 59(5), 663–670;
Mathematical Notes 59(5), 477–481 (1996).

Source: doi:10.1007/BF02308813 — https://www.mathnet.ru/eng/mzm1760

Formalized in this collection; the authors of the paper were not involved.

Extends the van Kampen–Flores theorem to higher multiplicities and maps to topological manifolds.
Theorem 1 on p. 664 for M = ℝᵐ, j = 2 and the family of all faces of dimension at most s.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 664 (Euclidean skeleton case) | `TopComb.van_kampen_flores_general` | proved-weaker | Prime-power r, threshold N=(r−1)(d+2), k≥ceil((r−1)d/r), with r disjoint faces of dim≤k meeting under f:Δ_N→R^d. |
| Theorem 1, p. 664 (m divisible by q) | `TopComb.van_kampen_flores` | proved-weaker | Target dimension kr, face dimensions ≤k(r−1), with threshold simplex of dim (kr+2)(r−1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.van_kampen_flores_general` | [Lean file](../../lib/TopComb/Tverberg/VanKampenFlores.lean) | [Audit](../../lib/Audit/TverbergNumbers.lean) |
| `TopComb.van_kampen_flores` | [Lean file](../../lib/TopComb/Tverberg/Tverberg.lean) | [Audit](../../lib/Audit/Tverberg.lean) |

## Differences from the paper

On pp. 663–664, 2 ≤ j ≤ q = p^a. For a family F of faces the hypothesis is that every j-wise
disjoint q-tuple of faces has a member in F. The simplex dimension is at least (m + 2)(q − 1)/(j −
1). The target is an m-dimensional topological manifold. At p = 2 with q = 2 or 4 the theorem
requires the image to be a proper subset of M.

Take j = 2 and the threshold N = (m + 2)(q − 1). If every face had dimension at least s + 1,
disjointness would require q(s + 2) vertices. This exceeds N + 1 since qs ≥ m(q − 1). Thus F can be
the s-skeleton. For m > 0 compactness makes the image proper in ℝᵐ. The zero-dimensional conclusion
in Lean is elementary, including the exceptional q. Larger simplices reduce to a threshold face.

Lean writes r, d, k for q, m, s. The second result takes m = kq and s = k(q − 1).


## Not formalized

- General manifold targets, arbitrary families F, j > 2 and the later results of the article.

## Sources consulted

- https://www.mathnet.ru/eng/mzm1760 (Russian facsimile, pp. 663–665, definitions and Theorem 1, DOI
  10.4213/mzm1760)

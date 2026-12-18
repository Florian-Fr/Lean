# Ein topologischer Beitrag zur reellen Algebra

Heinz Hopf, *Ein topologischer Beitrag zur reellen Algebra*, Commentarii Mathematici Helvetici 13,
219–239 (1940/41).

Source: doi:10.5169/seals-13560 — https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hopf4.pdf

Formalized in this collection; the authors of the paper were not involved.

Topological restrictions on nonsingular systems of separately odd functions, including restrictions
on dimensions of real bilinear multiplication without zero divisors. The symmetric power-of-two
theorem and its bilinear specialization, and a general two-factor zero theorem.

Formalization: TopComb.Adams and TopComb.Index.Products.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Satz Ie | `TopComb.Adams.exists_eq_two_pow_of_odd_odd` | proved | If q>0, a continuous map S^(q−1)×S^(q−1)→R^q separately odd and everywhere nonzero forces q=2^t. The original Satz Ie states exactly this in component-function terminology. |
| Satz Ie (bilinear specialization) | `TopComb.Adams.exists_eq_two_pow_of_bilinear` | proved | For q>0 a real bilinear map R^q×R^q→R^q with no zero divisors forces q to be a power of two; immediate specialization. |
| Satz I (top-dimension case) | `TopComb.hopf` | proved | For m,q with disjoint binary bits an everywhere separately odd map S^m×S^q→R^(m+q) has a zero. Corresponds to odd binomial(m+q,m) in original necessary binomial-parity condition. |
| Satz IIe | `TopComb.Adams.exists_eq_two_pow_of_oddGL` | proved | A continuous odd family S^{q−1} → GL_q(ℝ), q > 0, exists only if q is a power of two: the matrix entries are odd functions of q variables on the unit sphere and the matrix is nonsingular everywhere. Derived from Satz Ie. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Adams.exists_eq_two_pow_of_odd_odd` | [Lean file](../../lib/TopComb/Adams/Hopf.lean) | [Audit](../../lib/Audit/Adams.lean) |
| `TopComb.Adams.exists_eq_two_pow_of_bilinear` | [Lean file](../../lib/TopComb/Adams/Hopf.lean) | [Audit](../../lib/Audit/Adams.lean) |
| `TopComb.hopf` | [Lean file](../../lib/TopComb/Index/Products/Hopf.lean) | [Audit](../../lib/Audit/Products.lean) |
| `TopComb.Adams.exists_eq_two_pow_of_oddGL` | [Lean file](../../lib/TopComb/Adams/Hopf.lean) | [Audit](../../lib/Audit/Adams.lean) |

## Differences from the paper

Satz Ie form directly matches up to modern Euclidean coordinate notation and q>0. TopComb.hopf
treats the top-dimension case of the more general binomial obstruction (Satz I).

In TopComb.hopf, with m = r − 1 and q = s − 1 sharing no binary digit 1 (by Lucas's theorem the same
as C(m+q, q) odd), every continuous map Sᵐ × S^q → ℝ^{m+q} odd in each variable has a zero, so there
is no definite system of r + s − 2 functions. This is the lower bound n*(r, s) ≥ r + s − 1; the
upper bound from Hopf's example (6) is not stated. The cases r = 1 or s = 1 are included; q = 0
gives the statement for a definite system with s = 1.

Satz Ie is Hopf's definite system of n odd functions in x₁, …, xₙ and y₁, …, yₙ, restricted (as in
Hopf's domain (2)) to the unit spheres. A real division algebra is encoded as a bilinear map ℝⁿ × ℝⁿ
→ ℝⁿ with μ(x, y) = 0 → x = 0 ∨ y = 0, for n > 0.

The proofs differ from Hopf's § 2 (the theory of the Umkehrungs-Homomorphismus): the product
statement comes from the Borsuk–Ulam theorem for products of spheres (TopComb.Products), Satz Ie
from it by restriction to equatorial subspheres, and the GL and bilinear forms from Satz Ie.


## Not formalized

- The full arbitrary-output-dimension range of Satz I and other numbered consequences have not been
  mapped; may follow from cohomological product-space API.
- Satz Ic, Id, Satz II, IIc, Satz IIIc and its corollary, the comparison with the Hurwitz–Radon
  theorem in No. 4, and the lemmas of the proof in § 2 are not formalized.

## Sources consulted

- https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hopf4.pdf (Satz I and Satz Ie, p. 224)
- https://webhomes.maths.ed.ac.uk/~v1ranick/papers/numbers.pdf#page=301 (secondary account, Division
  Algebras and Topology)
- e-periodica (ETH-Bibliothek) scan of Comment. Math. Helv. 13 (1940–41), 219–239 (Satz Ia, Ib, Ie,
  IIe, IV and the omitted statements read; bibliographic data and DOI 10.5169/seals-13560)

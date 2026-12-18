# On the parallelizability of the spheres

Raoul Bott, John W. Milnor, *On the parallelizability of the spheres*, Bulletin of the American
Mathematical Society 64(3), 87–89 (1958).

Source: doi:10.1090/S0002-9904-1958-10166-4 — https://doi.org/10.1090/S0002-9904-1958-10166-4

Formalized in this collection; the authors of the paper were not involved.

Uses bundle characteristic classes and Bott's results to restrict division algebras and
parallelizable spheres. The dimension restriction on bilinear real division algebras;
parallelizability only for odd frames.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 1 | `TopComb.Adams.eq_one_or_two_or_four_or_eight_of_bilinear` | proved | For a bilinear product on ℝ^q, q>0, with no zero divisors, q∈{1,2,4,8}. This formulation needs neither a unit nor associativity. |
| Corollary 2 (odd-frame restriction) | `TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame` | proved-weaker | A continuous frame of n linearly independent tangent vector fields on S^n is allowed only for n∈{0,1,3,7}, assuming every field is odd. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Adams.eq_one_or_two_or_four_or_eight_of_bilinear` | [Lean file](../../lib/TopComb/Adams/OddGL.lean) | [Audit](../../lib/Audit/Adams.lean) |
| `TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame` | [Lean file](../../lib/TopComb/Adams/OddGL.lean) | [Audit](../../lib/Audit/Adams.lean) |

## Differences from the paper

The printed parallelizability restriction is for arbitrary frames. Lean's frame endpoint imposes
v(−x)=−v(x). The division-algebra theorem concerns necessity, not construction of examples.

A real division algebra is ℝ^q (Fin q → ℝ), q > 0, with a bilinear map μ such that μ x y = 0 implies
x = 0 or y = 0; in finite dimension this is the same as bijective left and right multiplication by
nonzero elements. No unit, associativity or norm is assumed.

The proof does not follow the paper: it goes through the complex K-theory of real projective spaces
(Adams; Atiyah, K-Theory, §2.7).


## Not formalized

- General parallelizability obstruction without oddness; original headline theorem on a vector
  bundle’s top Stiefel–Whitney class and separate Bott divisibility theorem are not mapped.

## Sources consulted

- https://webhomes.maths.ed.ac.uk/~v1ranick/papers/milnors.pdf (Corollaries 1–2, p. 87)
- https://celebratio.org/Bott_R/article/295/
- https://webhomes.maths.ed.ac.uk/~v1ranick/papers/ahb.pdf (Atiyah–Hirzebruch secondary source)
- E. Dieterich, R. Rubinsztein, arXiv:0909.5071, abstract and Section 1 (secondary statement of the
  division-algebra dimensions)

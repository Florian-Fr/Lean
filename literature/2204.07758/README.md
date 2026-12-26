# On the anisotropy theorem of Papadakis and Petrotou

Kalle Karu, Elizabeth Xiao, *On the anisotropy theorem of Papadakis and Petrotou*, arXiv preprint
(2022).

Source: arXiv:2204.07758 — https://arxiv.org/abs/2204.07758

Formalized in this collection; the authors of the paper were not involved.

The Hodge–Riemann forms of generic reductions of face rings have no isotropic vectors, in
characteristic two and in characteristic zero. The anisotropy theorems for homology spheres
(Theorems 1.1, 1.2 and 1.3), and the differential identity for the degree map in the case of a
square (Theorem 4.1).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.GenericLefschetz.isAnisotropicFamily_of_charTwo` | proved | For a homology sphere over a field of characteristic two and a generic linear form ℓ: if u ≠ 0 has degree i in the generic reduction and 2i is at most the top degree n, then u² ℓ^(n − 2i) ≠ 0. |
| Theorem 1.3 | `TopComb.GenericLefschetz.isAnisotropicFamily_of_charZero` | proved | The same over fields of characteristic zero, for homology spheres modulo two. |
| Theorem 1.1 (S. Papadakis and V. Petrotou) | `TopComb.GTheorem.sq_ne_zero_of_isGorensteinStar` | proved | Squares of nonzero elements up to half the top degree are not zero, in characteristic two. |
| Theorem 4.1, case of a square (compare) | `TopComb.GTheorem.iterateD_degreeMap` | proved-weaker | The iterated derivative of the degree map of p² x^m is the square of the degree map of p x^N, if the monomial x^m times the monomial of the derivatives is the square of x^N. |
| Section 5, specialization | `TopComb.GenericLefschetz.isAnisotropicFamily_of_specialize` | proved | Anisotropy passes from a field to a valued field that specializes to it. |
| Hard Lefschetz theorem, consequence | `TopComb.GTheorem.genericForm_pow_mul_ne_zero_of_isGorensteinStar` | proved | Multiplication by the powers of the generic linear form is injective up to the middle degree, in characteristic two. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GenericLefschetz.isAnisotropicFamily_of_charTwo` | [Lean file](../../lib/TopComb/GenericLefschetz/CharTwo.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GenericLefschetz.isAnisotropicFamily_of_charZero` | [Lean file](../../lib/TopComb/GenericLefschetz/CharZero.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GTheorem.sq_ne_zero_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GTheorem/Generic.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.GTheorem.iterateD_degreeMap` | [Lean file](../../lib/TopComb/GTheorem/DegreeMap.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.GenericLefschetz.isAnisotropicFamily_of_specialize` | [Lean file](../../lib/TopComb/GenericLefschetz/Specialization.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GTheorem.genericForm_pow_mul_ne_zero_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GTheorem/Generic.lean) | [Audit](../../lib/Audit/GTheorem.lean) |

## Differences from the paper

The paper takes the sum of all variables as the linear form. Lean takes a linear form with further
independent variables as coefficients. The two forms of the theorems are equivalent: rescaling the
variables of the face ring takes one linear form to the other and generic parameters to generic
parameters. This step is not a separate statement in Lean.

Theorem 1.3 is stated in the paper for the rational numbers and in Lean for every field of
characteristic zero.

The degree map is defined in Lean by the sum over the facets that corresponds to the decomposition
in Theorem 3.2.


## Not formalized

- Theorem 3.4 as a separate statement: the diagonal form of the quadratic form in every
  characteristic.
- Theorem 4.1 (conjectured by S. Papadakis and V. Petrotou) in the case that the product of the two
  monomials is not a square, where the derivative vanishes.
- Theorem 4.4: anisotropy for pseudomanifolds.

## Sources consulted

- https://arxiv.org/abs/2204.07758v3 (full text; Theorems 1.1, 1.2, 1.3, 3.2, 3.4, 4.1 and 4.4,
  Corollaries 4.2 and 4.3)

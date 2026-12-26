# The characteristic 2 anisotropicity of simplicial spheres

Stavros Argyrios Papadakis, Vasiliki Petrotou, *The characteristic 2 anisotropicity of simplicial
spheres*, arXiv preprint (2020).

Source: arXiv:2012.09815 — https://arxiv.org/abs/2012.09815

Formalized in this collection; the authors of the paper were not involved.

Squares of nonzero elements in the generic Artinian reduction of the face ring of a simplicial
sphere in characteristic two, and a second proof of the g-theorem for simplicial spheres, a theorem
of K. Adiprasito. The main theorem (Theorem 3.3), the g-theorem for simplicial spheres (Theorem
9.2(i)), and the strong Lefschetz property of the generic reduction in characteristic two.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.3 (main theorem) | `TopComb.GTheorem.sq_ne_zero_of_isGorensteinStar` | proved | If u ≠ 0 is an element of degree i in the generic reduction, 2i ≤ n + 1, then u² ≠ 0. Proved for every complex of dimension n that is Gorenstein* over the given field of characteristic two; triangulated spheres are examples. |
| Simplicial spheres are Gorenstein* over every field | `TopComb.LocalHomology.isGorensteinStar_of_homeomorph_sphere` | proved | The step from Theorem 3.3 for homology spheres to the printed statement for simplicial spheres. |
| Propositions 5.1 and 5.7 (compare Conjecture 14.1, part 2) | `TopComb.GTheorem.iterateD_degreeMap` | proved | If x_σ x_τ = (x_δ)², the derivative of deg(p² x_τ) with respect to the n + 1 variables a_{i,σ_i} is deg(p x_δ)², for every polynomial p. This form is that of K. Karu and E. Xiao, arXiv:2204.07758, Corollary 4.2. |
| Theorem 9.2(i) (Adiprasito), g-theorem for simplicial spheres | `TopComb.GTheorem.exists_isMSequence_of_homeomorph_sphere` | proved | The numbers g_i = h_i − h_{i−1}, i ≤ (n + 1)/2, of a finite complex homeomorphic to a sphere are an M-sequence. The paper attributes the theorem to K. Adiprasito, arXiv:1812.10454, and gives a second proof. |
| Theorem 9.2(i) with its converse | `TopComb.GTheorem.gTheorem` | proved | The characterization of the h-numbers of simplicial spheres. The construction of a sphere for given numbers follows L. J. Billera and C. W. Lee. |
| Corollary 9.10, strong Lefschetz property (compare Theorem 9.2(iii), Adiprasito) | `TopComb.GTheorem.genericForm_pow_mul_ne_zero_of_isGorensteinStar` | proved | Multiplication by ℓ^(n + 1 − 2i) is injective on the elements of degree i, 2i ≤ n + 1, where the coefficients of ℓ are further independent variables. The Lefschetz property of generic reductions is due to K. Adiprasito, arXiv:1812.10454. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GTheorem.sq_ne_zero_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GTheorem/Generic.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.LocalHomology.isGorensteinStar_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/LocalHomology/GorensteinStar.lean) | [Audit](../../lib/Audit/LocalHomologyPolyhedra.lean) |
| `TopComb.GTheorem.iterateD_degreeMap` | [Lean file](../../lib/TopComb/GTheorem/DegreeMap.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.GTheorem.exists_isMSequence_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/GTheorem/Necessity.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.GTheorem.gTheorem` | [Lean file](../../lib/TopComb/GTheorem/Sufficiency.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.GTheorem.genericForm_pow_mul_ne_zero_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GTheorem/Generic.lean) | [Audit](../../lib/Audit/GTheorem.lean) |

## Differences from the paper

The paper treats simplicial spheres of dimension n ≥ 1. Lean treats all complexes that are
Gorenstein* over the field, that is, homology spheres, in every dimension.

In Lean the field of rational functions contains, besides the coefficients of the n + 1 linear
forms, the coefficients of one more linear form ℓ. The Lefschetz property is stated for this form
over this field. In the paper the Lefschetz element of Corollary 9.10 exists over the field without
the additional variables.

The paper derives the weak Lefschetz property from anisotropicity of the suspension (Theorem 9.1).
In Lean the strong Lefschetz property follows directly from the differential identity in the form of
K. Karu and E. Xiao, arXiv:2204.07758.


## Not formalized

- Theorem 10.7: anisotropicity for spheres of dimension 1 over a field of any characteristic.
- Theorem 9.2(ii) and (iii), due to K. Adiprasito: the weak and the strong Lefschetz property of the
  face ring over an arbitrary infinite field of characteristic two.
- Theorem 9.1 as a statement on suspensions over an arbitrary field, and Theorem 4.14 as a separate
  formula.
- Conjecture 14.1, part 1, for monomials whose product is not a square.

## Sources consulted

- https://arxiv.org/abs/2012.09815v1 (full text; Definitions 2.2 and 3.2, Theorems 3.3, 4.14, 9.1,
  9.2 and 10.7, Propositions 5.1 and 5.7, Corollary 9.10, Conjecture 14.1)

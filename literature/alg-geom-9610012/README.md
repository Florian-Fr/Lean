# Monomial resolutions

Dave Bayer, Irena Peeva, Bernd Sturmfels, *Monomial resolutions*, arXiv preprint (1996).

Source: arXiv:alg-geom/9610012 — https://arxiv.org/abs/alg-geom/9610012

Formalized in this collection; the authors of the paper were not involved.

Free resolutions of monomial ideals from labeled simplicial complexes. For generic ideals the Scarf
complex gives the minimal one. The criterion for exactness (Lemma 2.1), the Taylor resolution, and
the theorem that the Scarf complex gives the minimal free resolution of a generic monomial ideal
(Theorem 3.2 and the Betti numbers of Corollary 3.3).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.2, resolution | `TopComb.MonomialIdeals.scarfResolution` | proved | The free resolution of the quotient by a generic monomial ideal that is given by the Scarf complex. |
| Theorem 3.2, exactness | `TopComb.MonomialIdeals.supportsResolution_scarfComplex` | proved | For a generic ideal the subcomplexes of the Scarf complex below a monomial of the ideal have no reduced homology. |
| Theorem 3.2 and Corollary 3.3, faces | `TopComb.MonomialIdeals.bettiNumber_scarfComplex` | proved | The multigraded Betti number at the label of a face of the Scarf complex is one in the degree of the face and zero in the other degrees. |
| Theorem 3.2 and Corollary 3.3, other degrees | `TopComb.MonomialIdeals.bettiNumber_eq_zero_of_forall_scarfComplex` | proved | For a generic ideal the Betti numbers vanish in all multidegrees that are not labels of faces. |
| Lemma 2.1 | `TopComb.MonomialIdeals.isCellularResolution_iff` | proved | The complex of a labeled simplicial complex is a resolution if and only if the subcomplexes below the monomials of the ideal are acyclic. |
| Section 2 (D. Taylor) | `TopComb.MonomialIdeals.taylorResolution` | proved | The resolution given by the full simplex on the generators. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MonomialIdeals.scarfResolution` | [Lean file](../../lib/TopComb/MonomialIdeals/Scarf.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.supportsResolution_scarfComplex` | [Lean file](../../lib/TopComb/MonomialIdeals/Scarf.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.bettiNumber_scarfComplex` | [Lean file](../../lib/TopComb/MonomialIdeals/Scarf.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.bettiNumber_eq_zero_of_forall_scarfComplex` | [Lean file](../../lib/TopComb/MonomialIdeals/Scarf.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.isCellularResolution_iff` | [Lean file](../../lib/TopComb/MonomialIdeals/Cellular.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.taylorResolution` | [Lean file](../../lib/TopComb/MonomialIdeals/Cellular.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |

## Differences from the paper

Lean has no separate definition of a minimal resolution. The multigraded Betti numbers are equal to
the ranks of the resolution, which is the same condition.

The generators in Lean are monomials such that no variable has the same positive exponent in two of
them, as in Definition 1.3. They need not be minimal generators.


## Not formalized

- Corollary 3.3 (3) and Corollary 3.4: the Hilbert series and the multiplication on the resolution.
- Theorems 4.1 and 4.3 (H. Scarf) and Corollary 4.5: the Scarf complex is contractible and is a part
  of the boundary of a polytope.
- Theorem 5.2 and Corollary 5.3: resolutions of all monomial ideals by deformation of the exponents.
- Theorem 6.3: the inequalities of the Upper Bound Theorem for the Betti numbers of monomial ideals.
- Theorem 6.5 on order dimension, Theorems 7.1 and 7.2 on triangulations, Theorem 8.1 and Corollary
  8.3 on irreducible decompositions.

## Sources consulted

- https://arxiv.org/abs/alg-geom/9610012v1 (full text; Lemma 2.1, Theorems 3.2, 4.1, 4.3, 5.2, 6.3,
  6.5, 7.1, 7.2 and 8.1, Corollaries 3.3, 3.4, 4.5, 5.3 and 8.3)

# On the periodicity theorem for complex vector bundles

M. F. Atiyah, R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Mathematica
112, 229–247 (1964).

Source: doi:10.1007/BF02391772 — https://doi.org/10.1007/BF02391772

Formalized in this collection; the authors of the paper were not involved.

The product form of complex Bott periodicity identifies K-theory of a product with the two-sphere
with a tensor product. Product Bott periodicity over compact Hausdorff bases.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Product periodicity formula (equation (1.1) in the reprinted note) | `TopComb.KTheory.bottTensorEquiv` | proved | The compact-space formula K(X × S²) ≅ K(X) ⊗ K(S²) is proved as a canonical ℤ-algebra isomorphism induced by exterior product; X is compact Hausdorff. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.KTheory.bottTensorEquiv` | [Lean file](../../lib/TopComb/KTheory/BottTensor.lean) | [Audit](../../lib/Audit/KTheoryExternalProduct.lean) |

## Differences from the paper

The formalization uses K-theory defined from projection matrices and states the inverse direction of
the displayed isomorphism, canonically via exterior product.

X is a compact Hausdorff space in the universe Type. K X is the Grothendieck ring of Murray–von
Neumann classes of continuous families of projections X → Mₙ(ℂ), that is, of complex vector bundles
that are summands of trivial bundles; over a compact Hausdorff space every vector bundle is one. S²
is the unit sphere of ℝ³ (TopComb.KTheory.Sphere2). The tensor product is over ℤ and the map is a ↦
p₁*(a) · p₂*(b) on a ⊗ b (TopComb.KTheory.externalProduct).


## Not formalized

- The general Thom isomorphism for arbitrary complex bundles is not included in this entry; the
  library has the line-bundle case.
- The library proves the Thom isomorphism for complex line bundles
  (TopComb.KTheory.thomHom_bijective, lib/TopComb/KTheory/Thom.lean), following the
  clutching-function argument of the paper; it has not been compared with a printed statement, and
  the case of bundles of higher rank is not formalized.
- The paper's other results have not been compared with the library.

## Sources consulted

- https://celebratio.org/Atiyah_MF/article/37/ (bibliography and abstract)
- https://ncatlab.org/nlab/files/Bott-KTheory.pdf#page=67 (Atiyah and Bott, Appendix I, equation
  (1.1), finite-complex formulation)
- https://encyclopediaofmath.org/wiki/Bott_periodicity_theorem (compact-space formulation)
- M. F. Atiyah, K-Theory (Benjamin, 1967), Theorem 2.2.1 (statement of the periodicity theorem)

# Sur l’analysis situs des variétés à n dimensions

G. de Rham, *Sur l’analysis situs des variétés à n dimensions*, Journal de mathématiques pures et
appliquées (9) 10, 115–200 (1931).

Source: https://www.numdam.org/item/JMPA_1931_9_10__115_0.pdf — https://www.numdam.org/item/JMPA_1931_9_10__115_0.pdf

Formalized in this collection; the authors of the paper were not involved.

Periods detect exactness and can be prescribed on independent homology classes. Chapter III, §26,
Théorèmes I and II, in the real smooth singular model.

Formalization: TopComb, de Rham cohomology library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| §26, Théorème I, p. 185 | `TopComb.Geometry.DeRham.exact_iff_periods_zero` | proved | A closed form represents zero precisely when it integrates to zero on every real smooth singular cycle. |
| §26, Théorème I, positive degree | `TopComb.Geometry.DeRham.exists_primitive_iff_periods_zero` | proved | The zero-period criterion gives an actual primitive in positive degree. |
| §26, Théorème II, p. 186 | `TopComb.Geometry.DeRham.exists_prescribed_periods` | proved | There is a closed form with prescribed integrals on representatives of a real homology basis. |
| §26, Théorèmes I–II | `TopComb.Geometry.DeRham.existsUnique_class_prescribed_periods` | proved | Prescribing values on a basis determines a unique cohomology class. |
| §26, linear formulation | `TopComb.Geometry.DeRham.periods_equiv` | proved | Integration identifies de Rham cohomology with the real algebraic dual of smooth singular homology. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Geometry.DeRham.exact_iff_periods_zero` | [Lean file](../../lib/TopComb/Cohomology/DeRham/Periods.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Geometry.DeRham.exists_primitive_iff_periods_zero` | [Lean file](../../lib/TopComb/Cohomology/DeRham/Periods.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Geometry.DeRham.exists_prescribed_periods` | [Lean file](../../lib/TopComb/Cohomology/DeRham/Periods.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Geometry.DeRham.existsUnique_class_prescribed_periods` | [Lean file](../../lib/TopComb/Cohomology/DeRham/Periods.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Geometry.DeRham.periods_equiv` | [Lean file](../../lib/TopComb/Cohomology/DeRham/Periods.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

The periods in §26 are integrals over closed fields of integration. The proof uses polyhedral
subdivision and homology with division. Theorem II specifies a finite independent family, which need
not span. Extend an independent family to a real basis and extend its values by zero to obtain the
corresponding existence result. Uniqueness requires the whole basis.

The article works with closed manifolds admitting a polyhedral subdivision. The Lean statements use
a finite-dimensional smooth manifold with Hausdorff, second countable and locally compact
hypotheses. No triangulation or compactness enters the statements.


## Not formalized

- The identification of the historical cycle model with real smooth singular cycles, and the other
  chapters and results of the article.

## Sources consulted

- https://www.numdam.org/item/JMPA_1931_9_10__115_0.pdf (journal scan, §§22–23, pp. 175–176 and §26,
  pp. 185–186)

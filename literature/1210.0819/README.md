# Decomposition of pointwise finite-dimensional persistence modules

William Crawley-Boevey, *Decomposition of pointwise finite-dimensional persistence modules*, arXiv
preprint (2012).

Source: arXiv:1210.0819 — https://arxiv.org/abs/1210.0819

Formalized in this collection; the authors of the paper were not involved.

Every pointwise finite-dimensional persistence module over a field is a direct sum of interval
modules. The decomposition of pointwise finite-dimensional modules (Theorem 1.1) and the uniqueness
of the multiplicities.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.PersistenceModules.exists_intervalDecomposition` | proved | A pointwise finite-dimensional functor from a linear order to vector spaces has bases that are compatible with all structure maps, indexed by a family of intervals. |
| Theorem 1.1, as a direct sum | `TopComb.PersistenceModules.nonempty_iso_barcodeModule` | proved | The module is isomorphic to the module that is the direct sum of the interval modules of its barcode. |
| Multiplicities, remark after Theorem 1.2 | `TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq` | proved | Two pointwise finite-dimensional modules are isomorphic if and only if every interval has the same multiplicity in both. The multiplicity is defined as the dimension of a quotient like V_I⁺/V_I⁻ in the paper. |
| Uniqueness, remark after Theorem 1.2 | `TopComb.PersistenceModules.IntervalDecomposition.exists_equiv` | proved | Any two decompositions of a pointwise finite-dimensional module into interval modules have the same intervals with the same multiplicities. |
| Endomorphisms, remark after Theorem 1.2 | `TopComb.PersistenceModules.isLocalRing_end_intervalModule` | proved | The endomorphism ring of an interval module is local. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PersistenceModules.exists_intervalDecomposition` | [Lean file](../../lib/TopComb/PersistenceModules/Decomposition.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.nonempty_iso_barcodeModule` | [Lean file](../../lib/TopComb/PersistenceModules/Decomposition.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq` | [Lean file](../../lib/TopComb/PersistenceModules/Decomposition.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.IntervalDecomposition.exists_equiv` | [Lean file](../../lib/TopComb/PersistenceModules/Uniqueness.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.isLocalRing_end_intervalModule` | [Lean file](../../lib/TopComb/PersistenceModules/Basic.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |

## Differences from the paper

The paper assumes that the indexing set has a countable subset that is dense in the order topology.
Lean has no such assumption. For arbitrary linear orders the theorem is due to M. B. Botnan and W.
Crawley-Boevey, arXiv:1811.08946.

In Lean a decomposition is a family of intervals with compatible bases of the vector spaces. This is
the same as an isomorphism with the direct sum of the interval modules.


## Not formalized

- Theorem 1.2: the decomposition of persistence modules that satisfy the descending chain condition
  on images and kernels.
- The characterization of these modules as the Σ-pure-injective ones.

## Sources consulted

- https://arxiv.org/abs/1210.0819v3 (full text; Theorems 1.1 and 1.2 and the remarks after them)

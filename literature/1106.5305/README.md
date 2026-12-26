# The theory of the interleaving distance on multidimensional persistence modules

Michael Lesnick, *The theory of the interleaving distance on multidimensional persistence modules*,
Found. Comput. Math. 15 (2015), no. 3, 613–650 (2011).

Source: arXiv:1106.5305; doi:10.1007/s10208-015-9255-y — https://arxiv.org/abs/1106.5305

Formalized in this collection; the authors of the paper were not involved.

The interleaving distance generalizes the bottleneck distance to persistence modules with several
parameters. The isometry theorem for persistence modules with one parameter (Theorem 3.4), with
algebraic stability and the stability of barcodes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.4 | `TopComb.PersistenceModules.nonempty_interleaving_iff` | proved | Two pointwise finite-dimensional persistence modules over the real numbers are δ-interleaved if and only if there is a δ-matching of their barcodes. |
| Theorem 3.4, equality of distances | `TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist_barcode` | proved | The interleaving distance is equal to the bottleneck distance of the barcodes. |
| Theorem 3.3 (cited) | `TopComb.PersistenceModules.exists_isBarMatching_of_interleaving` | proved | The algebraic stability theorem. An interleaving gives a matching of the barcodes. |
| Theorem 5.2 (D. Cohen-Steiner, H. Edelsbrunner, J. Harer), for one space | `TopComb.PersistenceModules.bottleneckDist_sublevel_le` | proved | The barcodes of the sublevel sets of two functions on the same space have bottleneck distance at most the supremum of the difference of the functions. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PersistenceModules.nonempty_interleaving_iff` | [Lean file](../../lib/TopComb/PersistenceModules/Isometry.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist_barcode` | [Lean file](../../lib/TopComb/PersistenceModules/Isometry.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.exists_isBarMatching_of_interleaving` | [Lean file](../../lib/TopComb/PersistenceModules/Isometry.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |
| `TopComb.PersistenceModules.bottleneckDist_sublevel_le` | [Lean file](../../lib/TopComb/PersistenceModules/PersistentHomology.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |

## Differences from the paper

The paper derives the algebraic stability theorem from the induced matchings of U. Bauer and M.
Lesnick. The Lean proof follows H. B. Bjerkevik.


## Not formalized

- Theorem 4.4: the characterization of interleaved modules with several parameters by presentations.
- Theorem 5.3: stability of the interleaving distance for functions with values in ℝⁿ.
- Theorem 5.5 and Corollary 5.6: the interleaving distance is universal over prime fields.
- Theorem 5.16: universality of the bottleneck distance over all fields.
- Theorem 6.1: the interleaving distance is a metric on the isomorphism classes of finitely
  presented modules.

## Sources consulted

- https://arxiv.org/abs/1106.5305v4 (full text; Theorems 3.3, 3.4, 4.4, 5.2, 5.3, 5.5, 5.16 and 6.1,
  Corollary 5.6)

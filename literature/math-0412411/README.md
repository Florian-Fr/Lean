# On signal reconstruction without phase

R. Balan, P. G. Casazza, D. Edidin, *On signal reconstruction without phase*, Applied and
Computational Harmonic Analysis 20(3), 345–356 (2006).

Source: arXiv:math/0412411 — https://arxiv.org/abs/math/0412411

Formalized in this collection; the authors of the paper were not involved.

Studies injectivity of frame-coefficient absolute values modulo global phase in real and complex
finite dimensions. Generic real phase retrieval and the minimal-count full-spark criterion.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.2 (real frames) | `TopComb.PhaseRetrieval.exists_open_dense_doesPR_rankOne` | proved | For m≥2r−1, an open dense subset of families of m real vectors has phase retrieval through their rank-one quadratic forms. |
| Corollary 2.6 | `TopComb.PhaseRetrieval.FullSpark.doesPR` | proved | If every r rows are independent and m≥2r−1, measurements recover real vectors modulo sign. |
| Corollary 2.7(1) | `TopComb.PhaseRetrieval.doesPR_rankOne_iff_fullSpark` | proved | At m=2r−1, phase retrieval holds exactly when every r rows are independent. |
| Theorem 2.2 (minimal-count open dense locus) | `TopComb.PhaseRetrieval.isOpen_dense_doesPR_rankOne` | proved | At the threshold the phase-retrieving locus itself is open and dense. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PhaseRetrieval.exists_open_dense_doesPR_rankOne` | [Lean file](../../lib/TopComb/PhaseRetrieval/GenericTopology.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |
| `TopComb.PhaseRetrieval.FullSpark.doesPR` | [Lean file](../../lib/TopComb/PhaseRetrieval/Generic.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |
| `TopComb.PhaseRetrieval.doesPR_rankOne_iff_fullSpark` | [Lean file](../../lib/TopComb/PhaseRetrieval/GenericConverse.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |
| `TopComb.PhaseRetrieval.isOpen_dense_doesPR_rankOne` | [Lean file](../../lib/TopComb/PhaseRetrieval/GenericTopology.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |

## Differences from the paper

The statement is encoded by squared rank-one measurements xᵀwᵢwᵢᵀx rather than absolute values of
inner products; equality is equivalent for real vectors. The open dense subset is taken in the space
of all families and thus includes a generic subset of frames.

A family of N vectors in ℝ^M is w : Fin N → Fin M → ℝ; full spark (FullSpark w) means every M of the
vectors have nonzero determinant. In the 2M−1 case the count uses natural-number subtraction, so N =
0 when M = 0.

Genericity is read topologically (open dense in (ℝ^M)^N with the product topology); the paper's
genericity is algebraic (Zariski open, as described in arXiv:1302.4618). The open dense set used is
the set of full spark families, the complement of the zero sets of finitely many determinants.


## Not formalized

- Complex frames (§3); the minimum-count obstruction of Proposition 2.5, nonnecessity of full spark
  for larger m in Corollary 2.7(2), general complement-property equivalence in Theorem 2.8, and
  generic partial reconstruction below threshold (2.9) not mapped.
- The necessity of N ≥ 2M − 1 for real phase retrieval was not found as a library statement; the
  complement-property characterization (Theorem 3 of arXiv:1302.4618, attributed there to this
  paper) is not formalized as such.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/S1063520305000667
- https://doi.org/10.1016/j.acha.2005.07.001
- https://arxiv.org/pdf/math/0412411 (preprint title On signal reconstruction without noisy phase,
  §2)
- https://www.academia.edu/17797041/On_signal_reconstruction_without_phase (journal version
  Corollaries 2.6,2.7 and Theorem 2.8)
- A. S. Bandeira, J. Cahill, D. G. Mixon, A. A. Nelson, Saving phase: Injectivity and stability for
  phase retrieval, arXiv:1302.4618, §§2.1–2.2 (secondary summary of the real-case statements)

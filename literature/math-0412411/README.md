# On signal reconstruction without phase

R. Balan, P. G. Casazza, D. Edidin, *On signal reconstruction without phase*, Applied and
Computational Harmonic Analysis 20(3), 345–356 (2006).

Source: arXiv:math/0412411 — https://arxiv.org/abs/math/0412411

Formalized in this collection; the authors of the paper were not involved.

Injectivity of the absolute values of frame coefficients modulo a global phase, in real and complex
finite dimensions. The generic real and complex theorems, the complement property, and the lower
bounds for the number of vectors.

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
| Theorem 2.8 | `TopComb.PhaseRetrieval.retrievesPhase_real_iff_complement_property` | proved | In a real finite-dimensional inner product space a finite family retrieves phase exactly when, for every subset of indices, the subset or its complement spans. |
| Theorem 2.8 (1)⇒(2), Proposition 3.5 | `TopComb.PhaseRetrieval.RetrievesPhase.complement_property` | proved | The complement property is necessary over ℝ and over ℂ. |
| Proposition 2.5 | `TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_sub_one_le_card` | proved | A family that retrieves phase in dimension N has at least 2N − 1 vectors. |
| Proposition 3.6 | `TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_le_card_complex` | proved | Over ℂ and for N ≥ 2 at least 2N vectors are needed. For N = 1 one nonzero vector suffices. |
| Corollary 2.7(2) | `TopComb.PhaseRetrieval.exists_retrievesPhase_not_linearIndependent` | proved | For N ≥ 2 and M ≥ 2N there are M vectors in ℝᴺ that retrieve phase although some N of them are dependent. |
| Theorem 2.9 | `TopComb.PhaseRetrieval.exists_open_dense_generic_reconstruction` | proved | For M ≥ N + 1 and an open dense set of families of M real vectors, the vectors x that are determined up to sign contain an open dense set. |
| Theorem 3.3 | `TopComb.PhaseRetrieval.isOpen_dense_retrievesPhase_complex` | proved | For M ≥ 4N − 2 the families of M vectors in ℂᴺ that retrieve phase form an open dense set. |
| Theorem 3.3 (openness) | `TopComb.PhaseRetrieval.isOpen_retrievesPhase_complex` | proved | The set of phase retrieving families is open for every M. |
| Theorem 3.4 | `TopComb.PhaseRetrieval.ae_exists_open_dense_reconstruction_complex` | proved-weaker | For M ≥ 2N and almost every family of M vectors in ℂᴺ, with respect to any additive Haar measure, the vectors determined up to a phase contain an open dense set. The paper says "for a generic frame"; here "generic" is read as "almost every". |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PhaseRetrieval.exists_open_dense_doesPR_rankOne` | [Lean file](../../lib/TopComb/PhaseRetrieval/GenericTopology.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |
| `TopComb.PhaseRetrieval.FullSpark.doesPR` | [Lean file](../../lib/TopComb/PhaseRetrieval/Generic.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |
| `TopComb.PhaseRetrieval.doesPR_rankOne_iff_fullSpark` | [Lean file](../../lib/TopComb/PhaseRetrieval/GenericConverse.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |
| `TopComb.PhaseRetrieval.isOpen_dense_doesPR_rankOne` | [Lean file](../../lib/TopComb/PhaseRetrieval/GenericTopology.lean) | [Audit](../../lib/Audit/PhaseRetrieval.lean) |
| `TopComb.PhaseRetrieval.retrievesPhase_real_iff_complement_property` | [Lean file](../../lib/TopComb/PhaseRetrieval/Frames.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.RetrievesPhase.complement_property` | [Lean file](../../lib/TopComb/PhaseRetrieval/Frames.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_sub_one_le_card` | [Lean file](../../lib/TopComb/PhaseRetrieval/Frames.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.RetrievesPhase.two_mul_finrank_le_card_complex` | [Lean file](../../lib/TopComb/PhaseRetrieval/Frames.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.exists_retrievesPhase_not_linearIndependent` | [Lean file](../../lib/TopComb/PhaseRetrieval/Frames.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.exists_open_dense_generic_reconstruction` | [Lean file](../../lib/TopComb/PhaseRetrieval/Frames.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.isOpen_dense_retrievesPhase_complex` | [Lean file](../../lib/TopComb/PhaseRetrieval/ComplexGeneric.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.isOpen_retrievesPhase_complex` | [Lean file](../../lib/TopComb/PhaseRetrieval/ComplexGeneric.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |
| `TopComb.PhaseRetrieval.ae_exists_open_dense_reconstruction_complex` | [Lean file](../../lib/TopComb/PhaseRetrieval/ComplexGenericVectors.lean) | [Audit](../../lib/Audit/PhaseRetrievalFrames.lean) |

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

The complex statements use a bound for the Hausdorff dimension of a smooth image instead of the
dimension count for Grassmannians in the paper.

Theorem 3.1 is the formulation of Theorem 3.3 for the Grassmannian and has no separate statement.


## Not formalized

- Theorem 3.4 with an open dense set of families in place of almost every family.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/S1063520305000667
- https://doi.org/10.1016/j.acha.2005.07.001
- https://arxiv.org/pdf/math/0412411 (preprint title On signal reconstruction without noisy phase,
  §2)
- https://www.academia.edu/17797041/On_signal_reconstruction_without_phase (journal version
  Corollaries 2.6,2.7 and Theorem 2.8)
- A. S. Bandeira, J. Cahill, D. G. Mixon, A. A. Nelson, Saving phase: Injectivity and stability for
  phase retrieval, arXiv:1302.4618, §§2.1–2.2 (secondary summary of the real-case statements)

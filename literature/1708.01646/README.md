# Matrix rigidity and the Croot-Lev-Pach lemma

Zeev Dvir, Benjamin Edelman, *Matrix rigidity and the Croot-Lev-Pach lemma*, arXiv (2017).

Source: arXiv:1708.01646 — https://arxiv.org/abs/1708.01646

Formalized in this collection; the authors of the paper were not involved.

Let 𝔽_q be a finite field and let N = qⁿ. For every ε > 0 there is ε' > 0 such that for large n and
every function f from 𝔽_qⁿ to 𝔽_q the N × N matrix (f(x + y)) has rank at most N^(1 - ε') after a
change of at most N^(1 + ε) entries. The proof uses the lemma of Croot, Lev and Pach. Theorem 1.3
and all numbered statements of Section 2: Lemma 2.1, Claims 2.2 and 2.3 and Corollary 2.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.PolynomialMethod.exists_forall_matrixRigidity_le` | proved | For q and ε > 0 there are ε' > 0 and n₀ such that for every field K with q elements, all n ≥ n₀ and all functions f from Kⁿ to K the matrix M = (f(x + y)) satisfies R_M(N^(1 - ε')) ≤ N^(1 + ε), where N = qⁿ. |
| Theorem 1.3, with the matrix of small rank | `TopComb.PolynomialMethod.exists_forall_exists_rank_le_hammingDist_le` | proved | With the same order of the quantifiers some matrix of rank at most N^(1 - ε') differs from (f(x + y)) in at most N^(1 + ε) entries. |
| Definition 1.1 | `TopComb.matrixRigidity_le_iff` | proved | The rigidity R_M(r) is at most k if and only if some matrix of rank at most r differs from M in at most k entries. |
| Introduction, a general upper bound | `TopComb.matrixRigidity_le_sub_sq` | proved | For every N × N matrix M over a field one has R_M(r) ≤ (N - r)² for r ≤ N. |
| Lemma 2.1 (Croot, Lev and Pach) | `TopComb.PolynomialMethod.rank_eval_add_le` | proved | If P is a polynomial of degree at most d in n variables over a field with q elements, with exponents at most q - 1, then the matrix (P(x + y)) has rank at most 2 m_{⌊d/2⌋}(q, n). |
| Section 2, the dimension | `TopComb.PolynomialMethod.finrank_reducedPolynomials` | proved | The space of the polynomials of degree at most d with exponents at most q - 1 has dimension m_d(q, n). |
| Claim 2.2 | `TopComb.PolynomialMethod.exists_le_monomialCount` | proved | For q ≥ 2 and ε > 0 there is δ with 0 < δ < 1 such that m_{(1 - δ)(q - 1)n}(q, n) ≥ qⁿ - q^(εn) for all n. |
| Claim 2.3 | `TopComb.exists_mem_card_repr_ne_le` | proved | If W is a subspace of a finite-dimensional space V with a given basis, then every vector of V becomes an element of W after a change of at most dim V - dim W coordinates. |
| Corollary 2.4 | `TopComb.PolynomialMethod.exists_mem_reducedPolynomials_card_ne_le` | proved | Every function from Kⁿ to K, where K has q elements, differs in at most qⁿ - m_d(q, n) points from a polynomial of degree at most d with exponents at most q - 1. |
| Proof of Theorem 1.3, the Chernoff–Hoeffding bound | `TopComb.PolynomialMethod.exists_monomialCount_le` | proved | For q ≥ 2 and 0 < δ ≤ 1/2 there is ε > 0 such that m_{(1/2 - δ)(q - 1)n}(q, n) ≤ q^((1 - ε)n) for all n. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolynomialMethod.exists_forall_matrixRigidity_le` | [Lean file](../../lib/TopComb/PolynomialMethod/SumMatrixRigidity.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.PolynomialMethod.exists_forall_exists_rank_le_hammingDist_le` | [Lean file](../../lib/TopComb/PolynomialMethod/SumMatrixRigidity.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.matrixRigidity_le_iff` | [Lean file](../../lib/TopComb/LinAlg/MatrixRigidity.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.matrixRigidity_le_sub_sq` | [Lean file](../../lib/TopComb/LinAlg/MatrixRigidity.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.PolynomialMethod.rank_eval_add_le` | [Lean file](../../lib/TopComb/PolynomialMethod/CrootLevPach.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.PolynomialMethod.finrank_reducedPolynomials` | [Lean file](../../lib/TopComb/PolynomialMethod/CrootLevPach.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.PolynomialMethod.exists_le_monomialCount` | [Lean file](../../lib/TopComb/PolynomialMethod/MonomialCount.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.exists_mem_card_repr_ne_le` | [Lean file](../../lib/TopComb/LinAlg/MatrixRigidity.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.PolynomialMethod.exists_mem_reducedPolynomials_card_ne_le` | [Lean file](../../lib/TopComb/PolynomialMethod/CrootLevPach.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |
| `TopComb.PolynomialMethod.exists_monomialCount_le` | [Lean file](../../lib/TopComb/PolynomialMethod/MonomialCount.lean) | [Audit](../../lib/Audit/MatrixRigidity.lean) |

## Differences from the paper

In Theorem 1.3 the numbers ε' and n₀ depend only on q and ε, and not on f.

The rigidity and the number m_d have natural numbers as indices. A real index is replaced by its
integer part, which gives the same condition on ranks and degrees.

Corollary 2.4 holds for all d; the paper states it for d ≤ n and uses it for d = (1 - δ)(q - 1)n.
The points x are in 𝔽_qⁿ, in place of the printed 𝔽_2ⁿ.

Claim 2.2 holds for all integers q ≥ 2 and all n, in place of prime powers and large n.

Claim 2.2 and the bound in the proof of Theorem 1.3 are proved with exponential moments, in place of
a comparison with binomial coefficients.

The factor 2 of Lemma 2.1 is kept in the proof of Theorem 1.3 and absorbed in the exponent.


## Not formalized

- Theorem 1.2 of Valiant on linear circuits, the rigidity of almost all matrices, the lower bounds
  for explicit matrices and the theorem of Alman and Williams on Hadamard matrices, which the
  introduction quotes.
- The open questions on functions with values in fields of characteristic 0 and on other groups.

## Sources consulted

- arXiv:1708.01646v1 (full text)

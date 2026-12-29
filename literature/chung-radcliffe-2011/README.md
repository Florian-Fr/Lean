# On the spectra of general random graphs

Fan Chung, Mary Radcliffe, *On the spectra of general random graphs*, Electronic Journal of
Combinatorics 18(1), Paper 215 (2011).

Source: doi:10.37236/702 — https://doi.org/10.37236/702

Formalized in this collection; the authors of the paper were not involved.

The eigenvalues of the adjacency matrix and of the normalized Laplacian of a random graph with
independent edges are close to those of the mean. Consequences concern random graphs with given
expected degrees, power law graphs and G(n,p); a concentration inequality for matrix martingales is
added. Theorems 1 and 2, and Theorem 5 for real symmetric matrices.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.RandomGraphSpectra.simpleGraph_adjacency_eigenvalues` | proved | If the maximal expected degree is at most Δ and Δ ≥ (4/9) log(2n/ε), then with probability at least 1 − ε all eigenvalues of A and Ā, in decreasing order, differ by less than √(4Δ log(2n/ε)). Every n is allowed; the paper has n sufficiently large. |
| Theorem 2 | `TopComb.RandomGraphSpectra.simpleGraph_laplacian_eigenvalues` | proved | If all expected degrees are at least δ > 0, then with probability at least 1 − ε all eigenvalues of the normalized Laplacians of G and of the matrix of edge probabilities differ by at most 3√(3 log(4n/ε)/δ). The paper assumes δ > k(ε) log n. |
| Theorem 1, edge weights | `TopComb.RandomGraphSpectra.adjacency_eigenvalues` | proved | The same for independent edge weights in [0,1], loops allowed. |
| Theorem 2, edge weights | `TopComb.RandomGraphSpectra.laplacian_eigenvalues` | proved | The same for independent edge weights in [0,1], loops allowed. |
| Theorem 1, operator norm | `TopComb.RandomGraphSpectra.adjacency_norm` | proved | The bound for the operator norm of A − Ā. |
| Theorem 2, operator norm | `TopComb.RandomGraphSpectra.laplacian_norm` | proved | The bound for the operator norm of the difference of the normalized Laplacians. |
| Theorem 5, real symmetric matrices | `TopComb.matrix_bernstein_sub_mean` | proved-weaker | P(‖X − EX‖ ≥ a) ≤ 2n exp(−a²/(2v + 2Ma/3)) for a sum X of independent random real symmetric matrices with deviations of norm at most M and ‖Σ var Xᵢ‖ ≤ v. The paper has complex Hermitian matrices. |
| Lemma 3, real symmetric matrices | `TopComb.integral_trace_exp_add_le` | proved-weaker | E tr exp(H + X) ≤ tr exp(H + log E e^X) for a fixed real symmetric matrix H and a bounded random real symmetric matrix X. The paper has complex Hermitian matrices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RandomGraphSpectra.simpleGraph_adjacency_eigenvalues` | [Lean file](../../lib/TopComb/Probability/RandomGraphSpectra.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |
| `TopComb.RandomGraphSpectra.simpleGraph_laplacian_eigenvalues` | [Lean file](../../lib/TopComb/Probability/RandomGraphSpectra.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |
| `TopComb.RandomGraphSpectra.adjacency_eigenvalues` | [Lean file](../../lib/TopComb/Probability/RandomGraphSpectra.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |
| `TopComb.RandomGraphSpectra.laplacian_eigenvalues` | [Lean file](../../lib/TopComb/Probability/RandomGraphSpectra.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |
| `TopComb.RandomGraphSpectra.adjacency_norm` | [Lean file](../../lib/TopComb/Probability/RandomGraphSpectra.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |
| `TopComb.RandomGraphSpectra.laplacian_norm` | [Lean file](../../lib/TopComb/Probability/RandomGraphSpectra.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |
| `TopComb.matrix_bernstein_sub_mean` | [Lean file](../../lib/TopComb/Probability/MatrixBernstein.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |
| `TopComb.integral_trace_exp_add_le` | [Lean file](../../lib/TopComb/LinAlg/LiebTrace.lean) | [Audit](../../lib/Audit/RandomGraphSpectra.lean) |

## Differences from the paper

The bound of Theorem 2 holds for every δ > 0: the difference of two normalized Laplacians has norm
at most 2, so the statement is trivial if √(3 log(4n/ε)/δ) ≥ 2/3.

Theorem 5 and Lemma 3 are stated for real symmetric matrices, the case that is used for graphs.

Theorem 9 assumes that the least expected degree is c·i₀^(−1/(β−1)) = m·n^(β/(1−β)) and is much
larger than log n. In the notation of the paper c·i₀^(−1/(β−1)) is the maximal expected degree m,
and m·n^(β/(1−β)) is less than 1 since m ≤ n. The least weight is c(n+i₀−1)^(−1/(β−1)); with this
number in place of the printed one the statement is a case of Theorem 4. The theorem is not
formalized.


## Not formalized

- Theorems 3 and 4, on the spectra of random graphs with given expected degrees.
- Theorems 6 and 7, on the random graph G(n,p), which are the cases of equal edge probabilities of
  Theorems 1 and 2.
- Theorems 8 and 9, on random power law graphs.
- Theorem 10, the concentration inequality for matrix martingales, and Theorem 5 for complex
  Hermitian matrices.

## Sources consulted

- Electronic Journal of Combinatorics 18 (2011), #P215 (the published paper, 14 pages; read in full)

# On the Connectivity of the Vietoris-Rips Complex of a Hypercube Graph

M. Bendersky, J. Grbić, *On the Connectivity of the Vietoris-Rips Complex of a Hypercube Graph*,
arXiv preprint (v1, 10 November 2023).

Source: arXiv:2311.06407 — https://arxiv.org/abs/2311.06407

Formalized in this collection; the authors of the paper were not involved.

Gives connectivity lower bounds for Rips complexes of hypercubes by total domination of
complementary distance graphs. Theorem 2.3 and counting lemma; the lower bound is stated using a
ceiling.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 2.2 | `TopComb.HammingVR.card_far_vertices` | proved | The number of vertices in a cube face farther than the scale equals the corresponding tail of the binomial sum; full cube yields the complement graph degree. |
| Theorem 2.3 | `TopComb.HammingVR.connGE_realization` | proved | If α=2^(n−1)/Σ_{i>k}binom(n,i) and k<n, Lean proves connectivity ≥ceil(α)−2. This equals the paper’s k′−1 for k′=floor(α) when α is nonintegral and α−1 when integral. |
| Theorem 2.3, simplex scale separately | `TopComb.HammingVR.connGE_vr_of_le` | proved | For scale k≥n the Rips complex is a simplex, and all connectivity levels follow. |
| Theorem 2.3 (bound for every integer m ≤ α−2) | `TopComb.HammingVR.connGE_realization_of_le` | proved | For k<n, the realization of VR(Q_n, k) is m-connected for every integer m ≤ 2^(n−1)/Σ_{i>k}binom(n,i) − 2; derived from connGE_realization, and the form in which Theorem 21 of arXiv:2604.01510 uses it. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HammingVR.card_far_vertices` | [Lean file](../../lib/TopComb/Rips/Hamming.lean) | [Audit](../../lib/Audit/HammingCube.lean) |
| `TopComb.HammingVR.connGE_realization` | [Lean file](../../lib/TopComb/Rips/Hamming.lean) | [Audit](../../lib/Audit/HammingCube.lean) |
| `TopComb.HammingVR.connGE_vr_of_le` | [Lean file](../../lib/TopComb/Rips/Hamming.lean) | [Audit](../../lib/Audit/HammingCube.lean) |
| `TopComb.HammingVR.connGE_realization_of_le` | [Lean file](../../lib/TopComb/Rips/Hamming.lean) | [Audit](../../lib/Audit/HammingCube.lean) |

## Differences from the paper

The theorem uses a natural-number scale (equivalent to flooring a nonnegative rational scale for
Hamming metrics); the ceiling expression avoids the printed case split.

Q_n is Fin n → Bool with the Hamming distance; VR(Q_n, r) is the clique complex of the graph joining
words at distance at most r (TopComb.HammingVR.vr, used as the flag complex HammingVR.complex, equal
to it by definition), and connectivity is that of its geometric realization (ConnGE). For r ≥ n the
sum in α is empty.

The proof follows the paper, with the bound of Theorem 1.3 (cited there) in the form of a clique
complex connectivity bound in the library.


## Not formalized

- Proposition 2.4, relating nontrivial classes represented by cross-polytope boundaries to total
  dominating sets, is not mapped.

## Sources consulted

- https://arxiv.org/pdf/2311.06407 (Lemma 2.2, Theorem 2.3, Proposition 2.4)
- https://arxiv.org/abs/2311.06407v1 (Theorem 2.3 compared; arXiv lists no journal reference)

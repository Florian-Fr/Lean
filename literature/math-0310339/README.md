# Box complexes, neighborhood complexes, and the chromatic number

Péter Csorba, Carsten Lange, Ingo Schurr, Arnold Wassmer, *Box complexes, neighborhood complexes,
and the chromatic number*, Journal of Combinatorial Theory, Series A 108(1), 159–168 (2004).

Source: arXiv:math/0310339 — https://arxiv.org/abs/math/0310339

Formalized in this collection; the authors of the paper were not involved.

The Lovász complex of a graph is a strong ℤ/2-deformation retract of its box complex, and a graph
without K_{ℓ,m} has a box complex of index at most ℓ + m − 3. The K_{ℓ,m}-theorem with sharpness
(Section 4) and the deformation retraction (Section 5).

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 4, K_{ℓ,m}-theorem | `TopComb.Lovasz.succ_ind_boxComplex_add_two_le_of_free` | proved | For ℓ, m ≥ 1 and a finite graph G without K_{ℓ,m} as a subgraph, (ind B(G) + 1) + 2 ≤ ℓ + m with ind ∅ = −1; this is ind B(G) ≤ ℓ + m − 3. |
| Section 4, sharpness | `TopComb.Lovasz.ind_boxComplex_top` | proved | ind B(K_{d+2}) = d. With d = ℓ + m − 3 and TopComb.Lovasz.free_completeBipartiteGraph_top (K_n contains no K_{ℓ,m} for n < ℓ + m) the bound is attained by K_{ℓ+m−1}. |
| Section 5, deformation retraction | `TopComb.Lovasz.exists_equivariant_deformationRetraction` | proved | There are equivariant maps i : \|L(G)\| → \|B(G)\| and r : \|B(G)\| → \|L(G)\|, i an embedding, r ∘ i = id, and a homotopy from the identity to i ∘ r that is equivariant at every time and fixes the image of i. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Lovasz.succ_ind_boxComplex_add_two_le_of_free` | [Lean file](../../lib/TopComb/Index/CompleteBipartiteBound.lean) | [Audit](../../lib/Audit/BoxComplexRetraction.lean) |
| `TopComb.Lovasz.ind_boxComplex_top` | [Lean file](../../lib/TopComb/Index/CompleteBipartiteBound.lean) | [Audit](../../lib/Audit/BoxComplexRetraction.lean) |
| `TopComb.Lovasz.exists_equivariant_deformationRetraction` | [Lean file](../../lib/TopComb/Index/BoxComplexRetraction.lean) | [Audit](../../lib/Audit/BoxComplexRetraction.lean) |

## Differences from the paper

The graph need not be connected.

The paper embeds L(G) as a subcomplex of the shore subdivision after a choice of one set in each
pair {A, CN(A)}, and retracts in several steps. In Lean the embedding cuts the weighted chain of
closed sets at total weight 1/2 and the homotopy is given by a formula.

The bound follows from the count of the closed sets with fewer than ℓ elements or fewer than m
common neighbors in a chain; the paper also derives it through its halved doubled Lovász complex.


## Not formalized

- The shore subdivision and the intermediate complexes DL(G) and HDL(G) are not defined in Lean.

## Sources consulted

- https://arxiv.org/abs/math/0310339 (TeX e-print, all sections)

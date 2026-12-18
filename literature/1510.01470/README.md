# Equivariant maps related to the topological Tverberg conjecture

Samik Basu, Surojit Ghosh, *Equivariant maps related to the topological Tverberg conjecture*,
Homology, Homotopy and Applications 19(1), 155–170 (2017).

Source: arXiv:1510.01470 — https://arxiv.org/abs/1510.01470

Formalized in this collection; the authors of the paper were not involved.

Equivariant maps from universal spaces or joins to representation spheres for cyclic, products of
elementary abelian and dihedral subgroups of symmetric groups. Finite join existence in
representation dimension d≥3 by maps equivariant under the entire symmetric group.

Formalization: Paper packages 2612.02152 and 1702.05466.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollaries 3.4, 3.6, 3.12 (restricted dimension range) | `AdmissiblePrescribable.Final.theorem_9_8_basuGhosh` | proved-weaker | For r≥2 not a prime power, all n, d≥3, Lean gives an S_r-equivariant map [r]^{*(n+1)}→S(W_r^d), whose restriction gives the paper’s subgroups. The paper's finite join results cover d≥1 (dihedral r odd). |
| Corollaries 3.4, 3.6, 3.12 (alternate package) | `AffineTverbergType.theorem_4_5_basuGhosh` | proved-weaker | Same restricted-range symmetric-group result as theorem_9_8_basuGhosh (d ≥ 3), stated in the package of arXiv:1702.05466. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `AdmissiblePrescribable.Final.theorem_9_8_basuGhosh` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/Results/Section9.lean) | [Audit](../../papers/2612.02152/Audit.lean) |
| `AffineTverbergType.theorem_4_5_basuGhosh` | [Lean file](../../papers/1702.05466/AffineTverbergType/Remarks.lean) | [Audit](../../papers/1702.05466/Audit.lean) |

## Differences from the paper

Stronger equivariance group but narrower target dimension d≥3. The paper does not claim the full
symmetric-group map; restriction to its subgroups gives the comparison.

The Lean target is the unit sphere S(W_r^{⊕d}) of r-tuples of vectors of ℝ^d with sum zero.
Restricted to C_r (acting freely on [r] and on W_r by the reduced regular representation) it is the
map of Corollary 3.4; restricted to L_r, the map of Corollary 3.6; restricted to D_r for odd r, with
[r] ≅ D_r/H as a D_r-set and ρ̂ the restriction of W_r, the map of Corollary 3.12 (checked against
arXiv:1510.01470v2). The paper has these for all d ≥ 1 and N ≥ 1 (here N = n+1). The Lean statement
also gives a continuous map [r]^{*(n+1)} → ℝ^d mapping no C_r-orbit to a single point.

The proof goes through the Avvakumov–Karasev–Skopenkov construction in the library TopComb
(lib/TopComb/AKS/); the two Lean names state the same result.


## Not formalized

- d=1,2 for finite joins; infinite universal-space results and Borsuk–Ulam representation
  applications.
- Theorem 3.3, Proposition 3.5 and Theorem 3.11 (maps from universal spaces) and the Borsuk–Ulam
  properties of representations in Section 4 are not formalized.

## Sources consulted

- https://arxiv.org/pdf/1510.01470 (v2, Theorem 3.3, Corollaries 3.4, 3.6, 3.12)
- https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2017/0019/0001/HHA-2017-0019-0001-a008.pdf
- https://arxiv.org/abs/1510.01470v2 (Corollaries 3.4, 3.6 and 3.12 re-read on 2026-12-18; Corollary
  3.12 domain (D_n/H)^{*k} with D_n/H ≅ {1, …, n})

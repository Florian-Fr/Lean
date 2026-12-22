# What makes a neural code convex?

Carina Curto, Elizabeth Gross, Jack Jeffries, Katherine Morrison, Mohamed Omar, Zvi Rosen, Anne
Shiu, Nora Youngs, *What makes a neural code convex?*, SIAM Journal on Applied Algebra and Geometry
1(1), 222–238 (2017).

Source: arXiv:1508.00150 — https://arxiv.org/abs/1508.00150

Formalized in this collection; the authors of the paper were not involved.

Characterizes neural codes without local obstructions; for every simplicial complex there is a
unique minimal code with no local obstructions. Theorem 1.3 (the minimal code) and Lemma 1.4.

Formalization: Paper package 1803.11516 (NeuralCodes).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `NeuralCodes.theorem_1_3` | proved | For every simplicial complex K there is a unique code D with ∅ ∈ D and simplicial complex K such that a code C ∋ ∅ with complex K has no local obstruction iff D ⊆ C. The code is K's nonempty faces with noncontractible link, together with ∅, as in the printed “Moreover”. |
| Lemma 1.4 | `NeuralCodes.lemma_1_4` | proved | Every nonempty word of the minimal code lies in some facet and is the intersection of the facets containing it. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NeuralCodes.theorem_1_3` | [Lean file](../../papers/1803.11516/NeuralCodes/MinimumCode.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.lemma_1_4` | [Lean file](../../papers/1803.11516/NeuralCodes/MinimumCode.lean) | [Audit](../../papers/1803.11516/Audit.lean) |

## Differences from the paper

Local obstructions are the combinatorial ones of Chen–Frick–Shiu (arXiv:1803.11516, Definition
2.14). The paper defines them through RF relationships of a realization, which additionally require
U_σ ∩ U_i ≠ ∅ for i ∈ τ; pair by pair the notions differ, but “no local obstruction” is equivalent
under both (Proposition 4.8 of the paper; proposition_2_18 of 1803.11516).

Codes contain the empty word throughout, including in the uniqueness range, as the paper always
assumes (§1.1).

The explicit description of the minimal code holds by definition of minimumCode.


## Not formalized

- The paper's other results (convexity criteria, the classification of small codes, the examples)
  are not formalized.

## Sources consulted

- https://arxiv.org/abs/1508.00150v4 (TeX and PDF of v4, 21 December 2016: Theorem 1.3 and Lemma
  1.4, p. 4; §1.1; Proposition 4.8 in §4.2; read on 2026-12-21)
- Bibliography of arXiv:1803.11516 (journal reference)

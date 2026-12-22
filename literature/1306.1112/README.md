# Colorful hypergraphs in Kneser hypergraphs

Frédéric Meunier, *Colorful hypergraphs in Kneser hypergraphs*, arXiv preprint (2013).

Source: arXiv:1306.1112 — https://arxiv.org/abs/1306.1112

Formalized in this collection; the authors of the paper were not involved.

For p prime, every proper coloring of a Kneser hypergraph contains a large complete p-partite
subhypergraph with colorful parts. Theorem 1.

Formalization: TopComb library (lib/TopComb/Kneser/ColorfulParts.lean).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.ColorfulParts.colorful_parts` | proved | For p prime, a hypergraph F with ∅ ∉ F and a proper coloring of KG^p(F): there are p parts of edges, pairwise disjoint across parts, with cd^p(F) edges in total, part sizes differing by at most one, and distinct colors within each part. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ColorfulParts.colorful_parts` | [Lean file](../../lib/TopComb/Kneser/ColorfulParts.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

The colorability defect is the standard equivalent form |V| − max{Σ|A_i| : A_1, …, A_p disjoint,
none containing an edge} of the paper's cd^p.

Properness of the coloring is stated on p-tuples of pairwise disjoint edges, equivalent since ∅ ∉ F;
colors take values in an arbitrary type.


## Not formalized

- The paper's further results and applications are not formalized.

## Sources consulted

- https://arxiv.org/abs/1306.1112 (TeX e-print: Theorem 1 and the definition of the colorability
  defect cd^p; read on 2026-12-21)

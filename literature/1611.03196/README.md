# Fair representation by independent sets

Ron Aharoni, Noga Alon, Eli Berger, Maria Chudnovsky, Dani Kotlar, Martin Loebl, Ran Ziv, *Fair
representation by independent sets*, arXiv preprint (cited as published in a Springer volume on the
mathematics of Jiří Matoušek, 2017) (2016).

Source: arXiv:1611.03196 — https://arxiv.org/abs/1611.03196

Formalized in this collection; the authors of the paper were not involved.

Partitions of the vertex set of a path or cycle, and of the edge set of K_{n,n} into three parts,
can be represented almost fairly by an independent set or a matching. Theorem 1.8 (cycles).

Formalization: Paper package 1809.03268 (FairSplittings).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.8 | `FairSplittings.fair_representation_cycle` | proved | For any partition V₁, …, V_m of the vertices of a cycle there is an independent set S with \|S ∩ V_i\| ≥ \|V_i\|/2 − 1 for all i (stated as \|V_i\| ≤ 2(\|S ∩ V_i\| + 1)). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FairSplittings.fair_representation_cycle` | [Lean file](../../papers/1809.03268/FairSplittings/CycleRepresentation.lean) | [Audit](../../papers/1809.03268/Audit.lean) |

## Differences from the paper

Empty parts and cycles with n ≤ 2 vertices (Mathlib's cycleGraph) are allowed; the paper does not
need them.

The proof reduces to Theorem 3.1 of arXiv:1809.03268 after removing one vertex from each nonempty
even part.


## Not formalized

- Theorem 1.7 (the total form for paths), the K_{n,n} results, Conjecture 1.6 and the other theorems
  of the paper are not formalized here.

## Sources consulted

- https://arxiv.org/abs/1611.03196 (TeX e-print: Theorem 1.8 and the numbering of §1; read on
  2026-12-21)
- Bibliography of the arXiv preprint “Fair splitting of colored paths” (published version)

# Contractibility of the orbit space of the p-subgroup complex via Brown–Forman discrete Morse theory

Benjamin Steinberg, *Contractibility of the orbit space of the p-subgroup complex via Brown–Forman
discrete Morse theory*, arXiv preprint (2023).

Source: arXiv:2303.07882 — https://arxiv.org/abs/2303.07882

Formalized in this collection; the authors of the paper were not involved.

A short proof of the theorem of P. Symonds that the orbit space of the complex of p-subgroups is
contractible. The theorem of the paper (Theorem 3.2) and its form for the complex of normal chains,
for which the matching is constructed.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.2 (P. Symonds) | `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset` | proved | The orbit space of the order complex of the nontrivial p-subgroups of a finite group under conjugation is contractible. |
| Section 3, complex of normal chains | `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex` | proved | The orbit space of the complex of the chains of nontrivial p-subgroups that are normal in the greatest member is contractible. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset` | [Lean file](../../lib/TopComb/SubgroupComplexesWebb/OrbitSpace.lean) | [Audit](../../lib/Audit/SubgroupComplexesWebb.lean) |
| `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex` | [Lean file](../../lib/TopComb/SubgroupComplexesWebb/OrbitSpace.lean) | [Audit](../../lib/Audit/SubgroupComplexesWebb.lean) |

## Differences from the paper

Lean states the assumption that p divides the order of the group. Otherwise there are no nontrivial
p-subgroups.

The matching in the proof is the one of the paper: a chain is extended by a Sylow subgroup of its
stabilizer. The paper works with simplicial sets and Theorem 2.1 of K. S. Brown and R. Forman, Lean
with the orbits of chains and a version of discrete Morse theory for them.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/2303.07882v2 (full text; Theorems 2.1 and 3.2, Proposition 3.1)

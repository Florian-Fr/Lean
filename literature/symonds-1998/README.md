# The orbit space of the p-subgroup complex is contractible

Peter Symonds, *The orbit space of the p-subgroup complex is contractible*, Comment. Math. Helv. 73
(1998), 400–405.

Source: doi:10.1007/s000140050061 — https://doi.org/10.1007/s000140050061

Formalized in this collection; the authors of the paper were not involved.

The quotient of the complex of the nontrivial p-subgroups of a finite group by conjugation is
contractible. The theorem, for the complex of all nontrivial p-subgroups and for the complex of
normal chains that is used in the proof.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, p. 400 | `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset` | proved | For a finite group G and a prime p that divides its order, the orbit space of the realization of the order complex of the nontrivial p-subgroups under conjugation is contractible. |
| Proof, the complex Δ of normal chains | `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex` | proved | The orbit space of the complex of the normal chains is contractible. |
| Proof, comparison of the complexes (cited) | `TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_normalChainComplex` | proved | The complex of the normal chains and the complex of all chains are equivariantly homotopy equivalent. |
| Variant for elementary abelian subgroups | `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_elementaryPSubgroupPoset` | proved | The orbit space of the complex of the nontrivial elementary abelian p-subgroups is contractible. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset` | [Lean file](../../lib/TopComb/SubgroupComplexesWebb/OrbitSpace.lean) | [Audit](../../lib/Audit/SubgroupComplexesWebb.lean) |
| `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex` | [Lean file](../../lib/TopComb/SubgroupComplexesWebb/OrbitSpace.lean) | [Audit](../../lib/Audit/SubgroupComplexesWebb.lean) |
| `TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_normalChainComplex` | [Lean file](../../lib/TopComb/SubgroupComplexes/NormalChains.lean) | [Audit](../../lib/Audit/SubgroupComplexes.lean) |
| `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_elementaryPSubgroupPoset` | [Lean file](../../lib/TopComb/SubgroupComplexesWebb/OrbitSpace.lean) | [Audit](../../lib/Audit/SubgroupComplexesWebb.lean) |

## Differences from the paper

The proof is different. The paper shows that the orbit space of the normal chains has trivial
fundamental group and trivial homology. Lean uses a matching of the orbits of the normal chains in
the sense of discrete Morse theory.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Comment. Math. Helv. 73 (1998), 400–405 (full text; the theorem on p. 400)

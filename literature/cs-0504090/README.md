# Discrete Morse theory for free chain complexes

Dmitry N. Kozlov, *Discrete Morse theory for free chain complexes*, C. R. Math. Acad. Sci. Paris 340
(2005), 867–872.

Source: arXiv:cs/0504090 — https://arxiv.org/abs/cs/0504090

Formalized in this collection; the authors of the paper were not involved.

A free chain complex with an acyclic matching of its basis elements is the direct sum of its Morse
complex and of an acyclic complex. Theorem 2.1, Proposition 1.3, Definitions 1.1, 1.2 and 1.4, the
change of basis in Section 1 and Remark 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.FreeChain.nonempty_iso_morseComplex_biprod` | proved | A free chain complex with an acyclic matching is the direct sum of its Morse complex and of an acyclic complex, which is a direct sum of one atom complex for each matched pair. |
| Abstract | `TopComb.FreeChain.quasiIso_morseComplex` | proved | A free chain complex and its Morse complex are quasi-isomorphic. |
| Theorem 2.1 as a homotopy equivalence | `TopComb.FreeChain.nonempty_homotopyEquiv_morseComplex` | proved | A free chain complex and its Morse complex are homotopy equivalent. |
| Remark 2 | `TopComb.FreeChain.nonempty_homology_iso_morseComplex` | proved | The homology of the complex is that of its Morse complex, also if the complex is unbounded in both directions. |
| Proposition 1.3 | `TopComb.FreeChain.isAcyclic_iff_exists_linearOrder` | proved | A matching is acyclic if and only if there is a linear extension of the poset of basis elements in which the elements of each pair are consecutive. The extension can be chosen such that it does not decrease the rank on the critical elements and the lower elements of pairs. |
| Definition 1.2 | `TopComb.FreeChain.isAcyclic_iff_not_exists_cycle` | proved | Acyclic matchings in terms of cycles of distinct basis elements. |
| Definition 1.4 | `TopComb.FreeChain.morseComplex_d` | proved | The boundary of a critical basis element in the Morse complex is the weighted sum over the alternating paths that begin at the element. |
| Section 1, change of basis | `TopComb.FreeChain.exists_unitsSMul_basis` | proved | The lower elements of the pairs can be multiplied by units such that the weights of the pairs become 1 and the Morse complex does not change. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FreeChain.nonempty_iso_morseComplex_biprod` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |
| `TopComb.FreeChain.quasiIso_morseComplex` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |
| `TopComb.FreeChain.nonempty_homotopyEquiv_morseComplex` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |
| `TopComb.FreeChain.nonempty_homology_iso_morseComplex` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |
| `TopComb.FreeChain.isAcyclic_iff_exists_linearOrder` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |
| `TopComb.FreeChain.isAcyclic_iff_not_exists_cycle` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |
| `TopComb.FreeChain.morseComplex_d` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |
| `TopComb.FreeChain.exists_unitsSMul_basis` | [Lean file](../../lib/TopComb/Morse/FreeChainComplex.lean) | [Audit](../../lib/Audit/FreeChainComplex.lean) |

## Differences from the paper

The complex may be unbounded in both directions in Theorem 2.1 as well.

The formal proof uses the homological perturbation lemma instead of a sequence of changes of the
basis.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:cs/0504090v1 (full text)

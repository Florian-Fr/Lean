# Relative Leray numbers via spectral sequences

Gil Kalai, Roy Meshulam, *Relative Leray numbers via spectral sequences*, preprint (2020).

Source: arXiv:2002.06630 — https://arxiv.org/abs/2002.06630

Formalized in this collection; the authors of the paper were not involved.

The topological colorful Helly theorem for Leray complexes and matroids is extended to a relative
setting: only the homology of those induced subcomplexes counts that are obtained by deleting a face
of a second complex. Theorem 1.6, Propositions 2.1 and 2.3 and a form of Corollary 3.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.6 | `TopComb.Leray.exists_eRk_compl_le_relativeLerayNumber` | proved | If a matroid M contains the Alexander dual of Y and is contained in X, then some face of X has a complement of rank at most the Leray number of X relative to Y. |
| Theorem 1.6 with a bound | `TopComb.Leray.IsRelativeLeray.exists_eRk_compl_le` | proved | The same for a complex that is d-Leray relative to Y; the face lies in Y or consists of all vertices. |
| Theorem 1.4 | `TopComb.Leray.exists_eRk_compl_le_lerayNumber` | proved | The theorem for Leray complexes and matroids of an earlier paper of the authors, as a special case. |
| Theorem 1.3 | `TopComb.Leray.IsLeray.exists_colorClass_mem_of_injOn` | proved | The topological colorful Helly theorem as a special case. |
| Proposition 2.1 | `TopComb.Leray.relativeLerayNumber_eq_iInf_link` | proved | Relative Leray numbers are determined by the homology of the links of the faces of Y. |
| Proposition 2.3 | `TopComb.Leray.linkDeletionVanishing_add_one_iff` | proved | The two forms of the condition on links and deletions are equivalent. |
| Corollary 3.3, a weaker form | `TopComb.Leray.exists_not_acyc_of_union_eq_inter` | proved-weaker | A family of complexes indexed by the flats of a matroid has a member with nonzero homology in some degree p - 1 with p at most ρ(V) - ρ(K) - 1. The paper has equality. |
| Section 4, criterion for links | `TopComb.Leray.exists_indep_notMem_of_acyc_link` | proved | A condition on the homology of links under which some independent set is not a face. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.exists_eRk_compl_le_relativeLerayNumber` | [Lean file](../../lib/TopComb/Leray/RelativeMatroid.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |
| `TopComb.Leray.IsRelativeLeray.exists_eRk_compl_le` | [Lean file](../../lib/TopComb/Leray/RelativeMatroid.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |
| `TopComb.Leray.exists_eRk_compl_le_lerayNumber` | [Lean file](../../lib/TopComb/Leray/RelativeMatroid.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |
| `TopComb.Leray.IsLeray.exists_colorClass_mem_of_injOn` | [Lean file](../../lib/TopComb/Leray/RelativeMatroid.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |
| `TopComb.Leray.relativeLerayNumber_eq_iInf_link` | [Lean file](../../lib/TopComb/Leray/Relative.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |
| `TopComb.Leray.linkDeletionVanishing_add_one_iff` | [Lean file](../../lib/TopComb/Leray/Relative.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |
| `TopComb.Leray.exists_not_acyc_of_union_eq_inter` | [Lean file](../../lib/TopComb/Leray/RelativeFlats.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |
| `TopComb.Leray.exists_indep_notMem_of_acyc_link` | [Lean file](../../lib/TopComb/Leray/RelativeFacewise.lean) | [Audit](../../lib/Audit/RelativeLerayNumbers.lean) |

## Differences from the paper

The proofs use Alexander duality and the matroid version of the topological Hall theorem, in place
of a spectral sequence.

Propositions 2.1 and 2.3 hold over every commutative ring.


## Not formalized

- Proposition 3.1, the spectral sequence.
- Corollary 3.3 with equality of degrees.

## Sources consulted

- arXiv:2002.06630v2 (full text)

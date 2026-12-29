# Higher chordality: from graphs to complexes

Karim A. Adiprasito, Eran Nevo, Jose A. Samper, *Higher chordality: from graphs to complexes*, to
appear in Proc. Amer. Math. Soc. (2015).

Source: arXiv:1503.05620 — https://arxiv.org/abs/1503.05620

Formalized in this collection; the authors of the paper were not involved.

A complex without missing faces of dimension greater than k that is decomposition chordal in the
degrees k, …, 2k − 1 is chordal in all higher degrees and k-Leray. Theorem 1.2, Theorem 5.1,
Proposition 5.3, the lemmas on links, joins and gluing, Proposition 6.3, and Theorem 6.10 with a
stronger separation condition.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.Leray.propagation_of_chordality` | proved | If all missing faces have dimension at most k and the complex is decomposition chordal in the degrees k, …, 2k − 1, then it is decomposition chordal in all degrees from k on and k-Leray. |
| Theorem 5.1, (1) to (4) | `TopComb.MonomialIdeals.isResolutionChordal_tfae` | proved | Resolution chordality in the degrees k, …, 2k − 1, resolution chordality in all degrees from k on, the Leray property and the bound k for the regularity of the face ring are equivalent over a field. |
| Theorem 5.1 | `TopComb.MonomialIdeals.isResolutionChordal_tfae_linear` | proved | If all missing faces have dimension k, these properties are equivalent to a linear resolution of the face ideal and to the Cohen–Macaulay property of the Alexander dual. |
| Theorem 5.1, (1) implies (3) | `TopComb.Leray.isLeray_of_isResolutionChordal` | proved | The propagation theorem for resolution chordality holds over every commutative ring. |
| Proposition 5.3 | `TopComb.Leray.exists_isResolutionChordal_not_isLeray` | proved | The join of the boundaries of two k-simplices is resolution chordal in the degrees k, …, 2k − 2 over every field and is not k-Leray. |
| Fact 3.1 (1) | `TopComb.MonomialIdeals.isDecompositionChordal_one_iff_isChordal` | proved | A finite graph is decomposition 1-chordal over a field if and only if it is chordal. |
| Fact 3.1 (2) | `TopComb.Leray.isDecompositionChordal_iff_cliqueComplex` | proved | A complex is decomposition k-chordal if and only if its k-clique complex is resolution k-chordal. |
| Fact 3.1 (4) | `TopComb.Leray.isResolutionChordal_iff` | proved | A complex is resolution k-chordal if and only if the reduced homology in degree k vanishes for all induced subcomplexes. |
| Lemma 4.3 | `TopComb.Leray.IsResolutionChordal.link` | proved | Resolution k-chordality passes to links. |
| Lemma 4.5 | `TopComb.Leray.isResolutionChordal_of_blockJoin` | proved | If the join of a complex with the support of a nonzero cycle is chordal in the sum of the degrees, then the complex is chordal, over a field. |
| Lemma 4.6 (i) | `TopComb.Leray.IsResolutionChordal.union` | proved | The gluing lemma for two chordal complexes with a chordal intersection. |
| Lemma 4.6 (ii) | `TopComb.Leray.IsResolutionChordal.union_of_relative` | proved | The gluing lemma with a relative condition for one of the complexes. |
| Lemma 4.6 (iii) | `TopComb.Leray.IsResolutionChordal.of_union` | proved | If the union and the intersection of two complexes are chordal, then both complexes are chordal. |
| Proposition 6.3 | `TopComb.Leray.isDecompositionChordal_of_isDirac` | proved | Every k-Dirac complex is decomposition k-chordal over every commutative ring. |
| Theorem 6.10 | `TopComb.Leray.isDecompositionChordal_extendedLink` | proved | Reverse propagation: an extended link that is a two-sided homology cut and separates the two sides in the clique complex in the next dimension is decomposition chordal in one degree less. The separation is required for all faces of the two sides, which is the condition that the proof uses. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.propagation_of_chordality` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.MonomialIdeals.isResolutionChordal_tfae` | [Lean file](../../lib/TopComb/MonomialIdeals/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.MonomialIdeals.isResolutionChordal_tfae_linear` | [Lean file](../../lib/TopComb/MonomialIdeals/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.isLeray_of_isResolutionChordal` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.exists_isResolutionChordal_not_isLeray` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.MonomialIdeals.isDecompositionChordal_one_iff_isChordal` | [Lean file](../../lib/TopComb/MonomialIdeals/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.isDecompositionChordal_iff_cliqueComplex` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.isResolutionChordal_iff` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.IsResolutionChordal.link` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.isResolutionChordal_of_blockJoin` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.IsResolutionChordal.union` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.IsResolutionChordal.union_of_relative` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.IsResolutionChordal.of_union` | [Lean file](../../lib/TopComb/Leray/HigherChordality.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.isDecompositionChordal_of_isDirac` | [Lean file](../../lib/TopComb/Leray/DiracComplexes.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |
| `TopComb.Leray.isDecompositionChordal_extendedLink` | [Lean file](../../lib/TopComb/Leray/DiracComplexes.lean) | [Audit](../../lib/Audit/HigherChordality.lean) |

## Differences from the paper

In Theorem 6.10 the cut in dimension k + 1 is required to separate all faces of the two sides, and
in the clique complex. The printed condition refers to two faces of the complex itself.

Theorem 5.1 (1) implies (3), the gluing lemma and Proposition 6.3 are proved over every commutative
ring. The join lemma is proved over a field.

Lemma 4.6 (iii) is proved without a chordality condition for the other complex.


## Not formalized

- Theorem 6.7 and Corollary 6.8 on minimal cuts, which need a further condition.
- Proposition 6.6, the examples and the remarks on other homology theories.
- Part (2) of Theorem 1.1, the classical theorem on chordal graphs that the paper recalls.

## Sources consulted

- arXiv:1503.05620v3 (full text)

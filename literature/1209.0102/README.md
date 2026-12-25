# Meunier Conjecture

Eric Babson, *Meunier Conjecture*, arXiv preprint (2012).

Source: arXiv:1209.0102 — https://arxiv.org/abs/1209.0102

Formalized in this collection; the authors of the paper were not involved.

A Sperner lemma for several colorings of one subdivided simplex: some face has prescribed numbers of
different colors in every coloring. The theorem of Section 2, for subdivisions given by a
homeomorphism.

Formalization: TopComb library and paper package 1702.07325 (SecretPreferences).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, Section 2 | `TopComb.FairDivision.exists_face_label_counts` | proved | For a subdivision K of the simplex on N given by a homeomorphism of the realizations, Sperner colorings c_i for i in a nonempty finite set I and integers m_i ≥ 0 with sum \|N\| − 1 there is a face σ with \|c_i(σ)\| > m_i for all i and ∪ᵢ c_i(σ) = N. |
| Theorem, Section 2, geometric triangulations | `TopComb.FairDivision.exists_face_label_counts_of_triangulation` | proved | The same for finite geometric triangulations of the standard simplex. |
| Sperner's lemma, the case of one coloring | `TopComb.FairDivision.exists_face_image_eq_univ` | proved | Every Sperner coloring of a subdivision has a face on which all colors occur. |
| Theorem, Section 2 (numbers of colors) | `SecretPreferences.thm3` | proved-weaker | For m Sperner labelings of a finite triangulation of the n-simplex and positive integers k₁, …, k_m with sum n + m there is a face with at least k_j different labels in the j-th labeling for every j. With k_i = m_i + 1 this is the printed condition \|c_i(σ)\| > m_i for sizes with sum \|N\| − 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FairDivision.exists_face_label_counts` | [Lean file](../../lib/TopComb/FairDivision/PrescribedLabelCounts.lean) | [Audit](../../lib/Audit/PrescribedLabelCounts.lean) |
| `TopComb.FairDivision.exists_face_label_counts_of_triangulation` | [Lean file](../../lib/TopComb/FairDivision/PrescribedLabelCounts.lean) | [Audit](../../lib/Audit/PrescribedLabelCounts.lean) |
| `TopComb.FairDivision.exists_face_image_eq_univ` | [Lean file](../../lib/TopComb/FairDivision/PrescribedLabelCounts.lean) | [Audit](../../lib/Audit/PrescribedLabelCounts.lean) |
| `SecretPreferences.thm3` | [Lean file](../../papers/1702.07325/SecretPreferences/Babson.lean) | [Audit](../../papers/1702.07325/Audit.lean) |

## Differences from the paper

Lean assumes that the index set I of the colorings is nonempty, as the paper implicitly does.

The theorem SecretPreferences.thm3 is the statement on the numbers of colors for geometric
triangulations; it is Theorem 3 of arXiv:1702.07325, where the theorem is attributed to this paper.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/1209.0102 (TeX e-print: Section 1, notation; Section 2, theorem and proof)

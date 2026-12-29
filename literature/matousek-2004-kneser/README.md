# A combinatorial proof of Kneser's conjecture

Jiří Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24(1), 163–170 (2004).

Formalized in this collection; the authors of the paper were not involved.

A derivation of Kneser’s conjecture from Tucker’s lemma on labelings of triangulations, and a purely
combinatorial proof that comes from a proof of this lemma. Both proofs are formalized. Kneser’s
conjecture with the proof from Tucker’s lemma (Section 2) and with the combinatorial proof (Section
3), and Lemma 2.1 (Tucker’s lemma).

Formalization: TopComb library and catalogue; paper package 1607.01003 (IntersectionPatterns); the
octahedral Tucker lemma and the exact value use vendored PaperLib code.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Kneser’s conjecture, with the combinatorial proof of Section 3 | `TopComb.le_chromaticNumber_kneserGraph_of_signedSequence` | proved | χ(KG(n, k)) ≥ n − 2k + 2 for n ≥ 2k ≥ 2. The proof uses no topology. |
| Kneser’s conjecture, coloring form, with the combinatorial proof of Section 3 | `TopComb.exists_disjoint_eq_of_signedSequence` | proved | If the k-element subsets of an n-element set, n ≥ 2k ≥ 2, are colored with n − 2k + 1 colors, two disjoint ones have the same color. |
| Kneser’s conjecture, noncolorability, with the combinatorial proof of Section 3 | `TopComb.not_colorable_kneserGraph_of_signedSequence` | proved | For n ≥ 2k ≥ 2 the graph KG(n, k) has no proper coloring with n − 2k + 1 colors. |
| Kneser’s conjecture, with the proof from Tucker’s lemma in Section 2 | `TopComb.exists_disjoint_eq_of_tucker` | proved | If the k-element subsets of an n-element set, n ≥ 2k ≥ 2, are colored with n − 2k + 1 colors, two disjoint ones have the same color. |
| Kneser’s conjecture, noncolorability, with the proof from Tucker’s lemma in Section 2 | `TopComb.not_colorable_kneserGraph_of_tucker` | proved | For n ≥ 2k ≥ 2 the graph KG(n, k) has no proper coloring with n − 2k + 1 colors. |
| Lemma 2.1 (Tucker’s lemma) for the triangulation of Section 2 | `TopComb.exists_faceLE_eq_neg` | proved | The cone over the barycentric subdivision of the octahedral sphere, in terms of sign vectors: if all vectors in {−1, 0, 1}ⁿ, n ≥ 1, carry labels from {±1, …, ±n} and opposite nonzero vectors carry opposite labels, there are σ ⪯ τ with opposite labels. |
| Sections 2 and 3, the labels | `TopComb.exists_disjoint_eq_of_pairLabel_eq_neg` | proved | If A₁ ⊆ A₂, B₁ ⊆ B₂ and A₂ ∩ B₂ = ∅, and the labels of the pairs (A₁, B₁) and (A₂, B₂) are opposite, then two disjoint k-element sets have the same color. |
| Section 3, a sequence with opposite labels | `TopComb.SignedSequence.exists_opposite_labels` | proved | There is a signed sequence whose label sequence contains two opposite labels. |
| Section 3, the neighbors of the empty sequence | `TopComb.SignedSequence.exists_unique_neighbor` | proved | If no label sequence contains two opposite labels, the empty permissible sequence has exactly one neighbor, the sequence (+1). |
| Section 3, the neighbors of the other sequences | `TopComb.SignedSequence.exists_two_neighbors` | proved | If no label sequence contains two opposite labels, every nonempty permissible sequence has exactly two neighbors. |
| Section 3, the cases (i) and (ii) | `TopComb.SignedSequence.removable_cases` | proved | For a permissible sequence either exactly two labels coincide and all labels are terms of the sequence, or there is exactly one extra label. |
| Lemma 2.1 (Tucker’s lemma), geometric form | `TopComb.BallTriangulation.exists_complementary_edge` | proved | For every triangulation of the n-ball that is antipodally symmetric on the boundary, a labeling of the vertices by ±1, …, ±n that is antipodal on the boundary has a complementary edge. The paper has triangulations that refine the one by the coordinate hyperplanes. |
| Kneser’s conjecture, exact value | `TopBounds.BoxComplex.chromaticNumber_kneser` | proved | χ(KG(n, k)) = n − 2k + 2 for k ≥ 1 and n ≥ 2k. |
| Kneser’s conjecture, lower bound, by the neighborhood complex | `TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge` | proved | χ(KG(n, k)) ≥ n − 2k + 2 for k ≥ 1 and n ≥ 2k, through the connectivity of the neighborhood complex. |
| Kneser’s conjecture, partition form, by the topological Radon theorem | `IntersectionPatterns.theorem_3_2` | proved | Every coloring of the n-subsets of a (2n + k)-set with k + 1 colors has two disjoint sets of the same color. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.le_chromaticNumber_kneserGraph_of_signedSequence` | [Lean file](../../lib/TopComb/Kneser/CombinatorialProof.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.exists_disjoint_eq_of_signedSequence` | [Lean file](../../lib/TopComb/Kneser/CombinatorialProof.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.not_colorable_kneserGraph_of_signedSequence` | [Lean file](../../lib/TopComb/Kneser/CombinatorialProof.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.exists_disjoint_eq_of_tucker` | [Lean file](../../lib/TopComb/Kneser/TuckerLabelling.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.not_colorable_kneserGraph_of_tucker` | [Lean file](../../lib/TopComb/Kneser/TuckerLabelling.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.exists_faceLE_eq_neg` | [Lean file](../../lib/TopComb/Kneser/TuckerLabelling.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.exists_disjoint_eq_of_pairLabel_eq_neg` | [Lean file](../../lib/TopComb/Kneser/SignedPairLabels.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.SignedSequence.exists_opposite_labels` | [Lean file](../../lib/TopComb/Kneser/SignedSequences.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.SignedSequence.exists_unique_neighbor` | [Lean file](../../lib/TopComb/Kneser/SignedSequences.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.SignedSequence.exists_two_neighbors` | [Lean file](../../lib/TopComb/Kneser/SignedSequences.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.SignedSequence.removable_cases` | [Lean file](../../lib/TopComb/Kneser/SignedSequences.lean) | [Audit](../../lib/Audit/KneserCombinatorialProof.lean) |
| `TopComb.BallTriangulation.exists_complementary_edge` | [Lean file](../../lib/TopComb/Simplicial/Tucker.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopBounds.BoxComplex.chromaticNumber_kneser` | [Lean file](../../catalogue/TopBounds/BoxComplex.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge` | [Lean file](../../lib/TopComb/Nerve/NeighborhoodComplex.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `IntersectionPatterns.theorem_3_2` | [Lean file](../../papers/1607.01003/IntersectionPatterns/Kneser.lean) | [Audit](../../papers/1607.01003/Audit.lean) |

## Differences from the paper

In Section 2 the triangulation is the cone over the barycentric subdivision of the octahedral
sphere. Lean describes it by sign vectors and states Tucker’s lemma for it in this form; the proof
is by the octahedral Tucker lemma of the vendored PaperLib code, which rests on the Borsuk–Ulam
theorem.

The general form of Lemma 2.1 in Lean has the Euclidean ball in place of the octahedral ball, and
triangulations up to homeomorphism that are symmetric on the boundary only.

The paper fixes any linear ordering of the subsets that refines the ordering by size. Lean takes the
colexicographic ordering for sets of the same size.

In Section 3 the finite graph of permissible sequences has exactly one vertex of odd degree, which
the handshake lemma excludes. In Lean the conditions on the labels are only that the empty set has
the label 1 and that opposite nonempty sets have opposite labels. The change of all signs is
therefore also a move if the label 1 occurs twice; for the labels of the paper this does not happen.

The modules of the combinatorial proof import nothing from topology.

The exact value n − 2k + 2 needs a coloring with this number of colors, which is taken from vendored
PaperLib code. The library has further proofs of the lower bound: by the topological Radon theorem
and by the connectivity of the neighborhood complex.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Combinatorica 24 (2004), no. 1, 163–170 (the printed paper, received August 9, 2000; read in full)

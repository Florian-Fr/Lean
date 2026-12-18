# Symmetric multiple chessboard complexes and a new theorem of Tverberg type

Duško Jojić, Siniša T. Vrećica, Rade T. Živaljević, *Symmetric multiple chessboard complexes and a
new theorem of Tverberg type*, Journal of Algebraic Combinatorics 46(1), 15–31; DOI
10.1007/s10801-017-0743-9 (2017).

Source: arXiv:1502.05290 — https://arxiv.org/abs/1502.05290

Formalized in this collection; the authors of the paper were not involved.

Balanced Tverberg partitions for prime-power numbers of parts and shellability of the symmetrized
multiple chessboard complexes. Main existence theorem and shellability; exact prescribed dimensions
follow for the full inequality using the audited equivalence.

Formalization: TopComb and papers/1702.05466, papers/2612.02152.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `AdmissiblePrescribable.Final.theorem_8_1` | proved | For prime power r and balanced dd with Σdd ≥ (r−1)d gives disjoint faces of dimensions at most dd_i on the simplex of dimension (r−1)(d+2). Printed statement uses k,k+1 counts and N at least this dimension, which follows by simplex-face restriction. |
| Theorem 7.2 (equality case) | `AffineTverbergType.theorem_2_12_prescribable` | proved | Exact prescribed dimensions, with balanced dd and Σdd = (r−1)d; the other Lean declarations below extend to the full admissibility inequality. |
| Theorem 4.2 | `TopComb.isShellable_symmetricMultiChessCx` | proved | Arbitrary balanced row capacities rather than sorted k_i; column capacity one and m ≥ Σk_i+n−1, exactly printed m ≥ n(ν+1)+s−1. |
| Theorem 7.2 (full balanced admissible range) | `TopComb.topPrescribableEq_iff` | proved | Combine the existential N given by AdmissiblePrescribable.Final.theorem_8_1 with this equivalence of exact and at-most topological prescribability. No claim of a dedicated declaration for this composition. |
| Theorem 1.2 (larger N) | `TopComb.TopPrescribableAt.mono` | proved | Extends the minimum dimension bound of theorem_8_1 to arbitrary N≥(r−1)(d+2). |
| Theorem 4.2 (as Theorem 3.2 of arXiv:1702.05466) | `AffineTverbergType.theorem_3_2` | proved | The package statement of the same shellability result, for column capacities k with kᵢ ≤ kⱼ + 1 and m ≥ ∑ kᵢ + n − 1, in dimension ∑ kᵢ − 1; proved by TopComb.isShellable_symmetricMultiChessCx. |
| Theorem 4.2 (deleted-join model) | `TopComb.isShellable_sigmaCx` | proved | The same complex with r columns of capacities eᵢ + 1 and N + 1 rows, as the complex sigmaCx r N e of faces of the deleted join used in arXiv:1702.05466; shellable in dimension ∑ (eᵢ + 1) − 1 when the capacities are balanced and ∑ (eᵢ + 1) + r − 1 ≤ N + 1. |
| Theorem 7.2 (equality case, exact dimensions at N = (r−1)(d+2)) | `AffineTverbergType.theorem_2_12` | proved | For r a prime power and a balanced tuple with ∑ dᵢ = (r−1)d, every continuous map Δ_{(r−1)(d+2)} → ℝᵈ has r pairwise disjoint faces of dimensions exactly dᵢ whose images meet; theorem_2_12_prescribable is the resulting prescribability statement. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `AdmissiblePrescribable.Final.theorem_8_1` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/Results/Final.lean) | [Audit](../../papers/2612.02152/Audit.lean) |
| `AffineTverbergType.theorem_2_12_prescribable` | [Lean file](../../papers/1702.05466/AffineTverbergType/Section2.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `TopComb.isShellable_symmetricMultiChessCx` | [Lean file](../../lib/TopComb/Combinatorics/Chessboard/SymmetricShelling.lean) | [Audit](../../lib/Audit/Chessboard.lean) |
| `TopComb.topPrescribableEq_iff` | [Lean file](../../lib/TopComb/Prescribable/Exact.lean) | [Audit](../../lib/Audit/Prescribable.lean) |
| `TopComb.TopPrescribableAt.mono` | [Lean file](../../lib/TopComb/Prescribable/Exact.lean) | [Audit](../../lib/Audit/Prescribable.lean) |
| `AffineTverbergType.theorem_3_2` | [Lean file](../../papers/1702.05466/AffineTverbergType/SymmetricChessboard.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `TopComb.isShellable_sigmaCx` | [Lean file](../../lib/TopComb/Combinatorics/Chessboard/SigmaBridge.lean) | [Audit](../../lib/Audit/Chessboard.lean) |
| `AffineTverbergType.theorem_2_12` | [Lean file](../../papers/1702.05466/AffineTverbergType/Section2.lean) | [Audit](../../papers/1702.05466/Audit.lean) |

## Differences from the paper

Theorem 1.2 uses the minimal simplex dimension rather than any larger N; an audited monotonicity
declaration handles arbitrary larger N. Theorem 7.2 follows from composition with an audited
equivalence of exact and at-most-dimensions prescribability, rather than a dedicated named theorem
covering the strict inequality.

In Theorem 1.2 the dimension bounds are a tuple d₁, …, d_r with dᵢ ≤ dⱼ + 1 for all i, j (Balanced)
and (r−1)d ≤ ∑ dᵢ; this is the paper's condition rk + s ≥ (r−1)d for the tuple with s entries k + 1
and r − s entries k, up to the order of the parts. The Lean statement has no condition d ≥ 1. It is
proved in arXiv:2612.02152 (Theorem 8.1) along that paper's route rather than through the chessboard
complexes.

In Theorem 4.2 the complex is the union, over all permutations of the column capacities, of the
multiple chessboard complexes on [m] × [n] (at most one rook per row, at most kᵢ rooks in column i),
as an abstract simplicial complex on its squares. The capacities are any tuple with kᵢ ≤ kⱼ + 1 (the
paper lists the s entries ν + 1 first). Shellability is stated in dimension ∑ kᵢ − 1, so the complex
is pure of that dimension.


## Not formalized

- Separate map for Theorem 3.3 and the Section 6 reductions remains to be checked.
- Theorem 3.3 (the connectivity of Σ as a separate statement), Propositions 2.5 and 2.6, the second
  proof of Theorem 7.2 in Section 7, and Theorem 6.1 and Propositions 6.2 and 6.3 (Section 6) are
  not formalized.

## Sources consulted

- https://arxiv.org/pdf/1502.05290 (v4, Theorems 1.2, 3.3, 4.2, 7.2)
- https://www.unibl.org/en/fis/zaposlen/1382-dusko-jojic (journal metadata)
- https://arxiv.org/abs/1502.05290v4 (2016; numbering and statements followed; v4 carries no journal
  reference)
- arXiv:2612.02152 reference list (venue, volume and pages)

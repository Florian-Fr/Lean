# The 15 Puzzle and homological stability in the space direction

Jesús González, Matthew Kahle, Nicholas Wawrykow, *The 15 Puzzle and homological stability in the
space direction*, preprint (2026).

Source: arXiv:2602.21300 — https://arxiv.org/abs/2602.21300

Formalized in this collection; the authors of the paper were not involved.

The ordered configuration space SF_n(R_{w,h}) of n unit squares in a w × h rectangle includes into
the ordered configuration space of n points in the plane. For fixed n and homological degree k the
inclusion induces an isomorphism on H_k once the rectangle is large enough. The paper shows that
this holds for w ≥ h ≥ k + 2 and wh − n ≥ max{(k+1)(k+2), hk + 2}, so that a rectangle can be almost
filled, and for k = 1 already for w ≥ h ≥ 3 and wh − n ≥ 6. The proofs compare Mayer–Vietoris
spectral sequences for covers by subspaces in which given squares are rightmost, and use the 15
Puzzle for path connectedness. Theorem 1.3 in degree zero and, in every degree, in the range w, h ≥
n; Propositions 2.1, 2.6 and 2.9 to 2.14; Theorem 4.1 in degree zero; and a free direct summand of
integral first homology preserved by the inclusion.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 2.1 | `TopComb.PuzzleStability.boardEquiv` | proved | For w, h ≥ n the inclusion of SF_n(R_{w,h}) into F_n(ℝ²) is a homotopy equivalence. The paper cites this from Plachta. |
| Proposition 2.6 | `TopComb.SquareFix.proposition26` | proved | A deformation retraction of SF_n(R_{w,h}) onto the cubical subspace DF_n(R*_{w,h}) that fixes this subspace at every time. |
| Proposition 2.6, equivariance | `TopComb.SquareFix.symmetry` | proved | The deformation commutes with the action of the symmetric group by relabeling. |
| Proposition 2.9 and Theorem 1.3 for k = 0 | `TopComb.PuzzleStability.zero` | proved | For w, h ≥ 2 and wh − n ≥ 2 the inclusion induces an isomorphism on H_0, with any coefficients. The proof shows that SF_n(R_{w,h}) is path connected. |
| Theorem 1.3 for k = 0 | `TopComb.PuzzleStability.zero_range` | proved | The case k = 0 of Theorem 1.3 with its printed hypotheses w ≥ h ≥ 2 and wh − n ≥ max{2, 2}, with any coefficients. |
| Theorem 1.3 for k = 0, integral | `TopComb.PuzzleStability.integral_zero` | proved | The same with integer coefficients. |
| All degrees for w, h ≥ n | `TopComb.PuzzleStability.stable` | proved | For w, h ≥ n the inclusion induces isomorphisms on singular homology in every degree, with any coefficients. This is the range of Proposition 2.1, not the range of Theorem 1.3. |
| First homology for w, h ≥ n | `TopComb.PuzzleStability.integral_one` | proved | For w, h ≥ n the inclusion induces an isomorphism on integral first homology. This is a case of the previous statement; it is a statement different from Theorem 1.5, whose hypotheses are w ≥ h ≥ 3 and wh − n ≥ 6. |
| Proposition 2.10 | `TopComb.PuzzleStability.square_intersection` | proved-weaker | A configuration lies in both SF_n(R_{w,h}; j_0, …, j_s) and SF_n(R_{w,h}; i_0, …, i_p), for disjoint lists, exactly when the order from top to bottom of the listed squares is a unique shuffle of the two lists. That the pieces are open and closed, which gives the disjoint union of spaces, is not stated. The condition s + p + 2 ≤ h is not needed. |
| Proposition 2.11 | `TopComb.PuzzleStability.deform` | proved | A deformation retraction of SF_n(R_{w,h}; i_0, …, i_p) onto the subspace in which the squares i_0, …, i_p touch the right side. |
| Proposition 2.12 | `TopComb.PuzzleStability.markedEquiv` | proved | For w, h ≥ n the inclusion of SF_n(R_{w,h}; i_0, …, i_p) into F_n(ℝ²; i_0, …, i_p) is a homotopy equivalence, for every list, the empty list included. |
| Proposition 2.12, larger range | `TopComb.MarkedPuzzle.shelfInclusionEquiv` | proved | The same inclusion is a homotopy equivalence for w ≥ n − p, h ≥ n − p − 1 and h ≥ p + 1. |
| Proposition 2.13 | `TopComb.PuzzleStability.forgetEquiv` | proved | Forgetting the points i_0, …, i_p is a homotopy equivalence from F_n(ℝ²; i_0, …, i_p) to F_{n−p−1}(ℝ²). |
| Proposition 2.14 | `TopComb.MarkedPuzzle.marked_connected` | proved | For w ≥ 3, h ≥ 2, wh − n ≥ 2 and p + 1 ≤ h the space SF_n(R_{w,h}; i_0, …, i_p) is path connected. |
| Proposition 2.14, homology | `TopComb.MarkedPuzzle.integral_marked_zero` | proved | Under the hypotheses of Proposition 2.14 the inclusion into F_n(ℝ²; i_0, …, i_p) induces an isomorphism on integral H_0. |
| Proposition 2.14, any coefficients | `TopComb.MarkedPuzzle.marked_zero` | proved | The same with any coefficients, and for the empty list also for w = 2. |
| Theorem 4.1 for k = 0 | `TopComb.MarkedPuzzle.marked_zero_range` | proved | Both cases of Theorem 4.1 with k = 0, with any coefficients. |
| Integral first homology, winding numbers | `TopComb.PairWinding.split` | proved | For w, h ≥ 2 and wh − n ≥ 2 there is a homomorphism from ℤ^P, P the set of pairs of labels, to H_1(SF_n(R_{w,h}); ℤ) whose composite with the inclusion and with the winding numbers H_1(F_n(ℝ²); ℤ) → ℤ^P is the identity. So the image of this homomorphism is a free direct summand of rank n(n−1)/2 of H_1(SF_n(R_{w,h}); ℤ), and the inclusion maps it injectively onto a direct summand of H_1(F_n(ℝ²); ℤ). This statement differs from Theorem 1.5: it does not give an isomorphism. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PuzzleStability.boardEquiv` | [Lean file](../../lib/TopComb/PuzzleStability/Deformation.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.SquareFix.proposition26` | [Lean file](../../lib/TopComb/SquareFix/Main.lean) | [Audit](../../lib/Audit/SquareFix.lean) |
| `TopComb.SquareFix.symmetry` | [Lean file](../../lib/TopComb/SquareFix/Main.lean) | [Audit](../../lib/Audit/SquareFix.lean) |
| `TopComb.PuzzleStability.zero` | [Lean file](../../lib/TopComb/PuzzleStability/Homology.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.PuzzleStability.zero_range` | [Lean file](../../lib/TopComb/PuzzleStability/Homology.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.PuzzleStability.integral_zero` | [Lean file](../../lib/TopComb/PuzzleStability/Main.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.PuzzleStability.stable` | [Lean file](../../lib/TopComb/PuzzleStability/Homology.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.PuzzleStability.integral_one` | [Lean file](../../lib/TopComb/PuzzleStability/Main.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.PuzzleStability.square_intersection` | [Lean file](../../lib/TopComb/PuzzleStability/Shuffle.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.PuzzleStability.deform` | [Lean file](../../lib/TopComb/PuzzleStability/Tangent.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.PuzzleStability.markedEquiv` | [Lean file](../../lib/TopComb/PuzzleStability/Marked.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.MarkedPuzzle.shelfInclusionEquiv` | [Lean file](../../lib/TopComb/MarkedPuzzle/Stable.lean) | [Audit](../../lib/Audit/MarkedPuzzle.lean) |
| `TopComb.PuzzleStability.forgetEquiv` | [Lean file](../../lib/TopComb/PuzzleStability/Forget.lean) | [Audit](../../lib/Audit/PuzzleStability.lean) |
| `TopComb.MarkedPuzzle.marked_connected` | [Lean file](../../lib/TopComb/MarkedPuzzle/Rounded.lean) | [Audit](../../lib/Audit/MarkedPuzzle.lean) |
| `TopComb.MarkedPuzzle.integral_marked_zero` | [Lean file](../../lib/TopComb/MarkedPuzzle/Main.lean) | [Audit](../../lib/Audit/MarkedPuzzle.lean) |
| `TopComb.MarkedPuzzle.marked_zero` | [Lean file](../../lib/TopComb/MarkedPuzzle/Main.lean) | [Audit](../../lib/Audit/MarkedPuzzle.lean) |
| `TopComb.MarkedPuzzle.marked_zero_range` | [Lean file](../../lib/TopComb/MarkedPuzzle/Main.lean) | [Audit](../../lib/Audit/MarkedPuzzle.lean) |
| `TopComb.PairWinding.split` | [Lean file](../../lib/TopComb/PairWinding/Main.lean) | [Audit](../../lib/Audit/PairWinding.lean) |

## Differences from the paper

Theorem 1.3 is formalized for k = 0 in its full printed range, with any coefficients. For k ≥ 1 it
is formalized only for w, h ≥ n, the range of Proposition 2.1, which differs from the printed range.
Theorem 4.1 is formalized for k = 0.

The proof in degree zero rounds a configuration to grid positions and connects grid positions by
explicit slides with two vacant positions. It does not use the theorem of Johnson and Story
(Proposition 2.7) or the deformation of Proposition 2.6.

Proposition 2.1, cited from Plachta, has a direct proof with continuous ranks of the coordinates and
straight-line homotopies, with the inclusion itself as one of the two maps. Proposition 2.6 is
proved with the cubical subspace fixed at every time and with equivariance under relabeling.

Proposition 2.10 is formalized as a statement on membership only. Proposition 2.12 is also proved in
the larger range w ≥ n − p, h ≥ n − p − 1, h ≥ p + 1, for nonempty lists.

The first case of Theorem 4.1 has h ≥ w = k + 2, while the paper assumes w ≥ h from the introduction
on. Without marked squares the space is symmetric under exchanging the sides, so the two readings
agree; the formal statement follows the printed case.

The free direct summand of integral first homology is constructed with explicit loops in a two by
two corner and winding numbers, without spectral sequences. It does not give Theorem 1.5, which
would also need that the winding numbers detect all of H_1(F_n(ℝ²); ℤ) ≅ ℤ^{n(n−1)/2}; that is not
formalized.

The rectangle has centers of squares in [−w + 1/2, −1/2] × [−h + 1/2, −1/2], and two squares have
centers at distance at least 1 in the maximum norm. Homology is singular homology with coefficients
in any object of a suitable category; the integral statements are separate.


## Not formalized

- Theorem 1.3 for k ≥ 1 in its printed range, Theorem 1.5, Theorem 4.1 for k ≥ 1 and Theorem 5.1,
  with the Mayer–Vietoris spectral sequences of §§3 to 5.
- Propositions 2.2 and 2.3 on the homology of F_n(ℝ²), Proposition 2.7 of Johnson and Story, and the
  propositions on big squares in §2.1.

## Sources consulted

- arXiv:2602.21300v1 (full text)

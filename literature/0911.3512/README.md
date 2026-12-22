# Chessboard complexes indomitable

Siniša T. Vrećica, Rade T. Živaljević, *Chessboard complexes indomitable*, Journal of Combinatorial
Theory, Series A 118, 2157–2166 (2011).

Source: arXiv:0911.3512 — https://arxiv.org/abs/0911.3512

Formalized in this collection; the authors of the paper were not involved.

Colored Tverberg theorems with color classes of different sizes, from the degree of maps on
chessboard complexes. The affine statements Proposition 5, Theorem 6 (r prime), Corollary 7 and
Corollary 8.

Formalization: Paper package 1401.0690 (TverbergConstraints); the conclusions are credited to the
paper, the proof is by another route.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 5 | `TverbergConstraints.mixed_rainbow_hulls` | proved | For r prime, ℓ color classes of size r−1 and k classes of size at least 2r−1 of labeled points in ℝ^d, under (14) (over ℤ), there are r pairwise disjoint nonempty rainbow sets whose convex hulls meet; positions may repeat. |
| Proposition 5 (point sets) | `TverbergConstraints.mixed_rainbow_subsets` | proved | The point-set form with classes of exactly r−1 and 2r−1 points. |
| Theorem 6 (r prime) | `TverbergConstraints.one_large_color` | proved-weaker | The case of one large color class, for r prime. |
| Corollary 7 (colored Radon theorem) | `TverbergConstraints.colored_radon` | proved | d+3 points in ℝ^d, three of one color and the others of distinct colors: two vertex-disjoint rainbow simplices with intersecting hulls. |
| Corollary 8 (the case ℓ = 0, type B) | `TverbergConstraints.typeB_rainbow` | proved | For k color classes of size at least 2r−1 and (r−1)(d−k+1) < k, equivalently r ≤ d/(d−k+1) for k ≤ d (TverbergConstraints.typeB_parameter_rat), there are r disjoint rainbow sets with intersecting hulls; Lean allows prime powers r. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergConstraints.mixed_rainbow_hulls` | [Lean file](../../papers/1401.0690/TverbergConstraints/MixedRainbow.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.mixed_rainbow_subsets` | [Lean file](../../papers/1401.0690/TverbergConstraints/MixedRainbow.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.one_large_color` | [Lean file](../../papers/1401.0690/TverbergConstraints/MixedRainbow.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.colored_radon` | [Lean file](../../papers/1401.0690/TverbergConstraints/MixedRainbow.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.typeB_rainbow` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBRainbow.lean) | [Audit](../../papers/1401.0690/Audit.lean) |

## Differences from the paper

Theorem 6 is printed without a primality hypothesis; the surrounding text says that r is prime in
the paper's approach. The Lean statement assumes r prime, and only that case is credited.

Inequality (14) over ℤ also admits ℓ > d+1, outside the range W_r^{⊕(d−ℓ+1)} of the paper's
derivation; that case is proved through Theorem 9.2 of arXiv:1401.0690 and is an extension, not the
paper's claim.

Corollary 8 is the paper's reduction to the type B colored Tverberg theorem of Vrećica–Živaljević
(1994); the Lean statement covers prime powers through the constraint method of arXiv:1401.0690,
which goes beyond the printed prime case.

The proofs use the Blagojević–Matschke–Ziegler theorem through Theorem 9.2 of arXiv:1401.0690, not
the paper's chessboard-degree Theorem 4; the conclusions are credited to the paper.


## Not formalized

- Theorem 4 (the degree of the chessboard map), Propositions 2–3 and 9 and the orientation results
  of the last section are not formalized.

## Sources consulted

- https://arxiv.org/abs/0911.3512v3 (TeX and PDF of v3, 10 April 2011: inequality (14), Proposition
  5, Theorem 6 and Corollary 7, p. 7; Corollary 8, p. 8; read on 2026-12-21)
- Bibliography of arXiv:1401.0690 (journal reference)

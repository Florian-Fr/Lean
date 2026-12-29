# Computing exponentials of skew-symmetric matrices and logarithms of orthogonal matrices

Jean Gallier, Dianna Xu, *Computing exponentials of skew-symmetric matrices and logarithms of
orthogonal matrices*, International Journal of Robotics and Automation 17(4) (2002).

Formalized in this collection; the authors of the paper were not involved.

Rodrigues' formula in every dimension, for exponentials of skew-symmetric matrices, and explicit
logarithms of rotations and of orientation preserving motions. Theorem 2.2, the existence in Lemma
2.4 and Theorem 4.1, Theorems 5.4 and 6.1, and the surjectivity of the exponential maps onto SO(n)
and SE(n).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.2, existence | `TopComb.exists_rodrigues_decomposition` | proved | Every skew-symmetric matrix is B = Σ θᵢBᵢ with distinct θᵢ > 0 and nonzero skew-symmetric Bᵢ such that Bᵢ³ = −Bᵢ and BᵢBⱼ = 0 for i ≠ j; the numbers −θᵢ² are the negative eigenvalues of B², so that ±iθᵢ are the nonzero eigenvalues of B. Every n is allowed; the inequality 2p ≤ n for the number p of the θᵢ is not stated. |
| Theorem 2.2, uniqueness | `TopComb.IsRodriguesDecomposition.unique` | proved | The θᵢ and the Bᵢ are determined by B; the paper states this for the Bᵢ with given θᵢ. |
| Theorem 2.2, formula | `TopComb.IsRodriguesDecomposition.exp_eq` | proved | exp B = 1 + Σ (sin θᵢ Bᵢ + (1 − cos θᵢ) Bᵢ²). |
| Lemma 2.4 and Theorem 4.1, existence | `TopComb.exists_rodrigues_log` | proved-weaker | Every rotation matrix R is exp B for a skew-symmetric B with a decomposition as in Theorem 2.2 and angles in (0, π]. The printed theorem also says that the numbers e^{±iθᵢ} are the eigenvalues of R other than 1, and how far the Bᵢ are determined by R. |
| Surjectivity of exp onto SO(n) | `TopComb.exists_skew_exp_eq` | proved | Every rotation matrix is the exponential of a skew-symmetric matrix. |
| Theorem 5.4 | `TopComb.exp_fromBlocks_rodrigues` | proved | exp of the block matrix with rows (B, U), (0, 0) has rows (exp B, VU), (0, 1), with V = 1 + Σ ((1 − cos θᵢ)/θᵢ Bᵢ + (θᵢ − sin θᵢ)/θᵢ Bᵢ²). Any number of translation columns is allowed. |
| Theorem 6.1, inverse of V | `TopComb.rodriguesV_mul_inv` | proved | V has the inverse 1 + Σ (−θᵢ/2 Bᵢ + (1 − θᵢ sin θᵢ/(2(1 − cos θᵢ))) Bᵢ²) if all angles are in (0, 2π). |
| Theorem 6.1, surjectivity of exp onto SE(n) | `TopComb.exists_exp_fromBlocks_eq` | proved | Every orientation preserving motion is the exponential of a block matrix with rows (B, U), (0, 0) and B skew-symmetric; any number of translation columns is allowed. |
| Rodrigues' formula for matrices | `TopComb.matrix_exp_rodrigues` | proved | The formula of Theorem 2.2 for all real angles and all matrices bᵢ with bᵢ³ = −bᵢ and bᵢbⱼ = 0 for i ≠ j. |
| Rodrigues' formula in a Banach algebra | `TopComb.exp_rodrigues` | proved | The same formula for finitely many elements of a real Banach algebra. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_rodrigues_decomposition` | [Lean file](../../lib/TopComb/LinAlg/SkewSymmetricExp.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.IsRodriguesDecomposition.unique` | [Lean file](../../lib/TopComb/LinAlg/SkewSymmetricExp.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.IsRodriguesDecomposition.exp_eq` | [Lean file](../../lib/TopComb/LinAlg/SkewSymmetricExp.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.exists_rodrigues_log` | [Lean file](../../lib/TopComb/LinAlg/SkewSymmetricExp.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.exists_skew_exp_eq` | [Lean file](../../lib/TopComb/LinAlg/SkewSymmetricExp.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.exp_fromBlocks_rodrigues` | [Lean file](../../lib/TopComb/LinAlg/Rodrigues.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.rodriguesV_mul_inv` | [Lean file](../../lib/TopComb/LinAlg/Rodrigues.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.exists_exp_fromBlocks_eq` | [Lean file](../../lib/TopComb/LinAlg/SkewSymmetricExp.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.matrix_exp_rodrigues` | [Lean file](../../lib/TopComb/LinAlg/Rodrigues.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |
| `TopComb.exp_rodrigues` | [Lean file](../../lib/TopComb/LinAlg/Rodrigues.lean) | [Audit](../../lib/Audit/SkewSymmetricExp.lean) |

## Differences from the paper

Theorem 6.1 takes the matrix V of Theorem 5.4, where all θᵢ > 0 are allowed, and says that V is
invertible. The condition that no θᵢ is a multiple of 2π is added; the proof in the paper uses 0 <
θᵢ ≤ π. Lean has the inverse for 0 < θᵢ < 2π.

Section 7 remarks that a symmetric idempotent matrix with eigenvalue 1 of multiplicity 2q has 2^q
skew-symmetric matrices whose square is its negative. This is the number of choices of signs for a
fixed orthonormal basis; for q ≥ 2 there are infinitely many such matrices.

The paper assumes n ≥ 3 in Theorems 2.2 and 4.1; Lean has all n.


## Not formalized

- In Theorem 4.1, the description of the θᵢ by the eigenvalues of R, and the uniqueness of the Bᵢ
  (all of them if −1 is not an eigenvalue of R, all but the one with angle π otherwise).
- Lemmas 2.1 and 2.3, the block diagonal normal forms of skew-symmetric matrices and of rotation
  matrices, which the paper quotes as known.
- Proposition 3.1, a quadratic equation for the cosines of the two angles of a rotation of ℝ⁴.
- Lemma 5.3, the exponential of a block matrix for an arbitrary matrix B.
- The algorithms for the logarithm and the numerical examples.

## Sources consulted

- International Journal of Robotics and Automation, vol. 17, no. 4, 2002 (the printed paper, 11
  pages; read in full)

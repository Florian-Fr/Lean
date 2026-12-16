module

public import QuantifyingDiscontinuity.Embedding
public import TopComb.ProjectiveConf.Height

@[expose] public section

/-!
# Injective functions on real projective spaces

Theorem 1.1 of arXiv:2511.07636: every injective function `ℝP^{2ᵏ} → ℝ^{2^{k+1}−1}` has
`α(f) ≥ arccos(−1/(2^{k+1}−1))`. It is Theorem 3.3 (`theorem_3_3`) applied to the absence of a
continuous map `Conf₂(ℝP^{2ᵏ}) → S^{2^{k+1}−2}` that is odd under the exchange of the two points
(`TopComb.ProjectiveConf.not_exists_odd_conf₂_rp`), which follows from the Stiefel–Whitney height
bound `ht Conf₂(ℝP^{2ᵏ}) ≥ 2^{k+1} − 1` (`TopComb.ProjectiveConf.heightGE_conf₂_rp`).
`ℝP^{2ᵏ}` is `TopComb.Examples.RP (2 ^ k)`, the quotient of the unit sphere of `ℝ^{2ᵏ+1}` by the
antipodal map.
-/

noncomputable section

open TopComb
open scoped ENNReal

namespace QuantifyingDiscontinuity

/-- Theorem 1.1 of arXiv:2511.07636: every injective function `f : ℝP^{2ᵏ} → ℝ^{2^{k+1}−1}`
satisfies `α(f) ≥ arccos(−1/(2^{k+1}−1))`. -/
theorem theorem_1_1 (k : ℕ)
    (f : Examples.RP (2 ^ k) → EuclideanSpace ℝ (Fin (2 ^ (k + 1) - 1)))
    (hf : Function.Injective f) :
    ENNReal.ofReal (Real.arccos (-1 / ((2 ^ (k + 1) - 1 : ℕ) : ℝ))) ≤ alpha f hf :=
  theorem_3_3 (ProjectiveConf.not_exists_odd_conf₂_rp k) f hf

end QuantifyingDiscontinuity

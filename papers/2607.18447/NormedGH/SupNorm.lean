module

public import NormedGH.Strong
public import NormedGH.Weak

/-!
# Corollary 3.6: the sup-norm

Corollary 3.6 of arXiv:2607.18447, for `ℝⁿ` with the sup-norm (`Fin n → ℝ`). By Theorem 1.1
in the form without the hypothesis `d_H(X, V) < ∞` (`theorem_1_1_general`),
`d_GH(V, X) = d_H(V, X)` for every `X ⊆ ℝⁿ` (`correspondenceEGHDist_eq_hausdorffEDist_pi`);
Corollary 3.6 follows since `n / (2(n − 1)) ≤ 1` for `n ≥ 2`. The paper derives the second part
from Theorem 3.1 and Berdyshev's value `J_s(ℓ_∞ⁿ) = (n − 1)/n`, which is not used here.
-/

@[expose] public section

open Metric Set

namespace NormedGH

/-- `d_GH(ℝⁿ, X) = d_H(ℝⁿ, X)` for every `X ⊆ ℝⁿ` with the sup-norm, in `[0, ∞]`. -/
theorem correspondenceEGHDist_eq_hausdorffEDist_pi {n : ℕ} (X : Set (Fin n → ℝ)) :
    correspondenceEGHDist (Fin n → ℝ) X = hausdorffEDist univ X := by
  rw [correspondenceEGHDist_comm, hausdorffEDist_comm]
  exact theorem_1_1_general X

/-- **Corollary 3.6 of arXiv:2607.18447, first part.** For `ℝⁿ` with the sup-norm, `n ≤ 2`, and
nonempty `X ⊆ ℝⁿ`, `d_GH(V, X) = d_H(V, X)`. -/
theorem corollary_3_6_le_two {n : ℕ} (_hn : n ≤ 2) (X : Set (Fin n → ℝ)) (_hX : X.Nonempty) :
    correspondenceEGHDist (Fin n → ℝ) X = hausdorffEDist univ X :=
  correspondenceEGHDist_eq_hausdorffEDist_pi X

/-- **Corollary 3.6 of arXiv:2607.18447, second part.** For `ℝⁿ` with the sup-norm, `n ≥ 3`, and
nonempty `X ⊆ ℝⁿ`, `d_GH(V, X) ≥ n / (2(n − 1)) · d_H(V, X)`. -/
theorem corollary_3_6 {n : ℕ} (hn : 3 ≤ n) (X : Set (Fin n → ℝ)) (_hX : X.Nonempty) :
    ENNReal.ofReal (n / (2 * (n - 1))) * hausdorffEDist univ X ≤
      correspondenceEGHDist (Fin n → ℝ) X := by
  rw [correspondenceEGHDist_eq_hausdorffEDist_pi]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ENNReal.ofReal (n / (2 * (n - 1))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, div_le_one (by linarith)]
    linarith
  calc _ ≤ 1 * hausdorffEDist univ X := by gcongr
    _ = _ := one_mul _

end NormedGH

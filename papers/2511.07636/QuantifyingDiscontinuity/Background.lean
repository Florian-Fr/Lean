module

public import TopComb.Rips.Critical.ModulusBounds
public import TopComb.Rips.Critical.SimplexThreshold
public import TopComb.Rips.Critical.CircleUpper
public import TopComb.Rips.Critical.ModulusSharp

/-!
# Critical scales and odd functions

The bounds and explicit critical scales recalled in Section 2 of arXiv:2511.07636, using the
library's Vietoris–Rips coindex constants and modulus of discontinuity.
-/

@[expose] public section

noncomputable section

open TopComb.Rips

namespace QuantifyingDiscontinuity

/-- The odd-function bound recalled in Section 2 of arXiv:2511.07636. -/
theorem odd_modulus_bound {n k : ℕ} (f : GeoSphere k → GeoSphere n)
    (hf : ∀ x, f (-x) = -f x) : ENNReal.ofReal (cnk n k) ≤ modDisc f :=
  cnk_le_modDisc f hf

/-- The Dubins–Schwarz lower bound recalled in Section 2 of arXiv:2511.07636. -/
theorem dubins_schwarz_bound {n : ℕ} (f : GeoSphere (n + 1) → GeoSphere n)
    (hf : ∀ x, f (-x) = -f x) : ENNReal.ofReal (simplexAngle n) ≤ modDisc f :=
  (ENNReal.ofReal_le_ofReal (simplexAngle_le_cnk (Nat.lt_succ_self n))).trans
    (cnk_le_modDisc f hf)

/-- The odd-function bound recalled in Section 2 of arXiv:2511.07636 is sharp: odd functions
`Sᵏ → Sⁿ` come arbitrarily close to `c_{n,k}` in modulus of discontinuity. -/
theorem odd_modulus_bound_sharp (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : GeoSphere k → GeoSphere n, (∀ x, f (-x) = -f x) ∧
      modDisc f ≤ ENNReal.ofReal (cnk n k + ε) :=
  exists_odd_modDisc_le n k hε

/-- The odd-function bound recalled in Section 2 of arXiv:2511.07636 is sharp: `c_{n,k}` is the
infimum of the moduli of discontinuity of odd functions `Sᵏ → Sⁿ`. -/
theorem odd_modulus_iInf (n k : ℕ) :
    (⨅ (f : GeoSphere k → GeoSphere n) (_ : ∀ x, f (-x) = -f x), modDisc f) =
      ENNReal.ofReal (cnk n k) :=
  odd_modDisc_iInf_eq_cnk n k

/-- The Dubins–Schwarz bound recalled in Section 2 of arXiv:2511.07636 is attained: some odd
function `Sⁿ⁺¹ → Sⁿ` has modulus of discontinuity equal to the regular-simplex angle `r_n`. -/
theorem dubins_schwarz_attained (n : ℕ) :
    ∃ f : GeoSphere (n + 1) → GeoSphere n, (∀ x, f (-x) = -f x) ∧
      modDisc f = ENNReal.ofReal (simplexAngle n) :=
  dubinsSchwarz_attained_all n

/-- The zero critical scale recalled in Section 2 of arXiv:2511.07636. -/
theorem critical_scale_self (n : ℕ) : cnk n n = 0 := cnk_eq_zero_of_le le_rfl

/-- The two regular-simplex critical scales recalled in Section 2 of arXiv:2511.07636. -/
theorem critical_scales_simplex (n : ℕ) :
    cnk n (n + 1) = simplexAngle n ∧ cnk n (n + 2) = simplexAngle n := by
  refine ⟨le_antisymm ?_ (simplexAngle_le_cnk (by omega)),
    cnk_succ_succ_eq_simplexAngle n⟩
  exact (cnk_mono_degree n (by omega : n + 1 ≤ n + 2)).trans_eq
    (cnk_succ_succ_eq_simplexAngle n)

/-- The circle critical scales recalled in Section 2 of arXiv:2511.07636. -/
theorem critical_scales_circle (k : ℕ) (hk : 0 < k) :
    cnk 1 (2 * k) = 2 * Real.pi * k / (2 * (k : ℝ) + 1) ∧
      cnk 1 (2 * k + 1) = 2 * Real.pi * k / (2 * (k : ℝ) + 1) :=
  (cnk_circle k hk).symm

/-- Monotonicity of the critical scales, as recalled in Section 2 of arXiv:2511.07636. -/
theorem critical_scale_mono (n : ℕ) {k l : ℕ} (hkl : k ≤ l) : cnk n k ≤ cnk n l :=
  cnk_mono_degree n hkl

end QuantifyingDiscontinuity

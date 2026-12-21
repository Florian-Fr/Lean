module

public import TopComb.MW.R2.AgreeAlong

@[expose] public section

/-!
# The PWZ embedding step in the straightened ball

`TopComb.HW.PWZStdStmt` is the statement of the Penrose–Whitehead–Zeeman embedding step in the
model `[-1,1]^p × [-1,1]^c` with the fixed disk `[-1,1]^p × 0`.
A proper map of `[-1,1]^q` into the complement of the fixed disk that is a
PL embedding on the boundary is homotopic rel the boundary, in the complement, to a proper PL
embedding, provided `q + 3 ≤ p + c` and `p + 2q + 3 ≤ 2(p + c)`.

"Homotopic rel `∂` in `Z`" is `TopComb.MW.R2.AgreeAlong Z F F' (fun _ => F)`.

This file only states the interface. The embedded `r = 2` local theorems
(`TopComb.HW.LocalEmb`) take it as an explicit hypothesis.
-/

namespace TopComb.HW

open Set Metric TopComb.MW.R2

/-- **The PWZ embedding step in the straightened ball**. -/
def PWZStdStmt : Prop := ∀ p q c : ℕ, q + 3 ≤ p + c → p + 2 * q + 3 ≤ 2 * (p + c) →
  ∀ F : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ), ContinuousOn F (Cube q) →
    MapsTo F (Cube q) {y | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} → (∀ s ∈ Cube q, ‖F s‖ = 1 ↔ s ∈ CubeBd q) →
    TauCeti.IsPiecewiseAffineOn F (CubeBd q) → InjOn F (CubeBd q) →
    ∃ F' : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ),
      TauCeti.IsPiecewiseAffineOn F' (Cube q) ∧ InjOn F' (Cube q) ∧
      EqOn F' F (CubeBd q) ∧ (∀ s ∈ Cube q, ‖F' s‖ = 1 ↔ s ∈ CubeBd q) ∧
      MapsTo F' (Cube q) {y | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} ∧
      AgreeAlong {y : (Fin p → ℝ) × (Fin c → ℝ) | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} F F' (fun _ => F)

end TopComb.HW

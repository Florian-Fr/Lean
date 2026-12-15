module

public import TopComb.Circle.TrigMoment

@[expose] public section

/-!
# Raked trigonometric polynomials

A *raked homogeneous trigonometric polynomial* of degree at most `2k − 1` (arXiv:1907.06276,
Section 2) is `t ↦ Σ_j (a_j cos((2j−1)t) + b_j sin((2j−1)t))`, `1 ≤ j ≤ k`. It is the linear
functional `t ↦ ⟪z, sm_{2k}(t)⟫` of the symmetric moment curve
`sm_{2k} = TopComb.Circle.symTrigMoment k` with coefficient vector `z ∈ ℝ^{2k}` (`rakedPoly k z`).
Its degree is exactly `2k − 1` when one of the two coefficients of the frequency `2k − 1`, the last
two coordinates of `z`, is nonzero (`RakedDegreeEq k z`).

The Barvinok–Novik orbitope `B_{2k}` is the convex hull of the curve `sm_{2k}` (`orbitope k`).
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb.Circle

/-- The raked homogeneous trigonometric polynomial `t ↦ ⟪z, sm_{2k}(t)⟫` with coefficient vector
`z`; coordinates `2j` and `2j + 1` of `z` are the coefficients of `cos((2j+1)t)` and
`sin((2j+1)t)`. -/
def rakedPoly (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k))) (t : ℝ) : ℝ :=
  inner ℝ z (symTrigMoment k t)

/-- The raked polynomial with coefficient vector `z` has degree exactly `2k − 1`: a coefficient
of `cos((2k−1)t)` or `sin((2k−1)t)` (coordinates `2k − 2`, `2k − 1` of `z`) is nonzero. -/
def RakedDegreeEq (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k))) : Prop :=
  ∃ i : Fin (2 * k), 2 * k ≤ i.val + 2 ∧ z i ≠ 0

/-- The Barvinok–Novik orbitope `B_{2k} = conv(sm_{2k}(S¹)) ⊆ ℝ^{2k}`. -/
def orbitope (k : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * k))) :=
  convexHull ℝ (Set.range (symTrigMoment k))

end TopComb.CircleThickening

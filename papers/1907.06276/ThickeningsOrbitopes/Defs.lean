module

public import TopComb.MetricThickening.Circle.Defs
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Raked trigonometric polynomials

A *raked homogeneous trigonometric polynomial* of degree at most `2k − 1` (arXiv:1907.06276,
Section 2) is `t ↦ Σ_j (a_j cos((2j−1)t) + b_j sin((2j−1)t))`, `1 ≤ j ≤ k`. It is the linear
functional `t ↦ ⟪z, sm_{2k}(t)⟫` of the symmetric moment curve
`sm_{2k} = TopComb.Circle.symTrigMoment k` with coefficient vector `z ∈ ℝ^{2k}`
(`rakedPoly k z`). Its degree is exactly `2k − 1` when one of the two coefficients of the
frequency `2k − 1`, the last two coordinates of `z`, is nonzero (`RakedDegreeEq k z`).

The Barvinok–Novik orbitope `B_{2k}` is the convex hull of the curve `sm_{2k}` (`orbitope k`).

The proofs are in the library module `TopComb.MetricThickening.Circle.Defs` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.rakedPoly, reducible]
alias rakedPoly := TopComb.CircleThickening.rakedPoly

@[inherit_doc TopComb.CircleThickening.RakedDegreeEq, reducible]
alias RakedDegreeEq := TopComb.CircleThickening.RakedDegreeEq

@[inherit_doc TopComb.CircleThickening.orbitope, reducible]
alias orbitope := TopComb.CircleThickening.orbitope

end ThickeningsOrbitopes

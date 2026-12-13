module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Definitions

The circle `S¹ = ℝ/ℤ` of circumference one, closed intervals of `S¹`, sign changes, the torus
`(S¹)^n` with the `ℓ²` metric, the radius `r = √((n − 1)/4 + ((p − 2)/(2p))²)` of Theorems 1.2
and 5.2, and (multivariate) trigonometric polynomials with spectrum contained in a given set.
-/

noncomputable section

namespace ZeroMeanRoots

open Real

/-- The circle `S¹ = [0, 1]/(0 ∼ 1)` of circumference one, with its quotient metric. -/
abbrev S1 := AddCircle (1 : ℝ)

/-- Euclidean space `ℝ^m`. -/
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The closed interval of `S¹` of length `ℓ` starting at `a`, the image of `[a, a + ℓ]`. -/
def arc (a ℓ : ℝ) : Set S1 := (↑) '' Set.Icc a (a + ℓ)

/-- `f` changes sign on `A`: there are `x, y ∈ A` with `f x ≥ 0` and `f y ≤ 0`. -/
def ChangesSign {X : Type*} (f : X → ℝ) (A : Set X) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, 0 ≤ f x ∧ f y ≤ 0

/-- The torus `(S¹)^n` with the `ℓ²` metric, the quotient of the Euclidean metric of `[0, 1]^n`. -/
abbrev Torus (n : ℕ) := PiLp 2 (fun _ : Fin n => S1)

/-- The point of `(S¹)^n` with coordinates `t_i mod 1`. -/
def toTorus {n : ℕ} (t : Fin n → ℝ) : Torus n := WithLp.toLp 2 fun i => (t i : S1)

/-- The radius `r = √((n − 1)/4 + ((p − 2)/(2p))²)` of Theorems 1.2 and 5.2 and Lemma 5.1. -/
def radius (n p : ℕ) : ℝ := √((n - 1) / 4 + ((p - 2) / (2 * p)) ^ 2)

/-- `f : S¹ → ℝ` is a trigonometric polynomial with spectrum contained in `S`:
`f(t) = Σ_{k ∈ S} (a_k sin 2πkt + b_k cos 2πkt)`. -/
def IsTrigPoly (S : Finset ℕ) (f : S1 → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, ∀ t : ℝ, f t = ∑ k ∈ S, (a k * sin (2 * π * k * t) + b k * cos (2 * π * k * t))

/-- `f : (S¹)^n → ℝ` is a multivariate trigonometric polynomial with spectrum contained in `S`:
`f(t) = Σ_{α ∈ S} (a_α cos 2π⟨α, t⟩ + b_α sin 2π⟨α, t⟩)`. -/
def IsMultiTrigPoly {n : ℕ} (S : Finset (Fin n → ℕ)) (f : Torus n → ℝ) : Prop :=
  ∃ a b : (Fin n → ℕ) → ℝ, ∀ t : Fin n → ℝ, f (toTorus t) =
    ∑ α ∈ S, (a α * cos (2 * π * ∑ i, (α i : ℝ) * t i) + b α * sin (2 * π * ∑ i, (α i : ℝ) * t i))

end ZeroMeanRoots

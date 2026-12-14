module

public import TopComb.BorsukUlam

@[expose] public section

/-!
# Borsuk–Ulam for continuous maps on Euclidean spheres

The forms of the Borsuk–Ulam theorem used for lifted motion planning: odd maps from the Euclidean
`n`-sphere to `ℝᵏ` with `k ≤ n`, and to finite-dimensional real normed spaces of dimension at
most `n`. They are applications of `TopComb/BorsukUlam.lean`, the library's single-sphere
interface to the vendored PaperLib proof.
-/

noncomputable section

open Set Metric

namespace TopComb.MotionPlanning

/-- An odd continuous map from the Euclidean `n`-sphere to `ℝⁿ` has a zero. -/
theorem exists_zero_of_continuous_odd_sphere {n : ℕ}
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Fin n → ℝ))
    (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 :=
  BorsukUlam.exists_zero_of_odd le_rfl f.continuous hodd

/-- The target can have any dimension at most that of the sphere. -/
theorem exists_zero_of_continuous_odd_sphere_le {n k : ℕ} (hk : k ≤ n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Fin k → ℝ))
    (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 :=
  BorsukUlam.exists_zero_of_odd hk f.continuous hodd

/-- The finite-dimensional form, in particular for complex test maps. -/
theorem exists_zero_of_continuous_odd_sphere_finrank {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, E))
    (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 :=
  BorsukUlam.exists_zero_of_odd_finrank hdim f.continuous hodd

end TopComb.MotionPlanning

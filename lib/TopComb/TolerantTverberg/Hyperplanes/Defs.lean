module

public import TopComb.TolerantTverberg.ColorDeletion

/-!
# Regression hulls: definitions

The regression hull of a family of hyperplanes and the number `N_hyp(t, d, r)`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

/-- The regression hull of the hyperplanes `{x | ⟨a i, x⟩ = b i}`, `i ∈ Y`. -/
def regressionHull {d : ℕ} {ι : Type*} (a : ι → Fin d → ℝ) (b : ι → ℝ) (Y : Set ι) :
    Set (Fin d → ℝ) :=
  {p | ∀ v : Fin d → ℝ, v ≠ 0 → ∃ i ∈ Y, a i ⬝ᵥ v = 0 ∨ ∃ s : ℝ, 0 ≤ s ∧ a i ⬝ᵥ (p + s • v) = b i}

/-- The number `N_hyp(t, d, r)` of the paper. -/
noncomputable def hypNumber (r d t : ℕ) : ℕ :=
  sInf {n | ∀ (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), (∀ i, a i ≠ 0) → ∃ c : Fin n → Fin r,
    ∀ Y : Finset (Fin n), #Y ≤ t →
      (⋂ j, regressionHull a b {i | c i = j ∧ i ∉ Y}).Nonempty}

end TopComb.TolerantTverberg

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Tactic

/-!
# Simplex conventions for secretive preferences

The price simplex has nonnegative coordinates summing to one. Room preferences
will be closed subsets of this simplex, allowing ties.
-/

@[expose] public section

-- The paper uses the set of barycentric coordinates, rather than the bundled
-- convex-space simplex. Keep Mathlib's legacy set API throughout this package.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set
open scoped BigOperators

namespace TopComb.FairDivision

variable {ι : Type*} [Fintype ι]

/-- The uniform point of a finite standard simplex. -/
noncomputable def barycenter (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ => (Fintype.card ι : ℝ)⁻¹

theorem barycenter_mem [Nonempty ι] : barycenter ι ∈ stdSimplex ℝ ι := by
  constructor
  · intro i
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp [barycenter, Fintype.card_ne_zero]

theorem simplex_nonempty [Nonempty ι] : (stdSimplex ℝ ι).Nonempty :=
  ⟨barycenter ι, barycenter_mem⟩

end TopComb.FairDivision

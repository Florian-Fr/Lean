module

public import TopComb.Basic.ProbabilitySimplex
public import Mathlib.Tactic

/-!
# Simplex conventions for secretive preferences

The price simplex has nonnegative coordinates summing to one. Room preferences
will be closed subsets of this simplex, allowing ties.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace TopComb.FairDivision

variable {ι : Type*} [Fintype ι]

/-- The uniform point of a finite standard simplex. -/
noncomputable def barycenter (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ => (Fintype.card ι : ℝ)⁻¹

theorem barycenter_mem [Nonempty ι] : barycenter ι ∈ simplex ι := by
  constructor
  · intro i
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp [barycenter, Fintype.card_ne_zero]

theorem simplex_nonempty [Nonempty ι] : (simplex ι).Nonempty :=
  ⟨barycenter ι, barycenter_mem⟩

end TopComb.FairDivision

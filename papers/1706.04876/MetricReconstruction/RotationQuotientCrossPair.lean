module

public import Mathlib.GroupTheory.Perm.Basic

public section

/-!
# The three double transpositions on four vertices
-/

namespace MetricReconstruction

/-- The product of the two opposite orderings of a cubic generator pair is the
third double transposition on the same four vertices. -/
theorem swap_cross_pair {α : Type} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Equiv.swap a c * Equiv.swap b d) * (Equiv.swap a d * Equiv.swap b c) =
      Equiv.swap a b * Equiv.swap c d := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  have := hab.symm
  have := hac.symm
  have := had.symm
  have := hbc.symm
  have := hbd.symm
  have := hcd.symm
  by_cases ha : x = a <;> by_cases hb : x = b <;>
    by_cases hc : x = c <;> by_cases hd : x = d <;>
    simp_all [Equiv.swap_apply_def]

end MetricReconstruction

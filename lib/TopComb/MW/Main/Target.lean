module

public import TopComb.Prescribable.Inputs

@[expose] public section

/-!
# The target statement

`MWPosInput r d` (`lib/TopComb/Prescribable/Inputs.lean`) is the statement this program sets out
to prove: Skopenkov's Thm 4.1 (arXiv:1704.00143v5) with `E₀ = ∅` and `E₁ = Π`, in the case
`∑ dᵢ > (r − 1)d`.

This file names it in the namespace `TopComb.MW` (`Target`).
-/

namespace TopComb.MW

open TopComb

/-- The program's target: `MWPosInput r d` of the 2612.02152 project. -/
abbrev Target (r d : ℕ) : Prop := MWPosInput r d

/-- The target is the `w > 0` part of the full criterion `MWInput` (the converse of
`mwInput_of_parts`; proved in 2612.02152 as `MWInput.mwPosInput`). -/
theorem target_of_mwInput {r d : ℕ} (h : MWInput r d) : Target r d :=
  h.mwPosInput

end TopComb.MW

module

public import TopComb.MW.Main.Final
public import AdmissiblePrescribable.Results.Final

@[expose] public section

/-!
# `MWInput` from the MWPos program's endpoints

The library proves `MWPosInput 2 d` unconditionally (`TopComb.MW.mwPosInput_two`) and
`MWPosInput r d` for all `r`, `d` from the open statements (`TopComb.MW.mwPosInput_all_of_open`)
and from its one cited statement LML (`TopComb.MW.mwPosInput_all_of_lml`, assuming exactly
`∀ k, TopComb.MW.LMLInput k`). With 2612.02152's split (`AdmissiblePrescribable.Final.mwInput_of_mwPosInput`,
`MWInput` from `MWPosInput`; its input C1 is `surgeryCone`, proved there) this gives:
* `mwInput_two`: `MWInput 2 d` for every `d`, unconditionally;
* `mwInput_all_of_open`, `mwInput_all_of_lml`: `MWInput r d` for all `r`, `d` from the same
  hypotheses.

LML is proved for every `k` (`TopComb.MW.lmlInput`), so `MWPosInput r d` holds for all `r`, `d`
(`TopComb.mwPosInput`), and `MWInput r d` too (`mwInput_all`, `MWPos/LMLFinal.lean`); the endpoints
of 2612.02152 that took `MWPosInput` (`AdmissiblePrescribable.Final.theorem_4_3`, `theorem_1_6_a`,
`theorem_1_4_a`, `theorem_1_2_ii_a`) are unconditional.
-/

namespace AdmissiblePrescribable.MWPos

open TopComb TopComb.MW

/-- **`MWInput 2 d`** for every `d`, unconditionally: `mwPosInput_two` and 2612.02152's split with C1
(`AdmissiblePrescribable.Final.mwInput_of_mwPosInput`; C1 is `surgeryCone`, proved there). -/
theorem mwInput_two (d : ℕ) : MWInput 2 d :=
  AdmissiblePrescribable.Final.mwInput_of_mwPosInput (mwPosInput_two d)

/-- **`MWInput r d` for all `r`, `d`, from the open statements**: `mwPosInput_all_of_open` and
2612.02152's split with C1 (`AdmissiblePrescribable.Final.mwInput_of_mwPosInput`; C1 is `surgeryCone`, proved
there). -/
theorem mwInput_all_of_open (hS : ∀ k, L4.SurgStepStmt k)
    (r d : ℕ) : MWInput r d :=
  AdmissiblePrescribable.Final.mwInput_of_mwPosInput
    (mwPosInput_all_of_open hS r d)

/-- `MWInput r d` for all `r`, `d`, from the same primitive inputs. -/
theorem mwInput_all_of_lml (hL : ∀ k, LMLInput k) (r d : ℕ) : MWInput r d :=
  mwInput_all_of_open (surgStepStmt_all hL) r d

end AdmissiblePrescribable.MWPos

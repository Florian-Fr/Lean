module

public import TopComb.MW.Main.Lemma23
public import TopComb.MW.Main.R2Inputs
public import TopComb.Unknot.BaseStep
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.PairNbhdCollar
public import TopComb.Unknot.PairCollarProof

/-!
# Zeeman's unknotting induction, and `MWPosInput 2 d`

The four inputs of the unknotting induction (`TopComb.unknotBallStmt_all`) are proved:
* Lemma 23: proved (`TopComb.MW.lemma23Stmt`);
* C3: proved from Lemma 20's annotated chain, whose base step is `TopComb.L20Contact.baseStepStmt`
  (`TopComb.MW.baseStepColumnStmt`);
* the complement of a ball in a sphere: proved (`TopComb.UKCollar.ballComplementStmt`);
* C4: proved (`TopComb.pairNbhdStmt_all`): the boundary step in the external collar, the
  located pair step, and the pair collar `UKCollar.pairCollarStmt_of`.

So **Zeeman's unknotting of balls holds in every dimension** (`TopComb.MW.unknotBallStmt_all'`), and
**`MWPosInput 2 d` is proved** (`TopComb.MW.mwPosInput_two`, Skopenkov's Theorem 4.1 for `r = 2`,
`w > 0`), with no hypotheses and no cited statements. (`MWInput 2 d`, through 2612.02152's split,
is `AdmissiblePrescribable.MWPos.mwInput_two` in `papers/2612.02152`.) The forms from the pair
collar alone are also stated.
-/

@[expose] public section

namespace TopComb.MW

open TopComb

/-- **The base step of Lemma 20 on every column** (`L20Contact.baseStepStmt`). -/
theorem baseStepColumnStmt : BaseStepColumnStmt :=
  fun _ B => L20Contact.baseStepStmt B zero_lt_one

/-- **Zeeman's unknotting of balls in all dimensions** (`Pₙ` for every `n`), from the pair collar. -/
theorem unknotBallStmt_all_of_collar (hcol : ∀ q n, PairCollarStmt q n) (n : ℕ) :
    UnknotBallStmt n :=
  unknotBallStmt_all lemma23Stmt baseStepColumnStmt
    (fun n hPn hSn _ => pairNbhdStmt_of_collar hcol n hPn hSn) UKCollar.ballComplementStmt n

/-- **`MWPosInput 2 d`** (Skopenkov's Theorem 4.1 for `r = 2`, `w > 0`) from the pair collar alone. -/
theorem mwPosInput_two_of_collar (hcol : ∀ q n, PairCollarStmt q n) (d : ℕ) : MWPosInput 2 d :=
  mwPosInput_two_of_unknotInputs lemma23Stmt baseStepColumnStmt
    (fun n hPn hSn _ => pairNbhdStmt_of_collar hcol n hPn hSn) UKCollar.ballComplementStmt

/-- **Zeeman's unknotting of balls in every dimension** (`Pₙ` for all `n`), unconditionally. -/
theorem unknotBallStmt_all' (n : ℕ) : UnknotBallStmt n :=
  unknotBallStmt_all lemma23Stmt baseStepColumnStmt
    (fun n hPn hSn _ => pairNbhdStmt_all n hPn hSn) UKCollar.ballComplementStmt n

/-- **Skopenkov's Theorem 4.1 for `r = 2`, `w > 0`** [arXiv:1704.00143v5]: `MWPosInput 2 d` for every
`d`, unconditionally. -/
theorem mwPosInput_two (d : ℕ) : MWPosInput 2 d :=
  mwPosInput_two_of_unknotInputs lemma23Stmt baseStepColumnStmt
    (fun n hPn hSn _ => pairNbhdStmt_all n hPn hSn) UKCollar.ballComplementStmt

end TopComb.MW

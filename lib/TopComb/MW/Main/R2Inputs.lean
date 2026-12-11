module

public import TopComb.MW.Main.R2
public import TopComb.Unknot.UnknotInduction

/-!
# The `r = 2` theorem from the inputs of the unknotting induction

The induction `TopComb.unknotBallStmt_all` (`TopComb.Unknot.UnknotInduction`) proves Zeeman's
unknotting theorem for proper ball pairs of codimension `≥ 3`, `∀ p, UnknotBallStmt p`, from four
statements:
* `Lemma23Stmt`: Zeeman's Lemma 23, sunny collapsing;
* `BaseStepColumnStmt`: the base step of Lemma 20 with contacts;
* `PairNbhdStmt`: C4, small neighbourhoods of the sub-ball of a proper ball pair are
  standard, at each level `n + 1` from `Pₙ`, `Sₙ`, `BallComplementStmt`;
* `BallComplementStmt`: the complement of a PL ball in a PL sphere is a ball.

This file states the `r = 2` theorem (`TopComb.MW.mwPosInput_two_of_unknotBall`) from these four.
All four are proved (`TopComb.MW.Main.Unknotting`), and `TopComb.MW.mwPosInput_two` is the
unconditional form.
-/

@[expose] public section

namespace TopComb.MW

open TopComb

/-- **`MWPosInput 2 d`** from the four inputs of the unknotting induction. -/
theorem mwPosInput_two_of_unknotInputs {d : ℕ} (h23 : Lemma23Stmt)
    (hBS : BaseStepColumnStmt)
    (hC4 : ∀ n, UnknotBallStmt n → UnknotSphereStmt n → BallComplementStmt →
      PairNbhdStmt (n + 1)) (hBC : BallComplementStmt) : MWPosInput 2 d :=
  mwPosInput_two_of_unknotBall (unknotBallStmt_all h23 hBS hC4 hBC)

/-- **`MWInput 2 d`** from the four inputs of the unknotting induction. -/
theorem mwInput_two_of_unknotInputs {d : ℕ} (h23 : Lemma23Stmt)
    (hBS : BaseStepColumnStmt)
    (hC4 : ∀ n, UnknotBallStmt n → UnknotSphereStmt n → BallComplementStmt →
      PairNbhdStmt (n + 1)) (hBC : BallComplementStmt) : MWInput 2 d :=
  mwInput_two_of_unknotBall (unknotBallStmt_all h23 hBS hC4 hBC)

end TopComb.MW

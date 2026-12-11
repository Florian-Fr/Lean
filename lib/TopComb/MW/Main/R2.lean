module

public import TopComb.MW.Main.Global
public import TopComb.MW.R2.Interface
public import TopComb.MW.Global.Ball.Interface
public import TopComb.MW.R2.Freudenthal
public import TopComb.MW.R2.Unknot

@[expose] public section

/-!
# The case `r = 2`

`TopComb.MW.mwPosInput_two_of_U1` and `TopComb.MW.mwInput_two_of_U1`: the program's target for two disks, from the
`r = 2` local theorems (`TopComb.MW.localDisjunctionStmt_pfix`, `TopComb.MW.localRealizationStmt_pfix`)
through the P-fix assembly (`TopComb.MW.mwPosInput_two_pfix`, `TopComb.MW.mwInput_two_pfix`).

Inputs, as hypotheses. These are library statements that other packages prove (not citations of
the literature):
* `TopComb.MW.R2.ZeemanU1Stmt`: unknotting of ball pairs in codimension `≥ 3`;
* `TopComb.MW.R2.FrInjProdStmt`, `TopComb.MW.R2.FrOntoProdStmt`: Freudenthal in product form;
* `TopComb.MW.BallLemmaStmt 2 d k` for every `k`: the Ball Lemma.

The Ball Lemma is proved (`TopComb.MW.ballLemmaStmt`), so `TopComb.MW.mwPosInput_two_of_zeeman_freudenthal`
and `TopComb.MW.mwInput_two_of_zeeman_freudenthal` depend only on unknotting and Freudenthal in product
form. Freudenthal in product form is proved too (`TopComb.MW.R2.frInjProdStmt`,
`TopComb.MW.R2.frOntoProdStmt`), so `TopComb.MW.mwPosInput_two_of_zeeman` and
`TopComb.MW.mwInput_two_of_zeeman` depend only on unknotting (`TopComb.MW.R2.ZeemanU1Stmt`).
`TopComb.MW.R2.zeemanU1Stmt_of_unknotBall` derives that cube form from Zeeman's theorem for proper ball
pairs (`TopComb.UnknotBallStmt p`, the statement `Pₚ` of the unknotting induction), so
`TopComb.MW.mwPosInput_two_of_unknotBall` states the `r = 2` theorem from `∀ p, Pₚ` alone.
-/

namespace TopComb.MW

open TopComb

/-- **`MWPosInput 2 d`** from unknotting, Freudenthal (product form) and the Ball Lemma. -/
theorem mwPosInput_two_of_U1 {d : ℕ} (hU : R2.ZeemanU1Stmt) (hFi : R2.FrInjProdStmt)
    (hFo : R2.FrOntoProdStmt) (hball : ∀ k, BallLemmaStmt 2 d k) : MWPosInput 2 d :=
  mwPosInput_two_pfix (localDisjunctionStmt_pfix hU hFi d) (localRealizationStmt_pfix hU hFo d)
    hball

/-- **`MWInput 2 d`** from unknotting, Freudenthal (product form) and the Ball Lemma. -/
theorem mwInput_two_of_U1 {d : ℕ} (hU : R2.ZeemanU1Stmt) (hFi : R2.FrInjProdStmt)
    (hFo : R2.FrOntoProdStmt) (hball : ∀ k, BallLemmaStmt 2 d k) : MWInput 2 d :=
  mwInput_two_pfix (localDisjunctionStmt_pfix hU hFi d) (localRealizationStmt_pfix hU hFo d)
    hball

/-- **`MWPosInput 2 d`** from unknotting and Freudenthal (product form) alone. -/
theorem mwPosInput_two_of_zeeman_freudenthal {d : ℕ} (hU : R2.ZeemanU1Stmt)
    (hFi : R2.FrInjProdStmt) (hFo : R2.FrOntoProdStmt) : MWPosInput 2 d :=
  mwPosInput_two_of_U1 hU hFi hFo (ballLemmaStmt 2 d)

/-- **`MWInput 2 d`** from unknotting and Freudenthal (product form) alone. -/
theorem mwInput_two_of_zeeman_freudenthal {d : ℕ} (hU : R2.ZeemanU1Stmt)
    (hFi : R2.FrInjProdStmt) (hFo : R2.FrOntoProdStmt) : MWInput 2 d :=
  mwInput_two_of_U1 hU hFi hFo (ballLemmaStmt 2 d)

/-- **`MWPosInput 2 d`** from Zeeman unknotting alone. -/
theorem mwPosInput_two_of_zeeman {d : ℕ} (hU : R2.ZeemanU1Stmt) : MWPosInput 2 d :=
  mwPosInput_two_of_zeeman_freudenthal hU R2.frInjProdStmt R2.frOntoProdStmt

/-- **`MWInput 2 d`** from Zeeman unknotting alone. -/
theorem mwInput_two_of_zeeman {d : ℕ} (hU : R2.ZeemanU1Stmt) : MWInput 2 d :=
  mwInput_two_of_zeeman_freudenthal hU R2.frInjProdStmt R2.frOntoProdStmt

/-- **`MWPosInput 2 d`** from Zeeman's unknotting theorem for proper ball pairs of codimension
`≥ 3` (`∀ p, UnknotBallStmt p`). -/
theorem mwPosInput_two_of_unknotBall {d : ℕ} (hP : ∀ p, UnknotBallStmt p) : MWPosInput 2 d :=
  mwPosInput_two_of_zeeman (R2.zeemanU1Stmt_of_unknotBall hP)

/-- **`MWInput 2 d`** from Zeeman's unknotting theorem for proper ball pairs of codimension
`≥ 3`. -/
theorem mwInput_two_of_unknotBall {d : ℕ} (hP : ∀ p, UnknotBallStmt p) : MWInput 2 d :=
  mwInput_two_of_zeeman (R2.zeemanU1Stmt_of_unknotBall hP)

end TopComb.MW

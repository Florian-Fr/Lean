module

public import TopComb.MW.PLB.Endpoint
public import TopComb.MW.PLB.CutDownLemmaX
public import TopComb.MW.Main.R2Inputs

/-!
# The `r ≥ 3` theorem from its inputs

`TopComb.MW.L4.mwPosInput_of_open` states the `r ≥ 3` theorem (`3 ≤ r`, `2r ≤ d`) from unknotting
(`∀ p, UnknotBallStmt p`), `ConeBuildStmt`, `CutDownStmt`, `AnnulusStmt` and `GenPosFamStmt` (slicing is
discharged inside, by `TopComb.MW.L4.Slicing.slicingStmt`). This file records the reductions:
* unknotting rests on the four inputs of the unknotting induction (`TopComb.unknotBallStmt_all`),
  all proved (`TopComb.MW.unknotBallStmt_all'`);
* cut-down is proved (`TopComb.MW.L4.cutDownStmt`: RS 3.27 in a PL manifold and Lemma X);
* cone-building rests on one surgery step per dimension, `SurgStepStmt k`, and on
  `ConeImageCollapsesStmt` (`TopComb.MW.L4.coneBuildStmt_of`).
-/

@[expose] public section

namespace TopComb.MW.L4

open TopComb

/-- **`MWPosInput r d`, `r ≥ 3`**, from the four inputs of the unknotting induction,
cone-building, cut-down and the annulus theorem. -/
theorem mwPosInput_of_unknotInputs {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d) (h23 : Lemma23Stmt)
    (hBS : BaseStepColumnStmt)
    (hC4 : ∀ n, UnknotBallStmt n → UnknotSphereStmt n → BallComplementStmt →
      PairNbhdStmt (n + 1)) (hBC : BallComplementStmt)
    (hCB : ∀ w, ConeBuildStmt w) (hCut : ∀ w, CutDownStmt w) (hAn : AnnulusStmt)
    (hGP : GenPosFamStmt) : MWPosInput r d :=
  mwPosInput_of_open hr hd (unknotBallStmt_all h23 hBS hC4 hBC) hCB hCut hAn hGP

/-- **`MWPosInput r d`, `r ≥ 3`**, from the four inputs of the unknotting induction, the
surgery steps (`SurgStepStmt k` for every `k`), the collapse of cone images, the annulus theorem and
general position of families. Cut-down is proved (`cutDownStmt`); cone-building comes from the
surgery steps (`coneBuildStmt_of`). -/
theorem mwPosInput_of_unknotInputs_surg {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d)
    (h23 : Lemma23Stmt) (hBS : BaseStepColumnStmt)
    (hC4 : ∀ n, UnknotBallStmt n → UnknotSphereStmt n → BallComplementStmt →
      PairNbhdStmt (n + 1)) (hBC : BallComplementStmt)
    (hS : ∀ k, SurgStepStmt k) (hCI : ConeImageCollapsesStmt) (hAn : AnnulusStmt)
    (hGP : GenPosFamStmt) : MWPosInput r d :=
  mwPosInput_of_unknotInputs hr hd h23 hBS hC4 hBC (coneBuildStmt_of hS hCI) cutDownStmt hAn hGP

end TopComb.MW.L4

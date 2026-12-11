module

public import TopComb.MW.PLB.Fan
public import TopComb.MW.PLB.Realization
public import TopComb.MW.Main.Global
public import TopComb.MW.Global.Ball.Interface
public import TopComb.MW.R2.Unknot
public import TopComb.MW.R2.Interface
public import TopComb.MW.R2.Freudenthal
public import TopComb.MW.L4.PDrInj
public import TopComb.MW.LinearFrame.RelApproxBridge
public import TopComb.MW.PLB.SlicingProof
public import TopComb.MW.PLB.ConeLoop

@[expose] public section

/-!
# The `r ≥ 3` endpoint from the PL-B components

For `r ≥ 3` the bridge hypothesis `MWCodim3 r d` holds as soon as `2r ≤ d` (`mwCodim3_of_le`;
below that `MWPosInput r d` has no instance with `∑ dd > (r - 1)d`, `mwPosInput_of_lt`).

* `mwInput_of_parts`: local disjunction from its components (`localDisjunction_of_parts`), local
  realization proved (`localRealization`, `PLB/Realization.lean`), the Ball Lemma proved
  (`ballLemmaStmt`).
* `mwInput_of_open` / `mwPosInput_of_open`: the remaining inputs as hypotheses — `Pₚ` for all `p`
  (`UnknotBallStmt`, giving U1-PL and, through the `r = 2` chain, the P-fix base), cone-building,
  cut-down, the annulus theorem and general position of families rel `∂` (`GenPosFamStmt`). Slicing
  (`Slicing.slicingStmt`), product desuspension (`pdrInjStmt`) and relative PL approximation
  (`relPLApproxStmt`) are discharged.
-/

namespace TopComb.MW.L4

open TopComb

/-- For `r ≥ 3`, `MWCodim3 r d` holds when `2r ≤ d`. -/
theorem mwCodim3_of_le {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d) : MWCodim3 r d := by
  intro a ha h
  by_contra hlt
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have h1 : e ≤ a := by omega
  have h2 : (r + 1) * e ≤ (r + 1) * a := Nat.mul_le_mul_left _ h1
  nlinarith

/-- **`MWInput r d` for `r ≥ 3`, `2r ≤ d`, from the local-disjunction components**:
local disjunction by its assembly, local realization and the Ball Lemma proved; the
globalization gives `MWInput`. -/
theorem mwInput_of_parts {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d)
    (hU : ZeemanU1PLStmt) (hSl : SlicingStmt) (hCB : ∀ w, ConeBuildStmt w)
    (hCut : ∀ w, CutDownStmt w) (hAn : AnnulusStmt) (hPD : PDrInjStmt)
    (hApx : RelPLApproxStmt) (hGP : GenPosFamStmt)
    (h2 : ∀ d, LocalDisjunctionStmt 2 d (FamilyClass.pfix 2 d)) : MWInput r d :=
  mwInput_of_local ⟨FamilyClass.hasPL_pl r d,
    localDisjunction_of_parts hU hSl hCB hCut hAn hPD hApx hGP h2 r d hr,
    localRealization r d hr, ballLemmaStmt r d⟩ (mwCodim3_of_le hr hd)

/-- The `r ≥ 3` target, `2r ≤ d`, from the local-disjunction components. -/
theorem mwPosInput_of_parts {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d)
    (hU : ZeemanU1PLStmt) (hSl : SlicingStmt) (hCB : ∀ w, ConeBuildStmt w)
    (hCut : ∀ w, CutDownStmt w) (hAn : AnnulusStmt) (hPD : PDrInjStmt)
    (hApx : RelPLApproxStmt) (hGP : GenPosFamStmt)
    (h2 : ∀ d, LocalDisjunctionStmt 2 d (FamilyClass.pfix 2 d)) : MWPosInput r d :=
  (mwInput_of_parts hr hd hU hSl hCB hCut hAn hPD hApx hGP h2).mwPosInput

/-- **`MWInput r d` for `r ≥ 3`, `2r ≤ d`, from the remaining inputs only**: `Pₚ` (unknotting of
proper ball pairs of codimension `≥ 3`), cone-building, cut-down, the annulus theorem and general
position of families rel `∂` (`GenPosFamStmt`). -/
theorem mwInput_of_open {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d) (hP : ∀ p, UnknotBallStmt p)
    (hCB : ∀ w, ConeBuildStmt w) (hCut : ∀ w, CutDownStmt w)
    (hAn : AnnulusStmt) (hGP : GenPosFamStmt) : MWInput r d :=
  mwInput_of_parts hr hd (zeemanU1PLStmt_of_unknotBall hP) Slicing.slicingStmt hCB hCut hAn pdrInjStmt
    relPLApproxStmt hGP fun d =>
      localDisjunctionStmt_pfix (R2.zeemanU1Stmt_of_unknotBall hP) R2.frInjProdStmt d

/-- **The `r ≥ 3` target, `2r ≤ d`, from the remaining inputs only.** -/
theorem mwPosInput_of_open {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d) (hP : ∀ p, UnknotBallStmt p)
    (hCB : ∀ w, ConeBuildStmt w) (hCut : ∀ w, CutDownStmt w)
    (hAn : AnnulusStmt) (hGP : GenPosFamStmt) : MWPosInput r d :=
  (mwInput_of_open hr hd hP hCB hCut hAn hGP).mwPosInput

/-- **The `r ≥ 3` target, `2r ≤ d`, with cone-building reduced to its parts**:
the per-cell surgery steps (`SurgStepStmt k`, from LML) and the collapse of embedded cones
(`ConeImageCollapsesStmt`). -/
theorem mwPosInput_of_open_surg {r d : ℕ} (hr : 3 ≤ r) (hd : 2 * r ≤ d)
    (hP : ∀ p, UnknotBallStmt p) (hS : ∀ k, SurgStepStmt k) (hC : ConeImageCollapsesStmt)
    (hCut : ∀ w, CutDownStmt w) (hAn : AnnulusStmt) (hGP : GenPosFamStmt) : MWPosInput r d :=
  mwPosInput_of_open hr hd hP (coneBuildStmt_of hS hC) hCut hAn hGP

end TopComb.MW.L4

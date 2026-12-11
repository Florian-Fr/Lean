module

public import TopComb.MW.PLB.CutDown.Bridge
public import TopComb.MW.PLB.SliceManifold
public import TopComb.MW.PLB.CutDown.Discharge

/-!
# Lemma X discharges cut-down's slice hypothesis

The cut-down (`CutDown/Bridge.lean`) states Lemma X locally as `CutDown.SliceManifoldNewStmt`,
with the text of `SliceManifoldStmt` (manifold and interior clause), which is proved
(`TopComb.MW.L4.sliceManifoldStmt`). The two statements agree, so cut-down rests on
`CollapsibleSublevelBallStmt` alone (and on the `0 < q` form of `CutDownStmt`). That is proved
too (`collapsibleSublevelBallStmt`, RS 3.27 in a PL manifold), so cut-down is unconditional
(`cutDownStmt`).
-/

@[expose] public section

namespace TopComb.MW.L4

/-- Lemma X, in the form cut-down consumes. -/
theorem sliceManifoldNewStmt : CutDown.SliceManifoldNewStmt := sliceManifoldStmt

/-- **Cut-down** from `CollapsibleSublevelBallStmt` alone (with Lemma X; the
`0 < q` form of `CutDownStmt`). -/
theorem cutDownStmt_of_csb (hC : CollapsibleSublevelBallStmt) (w : ℕ) : CutDownStmt w :=
  cutDownStmt_of' sliceManifoldNewStmt hC w

/-- **Cut-down, unconditionally** (`collapsibleSublevelBallStmt` and Lemma X). -/
theorem cutDownStmt (w : ℕ) : CutDownStmt w :=
  cutDownStmt_of_csb collapsibleSublevelBallStmt w

end TopComb.MW.L4

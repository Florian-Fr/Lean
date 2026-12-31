import RandomThresholds.LocalGlobalSparseWitness

/-! Final deterministic local lower assembly with the correct local
density event, actual component margin, exact ambient label-size
condition, and sparse linear root-face cutoff. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.LocalGlobal
open TriComplex Pruning Finset
noncomputable section
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable {X : TriComplex V E F}

theorem rootSupportBound_le_coarseRangeSupport (r C m : ℕ) (hm : m≤4) :
    rootSupportBound r C m ≤ coarseRangeSupport r C := by
  unfold rootSupportBound coarseRangeSupport globalConstant coarseRange coarseConstant
  have h : 2*(200*r^2+2)*(2*m) ≤ 448000000*(200*r^2+2)^2 := by
    calc
      _ ≤ 2*(200*r^2+2)*8 := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by
        let x := 200*r^2+2
        change 2*x*8 ≤ 448000000*x^2
        have hx : 2≤x := by simp [x]
        have hx' := Nat.mul_le_mul_left x hx
        nlinarith
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h)

/-- LM root filling with linear sparse face budget. The two
density/margin properties are exactly bounded-chart statements. -/
theorem lm_rootSmallFill_of_local_events {m : ℕ} (A : X.ActualCycle m) (hm : m≤4)
    (M freeze disk margin steps r B K : ℕ) (hB : 1≤B) (hK : 1≤K)
    (hdisk : 1≤disk) (hmargin : 1≤margin) (hr : 1≤r)
    (hR : capRadius (2*max 2 (3*freeze)+disk*steps)≤r)
    (hM : coarseRangeSupport r (2*(2*((3*K)*B))+1)≤M)
    (density : ActualChartSelective X M false)
    (geom : ActualChartMargin X M freeze disk margin steps)
    (bound : AmbientPureLabelBound X M B (fun _ _ => True))
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartF U)≤K*U.card)
    (hn : X.PathRel A.base A.base (List.ofFn A.darts) []) :
    A.SmallFill X (K*rootSupportBound r (2*(2*((3*K)*B))+1) m) := by
  let C := 2*(2*((3*K)*B))+1
  have hcomp := localShortWordCompression_lm_of_local_ambient X r M B K hB hK density bound sparse
  have hmetric := metric_supplier_of_chart_margin X M freeze disk margin steps r false
    hdisk hmargin hR density geom
  have hface (U : Finset V) (hU : U.card≤rootSupportBound r C m) :
      Nat.card (X.ChartF U)≤K*rootSupportBound r C m :=
    (sparse U (hU.trans ((rootSupportBound_le_coarseRangeSupport r C m hm).trans hM))).trans
      (Nat.mul_le_mul_left K hU)
  exact witnessed_null_root_smallFill A hr hcomp (chartWordDrawingSupplier_of_metric X r M hmetric)
    hM hface hn

/-- Flag root filling with the sharper actual minimum-supported
mod-two face bound: faces are controlled by genuine chart edges. -/
theorem flag_rootSmallFill_of_local_events {m : ℕ} (A : X.ActualCycle m) (hm : m≤4)
    (M freeze disk margin steps r B K : ℕ) (hB : 1≤B) (hK : 1≤K)
    (hdisk : 1≤disk) (hmargin : 1≤margin) (hr : 1≤r)
    (hR : capRadius (2*max 2 (3*freeze)+disk*steps)≤r)
    (hM : coarseRangeSupport r (2*(2*(K*(B*(r+2))))+1)≤M)
    (density : ActualChartSelective X M true)
    (geom : ActualChartMargin X M freeze disk margin steps)
    (clean : Set F→ℕ→Prop) (bound : AmbientPureLabelBound X M B clean)
    (hclean : LocalMinimumCleanBound X r M clean)
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartE U)≤K*U.card)
    (hn : X.PathRel A.base A.base (List.ofFn A.darts) []) :
    A.SmallFill X (K*rootSupportBound r (2*(2*(K*(B*(r+2))))+1) m) := by
  let C := 2*(2*(K*(B*(r+2))))+1
  have hcomp := localShortWordCompression_flag_of_local_ambient X r M B K hB hK density clean bound hclean sparse
  have hmetric := metric_supplier_of_chart_margin X M freeze disk margin steps r true
    hdisk hmargin hR density geom
  have hedge (U : Finset V) (hU : U.card≤rootSupportBound r C m) :
      Nat.card (X.ChartE U)≤K*rootSupportBound r C m :=
    (sparse U (hU.trans ((rootSupportBound_le_coarseRangeSupport r C m hm).trans hM))).trans
      (Nat.mul_le_mul_left K hU)
  exact witnessed_null_root_smallFill_edges A hr hcomp (chartWordDrawingSupplier_of_metric X r M hmetric)
    hM hedge hn

#print axioms rootSupportBound_le_coarseRangeSupport
#print axioms lm_rootSmallFill_of_local_events
#print axioms flag_rootSmallFill_of_local_events
end
end RandomThresholds.LocalGlobal

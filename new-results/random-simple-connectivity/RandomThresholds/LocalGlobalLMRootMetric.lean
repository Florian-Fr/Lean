import RandomThresholds.LocalGlobalSparseAssembly

/-! LM needs only the actual connected-chart metric certificate from
its own no-cap phase argument, not the flag-specific edge sparsity
required by the generic geometric margin structure. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace RandomThresholds.LocalGlobal
open TriComplex Pruning
noncomputable section
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable {X : TriComplex V E F}

theorem lm_rootSmallFill_of_metric_events {m : ℕ} (A : X.ActualCycle m) (hm : m≤4)
    (M r B K : ℕ) (hB : 1≤B) (hK : 1≤K) (hr : 1≤r)
    (hM : coarseRangeSupport r (2*(2*((3*K)*B))+1)≤M)
    (density : ActualChartSelective X M false)
    (metric : ConnectedChartMetricSupplier X r M)
    (bound : AmbientPureLabelBound X M B (fun _ _ => True))
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartF U)≤K*U.card)
    (hn : X.PathRel A.base A.base (List.ofFn A.darts) []) :
    A.SmallFill X (K*rootSupportBound r (2*(2*((3*K)*B))+1) m) := by
  let C := 2*(2*((3*K)*B))+1
  have hcomp := localShortWordCompression_lm_of_local_ambient X r M B K hB hK density bound sparse
  have hface (U : Finset V) (hU : U.card≤rootSupportBound r C m) :
      Nat.card (X.ChartF U)≤K*rootSupportBound r C m :=
    (sparse U (hU.trans ((rootSupportBound_le_coarseRangeSupport r C m hm).trans hM))).trans
      (Nat.mul_le_mul_left K hU)
  exact witnessed_null_root_smallFill A hr hcomp (chartWordDrawingSupplier_of_metric X r M metric)
    hM hface hn

theorem lm_root_word_nonnull_of_metric_events {m : ℕ} (A : X.ActualCycle m) (hm : m≤4)
    (M r B K : ℕ) (hB : 1≤B) (hK : 1≤K) (hr : 1≤r)
    (hM : coarseRangeSupport r (2*(2*((3*K)*B))+1)≤M)
    (density : ActualChartSelective X M false)
    (metric : ConnectedChartMetricSupplier X r M)
    (bound : AmbientPureLabelBound X M B (fun _ _ => True))
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartF U)≤K*U.card)
    (hno : ¬A.SmallFill X (K*rootSupportBound r (2*(2*((3*K)*B))+1) m)) :
    WordClass.mk A.walk≠WordClass.id A.base := by
  intro h
  exact hno (lm_rootSmallFill_of_metric_events A hm M r B K hB hK hr hM density metric bound sparse
    (WordClass.eq_of_mk A.walk (.nil _) h))

#print axioms lm_rootSmallFill_of_metric_events
#print axioms lm_root_word_nonnull_of_metric_events
end
end RandomThresholds.LocalGlobal

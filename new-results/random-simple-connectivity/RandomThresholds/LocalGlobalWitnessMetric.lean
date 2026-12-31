import RandomThresholds.LocalGlobalWitnessRange
import RandomThresholds.PruningChartWordSupplier

/-! The corrected actual root-nonnull conclusion now consumes the
actual connected-chart universal-cover metric certificate itself.
The remaining lower random input is finite local compression,
geometric metric margins, and the actual support-exclusion event. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning
noncomputable section

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F]
variable {X : TriComplex V E F} {r M C m N : ℕ}

theorem witnessed_root_word_nonnull_of_metric (A : X.ActualCycle m)
    (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (metric : ConnectedChartMetricSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hface : ∀ U : Finset V, U.card≤rootSupportBound r C m→Nat.card (X.ChartF U)≤N)
    (hno : ¬A.SmallFill X N) : WordClass.mk A.walk≠WordClass.id A.base :=
  witnessed_root_word_nonnull A hr compress (chartWordDrawingSupplier_of_metric X r M metric) hM hface hno

end
end RandomThresholds.LocalGlobal

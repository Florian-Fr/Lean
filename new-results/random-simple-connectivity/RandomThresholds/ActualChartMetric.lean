import RandomThresholds.ActualChartDensity
import RandomThresholds.PruningChartWordSupplier
import RandomThresholds.PruningGeometricCover
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex Pruning LocalGlobal

variable {V E F : Type} [LinearOrder V] [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

/-- The precise actual geometric margin in every bounded connected chart.
The chart contains every genuine parallel edge and trigon on its labels.
No global simple-connectivity or global short-loop compression is assumed. -/
def ActualChartMargin (M freeze L margin steps : ℕ) : Prop :=
  ∀ U : Finset V, U.card≤M → (X.vertexChart U).GraphConnected →
    ∀ [Nonempty (ChartV U)] [Nonempty (X.ChartE U)],
      letI : Fintype (ChartV U) := Fintype.ofFinite _
      letI : Fintype (X.ChartE U) := Fintype.ofFinite _
      letI : Fintype (X.ChartF U) := Fintype.ofFinite _
      (36*margin:ℝ)*Real.log (Fintype.card (X.ChartF U):ℝ)<steps ∧
      ∀ A : ActiveConfig (X.vertexChart U) freeze, 0<A.active (X.vertexChart U) →
        Nonempty (GeometricComponentMargin (X.vertexChart U) A L margin)

/-- Actual small-chart selective normalized density after adaptive merging. -/
def ActualChartSelective (M : ℕ) (flag : Bool) : Prop :=
  ∀ U : Finset V, U.card≤M →
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    (X.vertexChart U).SelectiveDensity flag

/-- The checked phase selector yields the actual finite chart metric
supplier at an explicit radius. Thus the only remaining random metric
obligation is precisely geometric component margin and leaf supply. -/
theorem metric_supplier_of_chart_margin (M freeze L margin steps r : ℕ)
    (flag : Bool) (hL : 1≤L) (hs : 1≤margin)
    (hr : capRadius (2*max 2 (3*freeze)+L*steps)≤r)
    (hd : ActualChartSelective X M flag) (hg : ActualChartMargin X M freeze L margin steps) :
    ConnectedChartMetricSupplier X r M := by
  intro U hU hc hV hE
  letI : Nonempty (ChartV U) := hV
  letI : Nonempty (X.ChartE U) := hE
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  letI : Fintype (X.ChartF U) := Fintype.ofFinite _
  obtain ⟨hsteps,hgeom⟩ := hg U hU hc
  obtain ⟨m,hm,hq⟩ := full_chart_geometric_cover (X.vertexChart U) (M:=freeze) L margin hL hs flag
    (hd U hU) hc hgeom steps hsteps
  refine ⟨m,?_,hq⟩
  exact (show capRadius m≤capRadius (2*max 2 (3*freeze)+L*steps) by unfold capRadius; omega).trans hr

/-- Actual terminal flag image quotient with the actual rich-free/clean
disk margin gives the connected-chart metric supplier. -/
theorem flag_terminal_metric {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (M freeze L margin steps r : ℕ) (hL : 1≤L) (hs : 1≤margin)
    (hr : capRadius (2*max 2 (3*freeze)+L*steps)≤r)
    (ht : PartitionTerminal (flagMergerObstruction G M) P)
    (hg : ActualChartMargin (FlagQX G P) M freeze L margin steps) :
    ConnectedChartMetricSupplier (FlagQX G P) r M :=
  metric_supplier_of_chart_margin (FlagQX G P) M freeze L margin steps r true hL hs hr
    (fun U hU => flag_terminal_chart_density G P M ht U hU) hg

/-- Actual terminal faithful digon quotient, with the same actual chart
metric conclusion. -/
theorem lm_terminal_metric {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (M freeze L margin steps r : ℕ) (allow : ℕ → ℕ) (hL : 1≤L) (hs : 1≤margin)
    (hr : capRadius (2*max 2 (3*freeze)+L*steps)≤r)
    (ht : PartitionTerminal (lmMergerObstruction Y M allow) P) :
    let X := actualLMTriComplex Y
    letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
    letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
    letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
    ActualChartMargin (X.digonQuotient P.classLabel) M freeze L margin steps →
      ConnectedChartMetricSupplier (X.digonQuotient P.classLabel) r M := by
  let X := actualLMTriComplex Y
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  change ActualChartMargin (X.digonQuotient P.classLabel) M freeze L margin steps → ConnectedChartMetricSupplier (X.digonQuotient P.classLabel) r M
  intro hg
  exact metric_supplier_of_chart_margin (X.digonQuotient P.classLabel) M freeze L margin steps r false hL hs hr
    (fun U hU => lm_terminal_chart_density Y P M allow ht U hU) hg

end RandomThresholds

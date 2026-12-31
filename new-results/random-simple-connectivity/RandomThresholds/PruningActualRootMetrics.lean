import RandomThresholds.PruningFlagAmbientExclusion
import RandomThresholds.PruningLMLabelNearSurface
import RandomThresholds.LocalGlobalLMRootMetric

/-! The actual full-chart geometric metric suppliers for both models
feed the noncircular witnessed-cap root lower theorem. Remaining
premises are the actual random bounded-support absence events
and the explicit scalar parameter inequalities. -/
namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable [Nonempty (Fin n)] [Nonempty (OriginalEdge (FlagQK G P))]

theorem flag_actual_root_word_nonnull {m : ℕ} (A : (FlagQX G P).ActualCycle m) (hm : m≤4)
    (M freeze q0 R L steps k B : ℕ) (ε : ℝ)
    (hB : 1≤B) (hkpos : 1≤k)
    (hq0 : 0<q0) (hR : 8*q0≤R) (hfreeze : 32*q0≤freeze)
    (hε : 1/(R:ℝ)+3/(8*q0:ℝ)≤ε) (hε' : ε≤3) (hL : 1≤L)
    (hsp : ∀ W : Finset (Fin n),W.card≤M→Nat.card ((FlagQX G P).ChartE W)≤4*W.card)
    (ht : PartitionTerminal (flagMergerObstruction G M) P)
    (hex : FlagNearSurfaceMarkedExcluded G P M q0 R L ε)
    (hk : capRadius (2*max 2 (3*freeze)+L*steps)≤k)
    (hsteps : (36*R : ℝ)*Real.log ((M:ℝ)^3)<(steps:ℝ))
    (clean : Set (FlagQFace G P)→ℕ→Prop)
    (bound : AmbientPureLabelBound (FlagQX G P) M B clean)
    (hclean : LocalMinimumCleanBound (FlagQX G P) k M clean)
    (hM : coarseRangeSupport k (2*(2*(4*(B*(k+2))))+1)≤M)
    (hno : ¬A.SmallFill (FlagQX G P) (4*rootSupportBound k (2*(2*(4*(B*(k+2))))+1) m)) :
    WordClass.mk A.walk≠WordClass.id A.base := by
  let X := FlagQX G P
  let C := 2*(2*(4*(B*(k+2))))+1
  have density : ActualChartSelective X M true := fun U hU=>flag_terminal_chart_density G P M ht U hU
  have hcomp := localShortWordCompression_flag_of_local_ambient X k M B 4 hB (by decide)
    density clean bound hclean hsp
  have hsupp := flagChartWordDrawingSupplier_of_actual_exclusion G P M freeze q0 R L steps k ε hq0 hR hfreeze
    hε hε' hL hsp ht hex hk hsteps
  have hedge (U : Finset (Fin n)) (hU : U.card≤rootSupportBound k C m) :
      Nat.card (X.ChartE U)≤4*rootSupportBound k C m :=
    (hsp U (hU.trans ((rootSupportBound_le_coarseRangeSupport k C m hm).trans hM))).trans
      (Nat.mul_le_mul_left 4 hU)
  intro hn
  exact hno (witnessed_null_root_smallFill_edges A hkpos hcomp hsupp hM hedge
    (WordClass.eq_of_mk A.walk (.nil _) hn))

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F)

theorem lm_actual_root_word_nonnull {m : ℕ} (A : X.ActualCycle m) (hm : m≤4)
    (M freeze q0 R L steps k B : ℕ) (ε : ℝ)
    (hB : 1≤B) (hkpos : 1≤k)
    (hq0 : 0<q0) (hR : 9*q0≤R) (hfreeze : 27*q0≤freeze)
    (hε : 1/(R:ℝ)+3/(9*q0:ℝ)≤ε) (hε' : ε≤2) (hL : 1≤L)
    (hsp : ∀ U : Finset V,U.card≤M→Nat.card (X.ChartF U)≤3*U.card)
    (density : ActualChartSelective X M false)
    (hex : LMNearSurfaceLabelExcluded X M q0 R ε)
    (hk : capRadius (2*max 2 (3*freeze)+L*steps)≤k)
    (hsteps : (36*R : ℝ)*Real.log (3*(M:ℝ))<(steps:ℝ))
    (bound : AmbientPureLabelBound X M B (fun _ _=>True))
    (hM : coarseRangeSupport k (2*(2*((3*3)*B))+1)≤M)
    (hno : ¬A.SmallFill X (3*rootSupportBound k (2*(2*((3*3)*B))+1) m)) :
    WordClass.mk A.walk≠WordClass.id A.base := by
  have metric := lmMetricSupplier_of_label_exclusion X freeze M q0 R L steps k ε hsp density
    hex hq0 hR hfreeze hε hε' hL hk hsteps
  exact lm_root_word_nonnull_of_metric_events A hm M k B 3 hB (by decide) hkpos hM density metric bound hsp hno

#print axioms flag_actual_root_word_nonnull
#print axioms lm_actual_root_word_nonnull
end
end RandomThresholds.Pruning

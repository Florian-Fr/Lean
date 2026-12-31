import RandomThresholds.PruningLMCodeBounds

namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
local instance lmRootCodeEdgeFinite : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
local instance lmRootCodeEdgeFintype : Fintype (LMEdge Y P) := Fintype.ofFinite _
local instance lmRootCodeEdgeDecEq : DecidableEq (LMEdge Y P) := Classical.decEq _
local instance lmRootCodeFaceDecEq : DecidableEq (LMTrigon Y P) := Classical.decEq _
local instance lmRootCodeTrigFintype : Fintype (LMTrigon Y P) := Fintype.ofFinite _
variable [Nonempty (Fin n)] [Nonempty (LMEdge Y P)]

theorem lm_actual_root_word_nonnull_codes {m : ℕ} (A : (LMQ Y P).ActualCycle m) (hm : m≤4)
    (M freeze q0 R L steps k B : ℕ) (ε : ℝ)
    (hB : 1≤B) (hkpos : 1≤k)
    (hq0 : 0<q0) (hR : 9*q0≤R) (hfreeze : 27*q0≤freeze)
    (hε : 1/(R:ℝ)+3/(9*q0:ℝ)≤ε) (hε' : ε≤2) (hL : 1≤L)
    (hsp : ∀ U : Finset (Fin n),U.card≤M→Nat.card ((LMQ Y P).ChartF U)≤3*U.card)
    (density : ActualChartSelective (LMQ Y P) M false)
    (hex : LMNearSurfaceCodeExcluded Y P M q0 R ε)
    (hk : capRadius (2*max 2 (3*freeze)+L*steps)≤k)
    (hsteps : (36*R : ℝ)*Real.log (3*(M:ℝ))<(steps:ℝ))
    (bound : LMSmallBoundaryCodeExcluded Y P M B)
    (hM : coarseRangeSupport k (2*(2*((3*3)*B))+1)≤M)
    (hno : ¬A.SmallFill (LMQ Y P) (3*rootSupportBound k (2*(2*((3*3)*B))+1) m)) :
    WordClass.mk A.walk≠WordClass.id A.base := by
  classical
  exact lm_actual_root_word_nonnull (LMQ Y P) A hm M freeze q0 R L steps k B ε
    hB hkpos hq0 hR hfreeze hε hε' hL hsp density
    (lmNearSurfaceLabelExcluded_of_code Y P M q0 R ε hex) hk hsteps
    (lmAmbientPureLabelBound_of_code Y P M B bound) hM hno

#print axioms lm_actual_root_word_nonnull_codes
end
end RandomThresholds.Pruning

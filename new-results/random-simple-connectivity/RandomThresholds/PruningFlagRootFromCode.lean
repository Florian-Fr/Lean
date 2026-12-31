import RandomThresholds.PruningActualRootMetrics
import RandomThresholds.PruningNearSurfaceCode
import RandomThresholds.PruningMinimumAtlasClean
import RandomThresholds.PruningFlagRootComplete
namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable [Nonempty (Fin n)] [Nonempty (OriginalEdge (FlagQK G P))]

theorem flag_actual_root_word_nonnull_code {m : ℕ} (A : (FlagQX G P).ActualCycle m) (hm : m≤4)
    (M freeze q0 R L steps k B : ℕ) (ε : ℝ)
    (hB : 1≤B) (hkpos : 1≤k)
    (hq0 : 0<q0) (hR : 8*q0≤R) (hfreeze : 32*q0≤freeze)
    (hε : 1/(R:ℝ)+3/(8*q0:ℝ)≤ε) (hε' : ε≤3) (hL : 1≤L)
    (hsp : ∀ W : Finset (Fin n),W.card≤M→Nat.card ((FlagQX G P).ChartE W)≤4*W.card)
    (ht : PartitionTerminal (flagMergerObstruction G M) P)
    (hex : FlagNearSurfaceCodeExcluded G P M q0 R L ε)
    (hk : capRadius (2*max 2 (3*freeze)+L*steps)≤k)
    (hsteps : (36*R : ℝ)*Real.log ((M:ℝ)^3)<(steps:ℝ))
    (bound : AmbientPureLabelBound (FlagQX G P) M B (FlagMinimumClean G P))
    (hM : coarseRangeSupport k (2*(2*(4*(B*(k+2))))+1)≤M)
    (hno : ¬A.SmallFill (FlagQX G P) (4*rootSupportBound k (2*(2*(4*(B*(k+2))))+1) m)) :
    WordClass.mk A.walk≠WordClass.id A.base := by
  exact flag_actual_root_word_nonnull_clean G P A hm M freeze q0 R L steps k B ε hB hkpos
    hq0 hR hfreeze hε hε' hL hsp ht (flagNearSurfaceMarkedExcluded_of_code G P M q0 R L ε hex)
    hk hsteps bound hM hno

#print axioms flag_actual_root_word_nonnull_code
end
end RandomThresholds.Pruning

import RandomThresholds.TopologyFlagArbitraryAtlas
import RandomThresholds.PruningMinimumAtlasBudget

/-! Actual near-surface minimum small-boundary supports supply the
finite marked local code with the additional word-length allowance. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance flagSmallCodeFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance flagSmallCodeEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance flagSmallCodeVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flag_small_boundary_marked_code (j H : ℕ)
    (hc : (FlagSupport G P S).DualConnected)
    (hχ : (FlagSupport G P S).normalizedChi≤1)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hm : ((flagActualTests G P S).card : ℤ)=3*(flagSupportQ G P S : ℤ)-j-3+H)
    (hClean : FlagMinimumCleanFinite G P S j) :
    ∃ A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card
      (126000*nearSurfaceRoleBound (flagSupportQ G P S) (H+j+1)+2*j),
    ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val) := by
  obtain ⟨U⟩ := flag_actual_small_boundary_safe_atlas G P S j H hc hχ hd hm
  have hχ' : (FlagSupport G P S).normalizedChi≤2 := hχ.trans (by decide)
  apply U.bounded_marked_code_chooser G P S (by omega) j (by omega) hχ' hd _ (by omega)
  intro r trees htree
  obtain ⟨marks,_,hOrig,hHit,hBudget⟩ := FlagMinimumCleanFinite.marked_budget G P S U.atlas
    (H+j+1) j hClean U.label_range U.vertex_bound U.aux_bound U.lost_bound
  exact ⟨marks,hOrig,fun i=>hHit i (r i) (trees i) (htree i),hBudget⟩

end
end RandomThresholds

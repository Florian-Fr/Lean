import RandomThresholds.PruningMinimumAtlasClean
import RandomThresholds.TopologyFlagAtlasMarkBudget
namespace RandomThresholds.Pruning
open Finset TriComplex PlanarEnumeration
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (S : Finset (FlagQFace G P))
local instance minimumAtlasFaceFinite : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
variable (T : LiteralSphereAtlas (fun f : ↑S => flagLiftFaceTest G P f.1))
local instance minimumAtlasIndexFinite : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
local instance minimumAtlasVertexFinite : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
local instance minimumAtlasFaceRoleFinite : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
local instance minimumAtlasIndexDecEq : DecidableEq T.Index := Classical.decEq _
local instance minimumAtlasRoleOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
abbrev minimumAtlasQ := ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card

theorem FlagMinimumCleanFinite.marked_budget (R j : ℕ)
    (hClean : FlagMinimumCleanFinite G P S j)
    (hRange : T.labelRange _ = ↑(flagTestLabels G P S))
    (hV : T.vertexCount _≤minimumAtlasQ G P S+21200*nearSurfaceRoleBound (minimumAtlasQ G P S) R)
    (hAux : T.auxCount _≤78000*nearSurfaceRoleBound (minimumAtlasQ G P S) R)
    (hLost : Nat.card T.lost≤1800*nearSurfaceRoleBound (minimumAtlasQ G P S) R) :
    ∃ marks : Finset (T.Index×Finset (Sigma T.Vertex)),
      literalAux _ T⊆marks ∧
      (∀ p∈marks,p.2∈literalSheet _ T p.1 ∧ p.2.card=3) ∧
      (∀ i r trees,Represents (literalSheet _ T i) r trees→LeavesHit (sheetMarks marks i) trees) ∧
      marks.card≤126000*nearSurfaceRoleBound (minimumAtlasQ G P S) R+2*j := by
  classical
  obtain ⟨marks,hsub,hactual,hhit,hbudget⟩ := hClean T hRange
  refine ⟨marks,hsub,hactual,hhit,?_⟩
  have hq := flagLiteral_projected_distinct_roles G P S T hRange
  unfold QuotientClean.literalMarkedBudget at hbudget
  have hbudget' : marks.card ≤ T.auxCount _ + 2*(T.vertexCount _ - minimumAtlasQ G P S) + 3*Nat.card T.lost + 2*j := by
    calc
      _ ≤ _ := hbudget
      _ = _ := by
        congr 1
        congr 1
        congr 1
        congr 1
        congr 1
  clear hbudget
  change _ ≤ minimumAtlasQ G P S + _ at hV
  unfold minimumAtlasQ at *
  omega

theorem FlagMinimumClean.coe_finset (j : ℕ)
    (H : FlagMinimumClean G P (↑S : Set (FlagQFace G P)) j) :
    FlagMinimumCleanFinite G P S j := by
  unfold FlagMinimumClean at H
  simpa using H

#print axioms FlagMinimumCleanFinite.marked_budget
#print axioms FlagMinimumClean.coe_finset
end
end RandomThresholds.Pruning

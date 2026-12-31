import RandomThresholds.PruningFlagAmbientExclusion
import RandomThresholds.TopologyFlagArbitraryAtlas

namespace RandomThresholds.Pruning
open Finset TriComplex PlanarEnumeration
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
local instance nearSurfaceCodeFaces : Fintype (FlagQFace G P) := Fintype.ofFinite _

def FlagNearSurfaceCodeExcluded (M q0 R L : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (FlagQFace G P), flagSupportLabelCount G P S≤M →
    q0<flagSupportLabelCount G P S →
    (3-ε)*(flagSupportLabelCount G P S:ℝ)≤((flagActualTests G P S).card:ℝ) →
    letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
    letI : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
    (FlagSupport G P S).DualConnected → (FlagSupport G P S).normalizedChi≤1 →
    (FlagSupport G P S).freeEdges.card≤8*flagSupportLabelCount G P S/R →
    ¬∃ A : BoundedMarkedAtlas (flagSupportLabelCount G P S) (flagTestLabels G P S).card (flagAtlasMarkLimit G P S R L),
      ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : ↑S=>flagLiftFaceTest G P f.1)

theorem flagNearSurfaceMarkedExcluded_of_code (M q0 R L : ℕ) (ε : ℝ)
    (h : FlagNearSurfaceCodeExcluded G P M q0 R L ε) :
    FlagNearSurfaceMarkedExcluded G P M q0 R L ε := by
  classical
  intro S hM hq hden hcon hχ hd T hV hF hLost hAux hRange
  letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
  letI : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
  letI : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
  letI : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
  letI : DecidableEq T.Index := Classical.decEq _
  letI : LinearOrder (Sigma T.Vertex) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  by_contra H
  have hChoose : ∀ (r : T.Index→Finset (Sigma T.Vertex)) (trees : T.Index→BlockTree (Sigma T.Vertex)),
      (∀ i,Represents (literalSheet _ T i) (r i) (trees i)) →
      ∃ marks : Finset (T.Index×Finset (Sigma T.Vertex)),
        (∀ p∈marks,p.2∈literalSheet _ T p.1 ∧ p.2.card=3) ∧
        (∀ i,LeavesHit (sheetMarks marks i) (trees i)) ∧ marks.card≤flagAtlasMarkLimit G P S R L := by
    intro r trees hr
    by_contra hn
    apply H
    refine ⟨r,trees,hr,?_⟩
    intro marks hm ha hl
    exact Nat.lt_of_not_ge (fun hle=>hn ⟨marks,ha,hl,hle⟩)
  let j := 8*flagSupportLabelCount G P S/R
  let Hdef := flagAtlasDefectBudget G P S R
  have hRdef : 1≤Hdef := by unfold Hdef flagAtlasDefectBudget; omega
  have hj : j≤Hdef := by unfold j Hdef flagAtlasDefectBudget; omega
  have hD : 126000*nearSurfaceRoleBound (flagSupportLabelCount G P S) Hdef≤flagAtlasMarkLimit G P S R L := by
    unfold flagAtlasMarkLimit Hdef
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hcode := flag_arbitrary_atlas_bounded_code_chooser G P S T hRdef j hj (by omega) hd
    hV hLost hAux hRange (flagAtlasMarkLimit G P S R L) hD hChoose
  exact h S hM hq hden hcon hχ hd hcode

#print axioms flagNearSurfaceMarkedExcluded_of_code
end
end RandomThresholds.Pruning

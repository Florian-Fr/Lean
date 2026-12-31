import RandomThresholds.PruningFlagRootFromCode
import RandomThresholds.TopologyFlagSmallBoundaryCode

namespace RandomThresholds.Pruning
open Finset TriComplex PlanarEnumeration
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
local instance smallBoundaryFlagFaces : Fintype (FlagQFace G P) := Fintype.ofFinite _
local instance smallBoundaryFlagEdges : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
variable [Nonempty (Fin n)] [Nonempty (OriginalEdge (FlagQK G P))]

def FlagSmallBoundaryCodeExcluded (M B : ℕ) : Prop :=
  ∀ S : Finset (FlagQFace G P), ∀ j H : ℕ,
    0<j → flagSupportLabelCount G P S≤M → B*(j+1)<flagSupportLabelCount G P S →
    ((flagActualTests G P S).card:ℤ)=3*(flagSupportLabelCount G P S:ℤ)-j-3+H →
    letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
    ¬∃ A : BoundedMarkedAtlas (flagSupportLabelCount G P S) (flagTestLabels G P S).card
      (126000*nearSurfaceRoleBound (flagSupportLabelCount G P S) (H+j+1)+2*j),
      ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : ↑S=>flagLiftFaceTest G P f.1)

theorem flagAmbientPureLabelBound_of_code (M B : ℕ)
    (hex : FlagSmallBoundaryCodeExcluded G P M B) :
    AmbientPureLabelBound (FlagQX G P) M B (FlagMinimumClean G P) := by
  classical
  intro S j hj hM hcon hχ hd hclean
  letI : Fintype S := Fintype.ofFinite _
  let A := S.toFinset
  have heq : (↑A : Set (FlagQFace G P))=S := Set.coe_toFinset _
  have hM' : flagSupportLabelCount G P A≤M := by
    unfold flagSupportLabelCount
    rw [heq,(FlagQX G P).supportLabels_card]
    exact hM
  have hcon' : (FlagSupport G P A).DualConnected := by
    unfold FlagSupport
    rw [heq]
    exact hcon
  have hχ' : (FlagSupport G P A).normalizedChi≤1 := by
    unfold FlagSupport
    rw [heq]
    exact hχ
  letI : Fintype (↑A : Set (FlagQFace G P)) := Fintype.ofFinite _
  letI : Fintype (FlagSupportEdge G P A) := Fintype.ofFinite _
  let prop : Set (FlagQFace G P)→Prop := fun Z =>
    letI : Fintype ((FlagQX G P).SupportEdge Z) := Fintype.ofFinite _
    ((FlagQX G P).supportComplex Z).freeEdges.card≤j
  have hd0 : prop S := by
    unfold prop
    convert hd using 1 ; congr; apply Subsingleton.elim
  have hd' : (FlagSupport G P A).freeEdges.card≤j := by
    have H : prop (↑A : Set (FlagQFace G P)) := heq.symm ▸ hd0
    unfold prop at H
    convert H using 1 ; congr; apply Subsingleton.elim
  have hq : flagSupportLabelCount G P A≤Nat.card (FlagSupport G P A).NormalVertex :=
    flag_support_label_le G P A
  have hdef := (FlagSupport G P A).flag_small_boundary_defect_identity j (flagSupportLabelCount G P A)
    (flag_support_pure_degree G P A)
  have hm := flagActualTests_count_ge_edges G P A
  have hn : 0≤((flagActualTests G P A).card:ℤ)-3*(flagSupportLabelCount G P A:ℤ)+j+3 := by
    omega
  let H := (((flagActualTests G P A).card:ℤ)-3*(flagSupportLabelCount G P A:ℤ)+j+3).toNat
  have hH : ((flagActualTests G P A).card:ℤ)=3*(flagSupportLabelCount G P A:ℤ)-j-3+H := by
    dsimp [H]
    rw [Int.toNat_of_nonneg hn]
    omega
  have hclean' : FlagMinimumCleanFinite G P A j := hclean
  have hcode := flag_small_boundary_marked_code G P A j H hcon' hχ' hd' hH hclean'
  have hbound : flagSupportLabelCount G P A≤B*(j+1) := by
    by_contra hbad
    exact hex A j H hj hM' (Nat.lt_of_not_ge hbad) hH hcode
  unfold flagSupportLabelCount at hbound
  rw [heq,(FlagQX G P).supportLabels_card] at hbound
  exact hbound

#print axioms flagAmbientPureLabelBound_of_code
end
end RandomThresholds.Pruning

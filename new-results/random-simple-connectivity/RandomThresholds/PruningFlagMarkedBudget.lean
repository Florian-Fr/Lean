import RandomThresholds.PruningFiniteFlagComponent
import RandomThresholds.TopologyFlagAtlasMarkBudget

/-! The distinct projected role count of the literal atlas is
exactly the number of quotient support labels, also after reindexing
the induced chart. Hence the protected mark budget is bounded by the
actual geometric overhead, not by the number of support vertices. -/
namespace RandomThresholds.Pruning
open Finset TriComplex AbstractSimplicialComplex
open RandomThresholds.PlanarEnumeration
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (U : Finset (Fin n))
local instance : Fintype (OriginalEdge (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalTriangle (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable {M : ℕ} (A : ActiveConfig (FinFlagX G P U) M)
variable (c : ActiveComponent (FinFlagX G P U) A)
variable [Nonempty (Fin U.card)]
variable (T : LiteralSphereAtlas (FinFlagAtlasTest G P U A c))
variable (hRange : T.labelRange _=↑(flagTestLabels G P (finFlagComponentFaces G P U A c)))
local instance : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
local instance : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
local instance : DecidableEq T.Index := Classical.decEq _

include hRange in
theorem finFlagLiteral_projected_distinct_roles :
    ((sheetVertices (literalSheet _ T)).image (literalProjectedLabel _ T (finFlagOriginalLabel P U))).card =
      ((FlagQX G P).supportLabels (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P))).card := by
  classical
  let S := finFlagComponentFaces G P U A c
  have h := flagLiteral_projected_distinct_roles G P S T hRange
  have he : (((sheetVertices (literalSheet _ T)).image
      (literalProjectedLabel _ T (finFlagOriginalLabel P U))).image (chartFinEmbedding U)) =
      (sheetVertices (literalSheet _ T)).image (literalProjectedLabel _ T P.classLabel) := by
    rw [image_image]
    apply image_congr
    intro p hp
    let a := literalLabel (FinFlagAtlasTest G P U A c) T p
    have ha : a∈T.labelRange _ := ⟨p.2,rfl⟩
    have hmem : a∈flagTestLabels G P S := by rw [hRange] at ha; exact ha
    exact finFlagOriginalLabel_spec P U a (finFlagTestLabel_class_mem G P U A c a hmem)
  have hcard := card_image_of_injective ((sheetVertices (literalSheet _ T)).image
    (literalProjectedLabel _ T (finFlagOriginalLabel P U))) (chartFinEmbedding U).injective
  rw [he] at hcard
  exact hcard.symm.trans h

include hRange in
theorem finFlagLiteral_markBudget (H : ℕ)
    (q : ℕ) (hq : q=((FlagQX G P).supportLabels (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P))).card)
    (hV : T.vertexCount _≤q+21200*nearSurfaceRoleBound q H)
    (hAux : T.auxCount _≤78000*nearSurfaceRoleBound q H)
    (hLost : Nat.card T.lost≤1800*nearSurfaceRoleBound q H) :
    QuotientClean.literalMarkedBudget _ T (finFlagOriginalLabel P U)≤126000*nearSurfaceRoleBound q H := by
  have h := finFlagLiteral_projected_distinct_roles G P U A c T hRange
  rw [← hq] at h
  unfold QuotientClean.literalMarkedBudget
  rw [h]
  omega

#print axioms finFlagLiteral_markBudget
end
end RandomThresholds.Pruning

namespace RandomThresholds.Pruning
open Finset TriComplex AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (U : Finset (Fin n))
local instance : Fintype (OriginalEdge (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalTriangle (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable {M : ℕ} (A : ActiveConfig (FinFlagX G P U) M)
variable (c : ActiveComponent (FinFlagX G P U) A)
local instance : Fintype (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P)) := Fintype.ofFinite _
local instance : Fintype (FlagSupportEdge G P (finFlagComponentFaces G P U A c)) := Fintype.ofFinite _

theorem finFlagComponent_free_count
    (hc : Nonempty ((ActiveY (FinFlagX G P U) A).normalize.ComponentF c)) :
    (FlagSupport G P (finFlagComponentFaces G P U A c)).freeEdges.card=
      (componentFreeEdges (FinFlagX G P U) A c).card := by
  let X := FinFlagX G P U
  let S := componentSupport X A c
  let Y := FlagQX G P
  let T := (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P))
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge S) := Fintype.ofFinite _
  letI : Fintype (X.SupportVertex S) := Fintype.ofFinite _
  letI : Fintype (Y.SupportVertex T) := Fintype.ofFinite _
  exact (SupportCellEquiv.freeEdges_card (finFlagComponentEquiv G P U A c)).symm.trans
    (componentSupport_free_count X A c hc)

theorem finFlagComponent_distinct_le_normalized
    (hc : Nonempty ((ActiveY (FinFlagX G P U) A).normalize.ComponentF c)) :
    ((FlagQX G P).supportLabels (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P))).card
      ≤componentVertices (FinFlagX G P U) A c := by
  have h := (FlagQX G P).supportLabels_le_normalized (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P))
  exact h.trans (finFlagComponent_counts G P U A c hc).1.le

theorem finFlagComponent_defectBounds
    (hc : Nonempty ((ActiveY (FinFlagX G P U) A).normalize.ComponentF c))
    (q H j : ℕ)
    (hq : q=((FlagQX G P).supportLabels (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P))).card)
    (hj : (componentFreeEdges (FinFlagX G P U) A c).card≤j)
    (ht : (flagActualTests G P (finFlagComponentFaces G P U A c)).card≤3*q+H) :
    (FlagSupport G P (finFlagComponentFaces G P U A c)).AtlasDefectBounds
      (flagMismatchSeams G P (finFlagComponentFaces G P U A c)) q (H+2*j+9) := by
  classical
  let S := finFlagComponentFaces G P U A c
  have hcount := finFlagComponent_counts G P U A c hc
  have hd := finFlagComponent_free_count G P U A c hc
  have hk := finFlagComponent_distinct_le_normalized G P U A c hc
  have hχ := (finFlagComponent_dual_chi G P U A c hc).2
  have hlow := component_flag_density_lower (FinFlagX G P U) A c hc
  have hj' : (FlagSupport G P S).freeEdges.card≤j := hd.trans_le hj
  have hne (e : FlagSupportEdge G P S) : 1≤(FlagSupport G P S).degree e := by
    obtain ⟨f,i,hi⟩ := (FlagQX G P).support_every_edge (↑S : Set (FlagQFace G P)) e
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,i,hi⟩⟩
  have hhi : Nat.card (FlagSupportEdge G P S)+Nat.card ((FlagSupport G P S).ExtraSeams (flagMismatchSeams G P S))≤3*q+H := by
    have hs := flag_seam_mismatch_charge G P S
    have hE := flagActualTests_count_ge_edges G P S
    change Nat.card (FlagSupportEdge G P S)≤(flagActualTests G P S).card at hE
    have ht' : (flagActualTests G P S).card≤3*q+H := ht
    omega
  have hh := (FlagSupport G P S).flag_margin_atlas_parameters (flagMismatchSeams G P S) q j H (j+3)
    hne (hq ▸ hk |>.trans hcount.1.ge) (hχ.trans (by decide)) hj' (by
      rw [hcount.1,hcount.2.1]; omega) hhi
  simpa [show H+(j+3)+j+6=H+2*j+9 by omega] using hh

#print axioms finFlagComponent_defectBounds
end
end RandomThresholds.Pruning

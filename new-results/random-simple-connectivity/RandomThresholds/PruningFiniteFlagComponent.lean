import RandomThresholds.PruningAmbientComponent
import RandomThresholds.PruningLiteralAtlasMargin
import RandomThresholds.ModelLiteralAtlases

/-! Literal ambient quotient support of an active component in its
finite order-preserving reindexed chart. The chosen original triangle
lifts project back to the exact reindexed chart triangles, and real
original cap triangles stay in this induced chart. -/
namespace RandomThresholds.Pruning
open Finset TriComplex AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (U : Finset (Fin n))
abbrev FinFlagK := chartFinComplex (FlagQK G P) U
abbrev FinFlagX := originalTriComplex (FinFlagK G P U)
local instance : Fintype (OriginalEdge (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalTriangle (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable {M : ℕ} (A : ActiveConfig (FinFlagX G P U) M)
variable (c : ActiveComponent (FinFlagX G P U) A)

def finFlagChartMap : (FinFlagX G P U).CellMap (FlagQX G P) where
  vertex := chartFinEmbedding U
  edge f := (chartFinEdgeMap (FlagQK G P) U f).1
  face f := (chartFinFaceMap (FlagQK G P) U f).1
  endpoint_comm e b := by cases b <;> rfl
  boundary_comm f i := by fin_cases i <;> rfl

theorem finFlagChartMap_face_inj : Function.Injective (finFlagChartMap G P U).face := by
  intro f g he
  exact (chartFinFaceEquiv (FlagQK G P) U).injective (Subtype.ext he)

theorem finFlagChartMap_edge_inj : Function.Injective (finFlagChartMap G P U).edge := by
  intro f g he
  exact (chartFinEdgeEquiv (FlagQK G P) U).injective (Subtype.ext he)

def finFlagComponentFaces : Finset (FlagQFace G P) :=
  (terminalFaceLabels (FinFlagX G P U) c).image (finFlagChartMap G P U).face

theorem finFlagComponentFaces_eq :
    (finFlagChartMap G P U).supportImage (componentSupport (FinFlagX G P U) A c)=
      (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P)) := by
  ext f
  exact mem_image.symm

def finFlagComponentFaceBack (f : ↑(finFlagComponentFaces G P U A c)) :
    OriginalTriangle (FinFlagK G P U) :=
  Classical.choose (mem_image.mp f.2)

theorem finFlagComponentFaceBack_spec (f : ↑(finFlagComponentFaces G P U A c)) :
    finFlagComponentFaceBack G P U A c f∈terminalFaceLabels (FinFlagX G P U) c ∧
    (finFlagChartMap G P U).face (finFlagComponentFaceBack G P U A c f)=f.1 :=
  Classical.choose_spec (mem_image.mp f.2)

theorem finFlagComponentFaceBack_surj (f : OriginalTriangle (FinFlagK G P U))
    (hf : f∈terminalFaceLabels (FinFlagX G P U) c) :
    ∃ a : ↑(finFlagComponentFaces G P U A c),finFlagComponentFaceBack G P U A c a=f := by
  let a : ↑(finFlagComponentFaces G P U A c) := ⟨(finFlagChartMap G P U).face f,mem_image.mpr ⟨f,hf,rfl⟩⟩
  exact ⟨a,finFlagChartMap_face_inj G P U (finFlagComponentFaceBack_spec G P U A c a).2⟩

noncomputable def finFlagComponentEquiv :
    (componentSupportComplex (FinFlagX G P U) A c).SupportCellEquiv
      (FlagSupport G P (finFlagComponentFaces G P U A c)) := by
  let X := FinFlagX G P U
  let Y := FlagQX G P
  let S := componentSupport X A c
  let g := finFlagChartMap G P U
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (g.supportImage S) := Fintype.ofFinite _
  have H (T : Set (FlagQFace G P)) (he : g.supportImage S=T) :
      (X.supportComplex S).SupportCellEquiv (Y.supportComplex T) := by
    subst T
    exact g.supportImageEquiv S (chartFinEmbedding U).injective
      (finFlagChartMap_edge_inj G P U) (finFlagChartMap_face_inj G P U)
  exact H _ (finFlagComponentFaces_eq G P U A c)

theorem finFlagComponent_counts
    (hc : Nonempty ((ActiveY (FinFlagX G P U) A).normalize.ComponentF c)) :
    Nat.card (FlagSupport G P (finFlagComponentFaces G P U A c)).NormalVertex=
      componentVertices (FinFlagX G P U) A c ∧
    Nat.card (FlagSupportEdge G P (finFlagComponentFaces G P U A c))=
      componentEdges (FinFlagX G P U) A c ∧
    (finFlagComponentFaces G P U A c).card=(terminalFaceLabels (FinFlagX G P U) c).card := by
  have h := componentSupport_counts (FinFlagX G P U) A c hc
  let g := finFlagComponentEquiv G P U A c
  exact ⟨(Nat.card_congr g.normalEquiv).symm.trans h.1,
    (Nat.card_congr g.edge).symm.trans h.2.1,
    card_image_of_injective _ (finFlagChartMap_face_inj G P U)⟩

theorem finFlagComponent_labels :
    (FlagQX G P).supportLabels (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P))⊆U := by
  intro v hv
  obtain ⟨e,b,rfl⟩ := (FlagQX G P).supportLabels_mem_iff _ _ |>.mp hv
  obtain ⟨f,hf,i,hi⟩ := e.2
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  rw [← hi]
  exact (chartFinFaceMap (FlagQK G P) U g).property i b

theorem finFlagComponent_dual_chi
    (hc : Nonempty ((ActiveY (FinFlagX G P U) A).normalize.ComponentF c)) :
    (FlagSupport G P (finFlagComponentFaces G P U A c)).DualConnected ∧
    (FlagSupport G P (finFlagComponentFaces G P U A c)).normalizedChi≤1 := by
  let g := finFlagComponentEquiv G P U A c
  exact ⟨g.dualConnected (componentSupport_dual _ A c hc),
    normalizedChi_equiv g ▸ componentSupport_chi_le_one _ A c hc⟩

variable [Nonempty (Fin U.card)]

def finFlagOriginalLabel (a : Fin n) : Fin U.card :=
  if h : P.classLabel a∈U then (chartFinVertexEquiv U).symm ⟨P.classLabel a,h⟩
  else Classical.choice inferInstance

theorem finFlagOriginalLabel_spec (a : Fin n) (ha : P.classLabel a∈U) :
    chartFinEmbedding U (finFlagOriginalLabel P U a)=P.classLabel a := by
  unfold finFlagOriginalLabel
  rw [dite_eq_left ha]
  exact congrArg Subtype.val ((chartFinVertexEquiv U).apply_symm_apply _)

theorem finFlagLiftFaceTest_mem (f : FlagQFace G P) : flagLiftFaceTest G P f∈G.cliqueComplex := by
  let L := flagFaceLift G P f
  obtain ⟨s,hs,ha,hb,hc⟩ := L.triangle
  exact (G.cliqueComplex.isRelLowerSet_faces hs).2 (by simp [flagLiftFaceTest,insert_subset_iff,ha,hb,hc,L]) (by simp [flagLiftFaceTest])

theorem finFlagComponent_face_project (f : ↑(finFlagComponentFaces G P U A c)) :
    (flagLiftFaceTest G P f.1).image (finFlagOriginalLabel P U)=
      originalTriangleTest (FinFlagK G P U) (finFlagComponentFaceBack G P U A c f) := by
  let g := finFlagComponentFaceBack G P U A c f
  have he := (finFlagComponentFaceBack_spec G P U A c f).2
  have he1 : P.classLabel (flagFaceLift G P f.1).a = chartFinEmbedding U g.val.1 :=
    (flagFaceLift G P f.1).aclass.trans (congrArg (fun x : FlagQFace G P => x.val.1) he).symm
  have he2 : P.classLabel (flagFaceLift G P f.1).b = chartFinEmbedding U g.val.2.1 :=
    (flagFaceLift G P f.1).bclass.trans (congrArg (fun x : FlagQFace G P => x.val.2.1) he).symm
  have he3 : P.classLabel (flagFaceLift G P f.1).c = chartFinEmbedding U g.val.2.2 :=
    (flagFaceLift G P f.1).cclass.trans (congrArg (fun x : FlagQFace G P => x.val.2.2) he).symm
  have ha : finFlagOriginalLabel P U (flagFaceLift G P f.1).a=g.val.1 :=
    (chartFinEmbedding U).injective ((finFlagOriginalLabel_spec P U _ (he1.symm ▸ (chartFinVertexEquiv U g.val.1).2)).trans he1)
  have hb : finFlagOriginalLabel P U (flagFaceLift G P f.1).b=g.val.2.1 :=
    (chartFinEmbedding U).injective ((finFlagOriginalLabel_spec P U _ (he2.symm ▸ (chartFinVertexEquiv U g.val.2.1).2)).trans he2)
  have hc : finFlagOriginalLabel P U (flagFaceLift G P f.1).c=g.val.2.2 :=
    (chartFinEmbedding U).injective ((finFlagOriginalLabel_spec P U _ (he3.symm ▸ (chartFinVertexEquiv U g.val.2.2).2)).trans he3)
  simp [flagLiftFaceTest,originalTriangleTest,ha,hb,hc,g]

theorem finFlagTestLabel_class_mem (a : Fin n)
    (ha : a∈flagTestLabels G P (finFlagComponentFaces G P U A c)) : P.classLabel a∈U := by
  obtain ⟨e,he,ha⟩ := mem_biUnion.mp ha
  obtain ⟨f,hf,he⟩ := mem_biUnion.mp he
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  let B := flagFaceLift G P ((finFlagChartMap G P U).face g)
  have h0 : P.classLabel B.a∈U := by rw [B.aclass]; exact (chartFinVertexEquiv U g.val.1).2
  have h1 : P.classLabel B.b∈U := by rw [B.bclass]; exact (chartFinVertexEquiv U g.val.2.1).2
  have h2 : P.classLabel B.c∈U := by rw [B.cclass]; exact (chartFinVertexEquiv U g.val.2.2).2
  change e∈({s(B.a,B.b),s(B.b,B.c),s(B.a,B.c)}:Finset (Sym2 (Fin n))) at he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> rw [Sym2.toFinset_mk_eq] at ha <;>
    simp only [mem_insert,mem_singleton] at ha <;> rcases ha with rfl|rfl <;> assumption

theorem finFlagComponent_cap_transfer
    (s : Finset (Fin n)) (hs : s∈G.cliqueComplex)
    (hsub : s⊆flagTestLabels G P (finFlagComponentFaces G P U A c)) :
    s.image (finFlagOriginalLabel P U)∈FinFlagK G P U := by
  change (s.image (finFlagOriginalLabel P U)).image (chartFinEmbedding U)∈FlagQK G P
  rw [image_image,show s.image (chartFinEmbedding U ∘ finFlagOriginalLabel P U)=s.image P.classLabel by
    apply image_congr
    intro v hv
    exact finFlagOriginalLabel_spec P U v (finFlagTestLabel_class_mem G P U A c v (hsub hv))]
  exact ⟨(G.cliqueComplex.isRelLowerSet_faces hs).1.image _,Or.inr ⟨s,hs,rfl⟩⟩

#print axioms finFlagComponent_cap_transfer
#print axioms finFlagComponent_counts
#print axioms finFlagComponent_face_project
end
end RandomThresholds.Pruning

namespace RandomThresholds.Pruning
open Finset TriComplex AbstractSimplicialComplex
open RandomThresholds.PlanarEnumeration
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (U : Finset (Fin n))
local instance : Fintype (OriginalEdge (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalTriangle (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable {M : ℕ} (A : ActiveConfig (FinFlagX G P U) M)
variable (c : ActiveComponent (FinFlagX G P U) A)
variable [Nonempty (Fin U.card)]
variable (L R q H : ℕ)
noncomputable local instance : Fintype (↑(finFlagComponentFaces G P U A c) : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance : Fintype (FlagSupportEdge G P (finFlagComponentFaces G P U A c)) := Fintype.ofFinite _

abbrev FinFlagAtlasTest :=
  fun f : ↑(finFlagComponentFaces G P U A c)=>flagLiftFaceTest G P f.1

def FlagComponentAtlasExcluded : Prop :=
  ∀ T : LiteralSphereAtlas (FinFlagAtlasTest G P U A c),
    T.vertexCount _≤q+21200*nearSurfaceRoleBound q H →
    T.faceCount _≤2*q+76000*nearSurfaceRoleBound q H →
    Nat.card T.lost≤1800*nearSurfaceRoleBound q H →
    T.auxCount _≤78000*nearSurfaceRoleBound q H →
    T.labelRange _=↑(flagTestLabels G P (finFlagComponentFaces G P U A c)) →
    letI : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
    letI : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
    letI : DecidableEq T.Index := Classical.decEq _
    letI : LinearOrder (Sigma T.Vertex) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    ∃ (r : T.Index→Finset (Sigma T.Vertex)) (trees : T.Index→BlockTree (Sigma T.Vertex)),
      (∀ i,Represents (literalSheet _ T i) (r i) (trees i)) ∧
      ∀ marks : Finset (T.Index×Finset (Sigma T.Vertex)),literalAux _ T⊆marks →
      (∀ p∈marks,p.2∈literalSheet _ T p.1 ∧ p.2.card=3) →
      (∀ i,LeavesHit (sheetMarks marks i) (trees i)) →
      QuotientClean.literalMarkedBudget _ T (finFlagOriginalLabel P U)+
        (terminalFaceLabels (FinFlagX G P U) c).card/(L+1)+
        componentVertices (FinFlagX G P U) A c/R < marks.card

theorem flagLocalComponentDisks_of_atlas_exclusion
    (hc : c∈activeComponents (FinFlagX G P U) A)
    (hR : 0<R)
    (hdef : (FlagSupport G P (finFlagComponentFaces G P U A c)).AtlasDefectBounds
      (flagMismatchSeams G P (finFlagComponentFaces G P U A c)) q H)
    (hex : FlagComponentAtlasExcluded G P U A c L R q H) :
    Nonempty (LocalComponentDisks (FinFlagX G P U) A L R c) := by
  classical
  let S := finFlagComponentFaces G P U A c
  have hnon := terminalFaceLabels_nonempty (FinFlagX G P U) A c
    ((activeComponents_mem (FinFlagX G P U) A c).mp hc).1
  have hdual := (finFlagComponent_dual_chi G P U A c hnon).1
  obtain ⟨T,hV,hF,hLost,hAux,hRange⟩ := flag_literal_atlas G P S q H hdual hdef
  have hcap (s : Finset (Fin n)) (hs : s∈G.cliqueComplex) (hsub : (↑s : Set (Fin n))⊆T.labelRange _) :
      s.image (finFlagOriginalLabel P U)∈FinFlagK G P U := by
    apply finFlagComponent_cap_transfer G P U A c s hs
    intro a ha
    change a∈(↑(flagTestLabels G P S):Set (Fin n)); rw [← hRange]; exact hsub ha
  exact QuotientClean.literalAtlas_localComponentDisks G (FinFlagAtlasTest G P U A c) T A c
    (finFlagOriginalLabel P U) (finFlagComponentFaceBack G P U A c)
    (finFlagComponent_face_project G P U A c)
    (fun a=>(finFlagComponentFaceBack_spec G P U A c a).1)
    (finFlagComponentFaceBack_surj G P U A c)
    (fun a=>finFlagLiftFaceTest_mem G P a.1) hcap L R hc hR (hex T hV hF hLost hAux hRange)

#print axioms flagLocalComponentDisks_of_atlas_exclusion
end
end RandomThresholds.Pruning

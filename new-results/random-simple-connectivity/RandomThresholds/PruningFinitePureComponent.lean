import RandomThresholds.PruningFiniteFlagComponent
import RandomThresholds.PruningPureRelabel
import RandomThresholds.PruningComponentMinimumMarks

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
local instance FinitePureComponentLocalInst1 : Fintype (OriginalEdge (FinFlagK G P U)) := Fintype.ofFinite _
local instance FinitePureComponentLocalInst2 : Fintype (OriginalTriangle (FinFlagK G P U)) := Fintype.ofFinite _
local instance FinitePureComponentLocalInst3 : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance FinitePureComponentLocalInst4 : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable (C : Finset (OriginalTriangle (FinFlagK G P U)))
def finFlagPureFaces : Finset (FlagQFace G P) :=
  (C).image (finFlagChartMap G P U).face

def finFlagPureFaceBack (f : ↑(finFlagPureFaces G P U C)) :
    OriginalTriangle (FinFlagK G P U) :=
  Classical.choose (mem_image.mp f.2)

theorem finFlagPureFaceBack_spec (f : ↑(finFlagPureFaces G P U C)) :
    finFlagPureFaceBack G P U C f∈C ∧
    (finFlagChartMap G P U).face (finFlagPureFaceBack G P U C f)=f.1 :=
  Classical.choose_spec (mem_image.mp f.2)

theorem finFlagPureFaceBack_surj (f : OriginalTriangle (FinFlagK G P U))
    (hf : f∈C) :
    ∃ a : ↑(finFlagPureFaces G P U C),finFlagPureFaceBack G P U C a=f := by
  let a : ↑(finFlagPureFaces G P U C) := ⟨(finFlagChartMap G P U).face f,mem_image.mpr ⟨f,hf,rfl⟩⟩
  exact ⟨a,finFlagChartMap_face_inj G P U (finFlagPureFaceBack_spec G P U C a).2⟩

theorem finFlagPure_labels :
    (FlagQX G P).supportLabels (↑(finFlagPureFaces G P U C) : Set (FlagQFace G P))⊆U := by
  intro v hv
  obtain ⟨e,b,rfl⟩ := (FlagQX G P).supportLabels_mem_iff _ _ |>.mp hv
  obtain ⟨f,hf,i,hi⟩ := e.2
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  rw [← hi]
  exact (chartFinFaceMap (FlagQK G P) U g).property i b

variable [Nonempty (Fin U.card)]

theorem finFlagPure_face_project (f : ↑(finFlagPureFaces G P U C)) :
    (flagLiftFaceTest G P f.1).image (finFlagOriginalLabel P U)=
      originalTriangleTest (FinFlagK G P U) (finFlagPureFaceBack G P U C f) := by
  let g := finFlagPureFaceBack G P U C f
  have he := (finFlagPureFaceBack_spec G P U C f).2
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

theorem finFlagPureTestLabel_class_mem (a : Fin n)
    (ha : a∈flagTestLabels G P (finFlagPureFaces G P U C)) : P.classLabel a∈U := by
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

theorem finFlagPure_cap_transfer
    (s : Finset (Fin n)) (hs : s∈G.cliqueComplex)
    (hsub : s⊆flagTestLabels G P (finFlagPureFaces G P U C)) :
    s.image (finFlagOriginalLabel P U)∈FinFlagK G P U := by
  change (s.image (finFlagOriginalLabel P U)).image (chartFinEmbedding U)∈FlagQK G P
  rw [image_image,show s.image (chartFinEmbedding U ∘ finFlagOriginalLabel P U)=s.image P.classLabel by
    apply image_congr
    intro v hv
    exact finFlagOriginalLabel_spec P U v (finFlagPureTestLabel_class_mem G P U C v (hsub hv))]
  exact ⟨(G.cliqueComplex.isRelLowerSet_faces hs).1.image _,Or.inr ⟨s,hs,rfl⟩⟩


#print axioms finFlagPure_cap_transfer
#print axioms finFlagPure_face_project
end
end RandomThresholds.Pruning

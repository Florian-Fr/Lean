import RandomThresholds.ModelLiteralAtlases
import RandomThresholds.PruningLiteralAtlasAdapter

/-! Actual LM trigon original-label and quotient-role projection.
Digon-only labels are intentionally not counted in this trigon atlas. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Finset Classical TriComplex AbstractSimplicialComplex

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n)) (S : Finset (LMTrigon Y P))
noncomputable local instance lmAtlasEdgeFinite : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance lmAtlasEdgeFintype : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance lmAtlasTrigonFintype : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance lmAtlasSFintype : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
noncomputable local instance lmAtlasSupportEdgeFintype : Fintype ((LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _
noncomputable local instance lmAtlasSupportVertexFintype : Fintype ((LMQ Y P).SupportVertex (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _

theorem lmTrigonTest_faceVertexSet (f : LMTrigon Y P) :
    lmTrigonTest Y P f=(LMX Y).faceVertexSet f.val := by
  classical
  ext v
  simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro hv
    change v∈({f.val.val.1,f.val.val.2.1,f.val.val.2.2} : Finset (Fin n)) at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [LMX,actualLMTriComplex,originalTriComplex,originalBoundary,originalEndpoint,
      TriComplex.corner,TriComplex.start,lmTrigonTest,originalTriangleTest]

theorem lmTrigonTest_project (f : LMTrigon Y P) :
    (lmTrigonTest Y P f).image P.classLabel=(LMQ Y P).faceVertexSet f := by
  classical
  rw [lmTrigonTest_faceVertexSet]
  ext u
  simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,(LMX Y).trigon_start P.classLabel f j⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(LMX Y).corner f.val j,⟨j,rfl⟩,((LMX Y).trigon_start P.classLabel f j).symm⟩

theorem lmTrigonLabels_projected :
    (lmTrigonLabels Y P S).image P.classLabel=(LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P)) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    have H : P.classLabel v∈(LMQ Y P).faceVertexSet f := by
      rw [← lmTrigonTest_project Y P f]
      exact mem_image.mpr ⟨v,hv,rfl⟩
    simp only [faceVertexSet,mem_image,mem_univ,true_and] at H
    obtain ⟨j,hj⟩ := H
    apply ((LMQ Y P).supportLabels_mem_iff _ _).mpr
    let e : (LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P)) :=
      ⟨((LMQ Y P).boundary f j).1,⟨f,hf,j,rfl⟩⟩
    exact ⟨e,((LMQ Y P).boundary f j).2,hj⟩
  · intro hu
    obtain ⟨e,b,rfl⟩ := ((LMQ Y P).supportLabels_mem_iff _ _).mp hu
    obtain ⟨f,i,hi⟩ := (LMQ Y P).support_every_edge (↑S : Set (LMTrigon Y P)) e
    have he : ((LMQ Y P).boundary f.val i).1=e.val := congrArg Subtype.val hi
    have ⟨j,hj⟩ := (LMQ Y P).endpoint_incident_is_corner e.val b f.val ⟨i,he⟩
    have H : (LMQ Y P).endpoint e.val b∈(LMQ Y P).faceVertexSet f.val := by
      simp only [faceVertexSet,mem_image,mem_univ,true_and]
      exact ⟨j,hj⟩
    rw [← lmTrigonTest_project Y P f.val] at H
    obtain ⟨v,hv,hproj⟩ := mem_image.mp H
    exact mem_image.mpr ⟨v,mem_biUnion.mpr ⟨lmTrigonTest Y P f.val,mem_image.mpr ⟨f.val,f.property,rfl⟩,hv⟩,hproj⟩

end RandomThresholds

import RandomThresholds.GlobalMergerAllocation
import RandomThresholds.TopologySingularAtlas
import RandomThresholds.TopologySeamCoherence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds.TriComplex
variable {V E F A B : Type} (X : TriComplex V E F) [Fintype F] [DecidableEq B]
variable (L : X.ActualSideLabels A B) (Q : Set E)
variable (he : ∀ e : E,∃ f i,(X.boundary f i).1=e)
variable (hc : L.SeamCoherent Q)

/-- The retained original label on each normalized seam face is exactly
its original side-corner label, even after splitting singular vertex links. -/
theorem normalizedActualLabel_face_corner (f : F) (i : Fin 3) :
    L.normalizedActualLabel Q he hc ((X.seamCut Q).normalize.corner f i)=
      L.endpoint (L.representative f i) (X.boundary f i).2 := by
  change L.endpoint (L.seamActualRep Q he (X.seamSide Q f i)) (X.boundary f i).2=_
  rw [L.seamActualRep_side Q he hc]

theorem normalizedActualLabel_face_set (f : F) :
    ((X.seamCut Q).normalize.faceVertexSet f).image (L.normalizedActualLabel Q he hc)=
      (univ : Finset (Fin 3)).image (fun i => L.endpoint (L.representative f i) (X.boundary f i).2) := by
  unfold faceVertexSet
  rw [image_image]
  apply image_congr
  intro i _
  exact X.normalizedActualLabel_face_corner L Q he hc f i

/-- Exactly the original used face labels occur in a pure normalized
seam support. No extra artificial original labels enter its atlas. -/
theorem normalizedActualLabel_range [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (test : F→Finset B)
    (hTest : ∀ f,((X.seamCut Q).normalize.faceVertexSet f).image (L.normalizedActualLabel Q he hc)=test f) :
    Set.range (L.normalizedActualLabel Q he hc)={b | ∃ f,b∈test f} := by
  let Z := X.seamCut Q
  let lab := L.normalizedActualLabel Q he hc
  ext b
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨d,rfl⟩ := Quotient.exists_rep v
    obtain ⟨f,i,hi⟩ := X.generalSeam_every_edge Q he d.1
    have hEq : ∃ j : Fin 3,Z.normalize.corner f j=Quotient.mk Z.linkSetoid d := by
      by_cases h : d.2=(Z.boundary f i).2
      · exact ⟨i,congrArg (Quotient.mk Z.linkSetoid) (Prod.ext hi h.symm)⟩
      · have h' : d.2=!(Z.boundary f i).2 := by
          cases h1 : d.2 <;> cases h2 : (Z.boundary f i).2 <;> simp_all
        have H : (Z.boundary f i).rev=d := Prod.ext hi h'.symm
        have Hn : Z.normalize.finish (Z.normalize.boundary f i)=Quotient.mk Z.linkSetoid d :=
          congrArg (Quotient.mk Z.linkSetoid) H
        exact ⟨i+1,(Z.normalize.finish_boundary_cycle f i).symm.trans Hn⟩
    obtain ⟨j,hj⟩ := hEq
    refine ⟨f,?_⟩
    rw [← hTest]
    exact mem_image.mpr ⟨Z.normalize.corner f j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,congrArg lab hj⟩
  · rintro ⟨f,hf⟩
    rw [← hTest] at hf
    obtain ⟨v,_,rfl⟩ := mem_image.mp hf
    exact ⟨v,rfl⟩

end RandomThresholds.TriComplex

namespace RandomThresholds
open TriComplex AbstractSimplicialComplex
variable {n : ℕ}

section LM
variable (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n)) (S : Finset (LMTrigon Y P))
noncomputable local instance actualSeamLabelsLocal1 : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance actualSeamLabelsLocal2 : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance actualSeamLabelsLocal3 : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance actualSeamLabelsLocal4 : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
noncomputable local instance actualSeamLabelsLocal5 : Fintype ((LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _
noncomputable local instance actualSeamLabelsLocal6 : Fintype ((LMQ Y P).SupportVertex (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _
abbrev LMSupport := (LMQ Y P).supportComplex (↑S : Set (LMTrigon Y P))
abbrev LMSeams := (LMX Y).faithfulMismatchSeams P.classLabel (↑S : Set (LMTrigon Y P))
abbrev LMSideLabels := (LMX Y).faithfulSupportActualSideLabels P.classLabel (↑S : Set (LMTrigon Y P))
abbrev LMSeamLab :=
  (LMSideLabels Y P S).normalizedActualLabel (LMSeams Y P S)
    ((LMQ Y P).support_every_edge _) ((LMX Y).faithfulMismatchSeams_coherent P.classLabel _)

theorem lm_seam_face_test (f : (↑S : Set (LMTrigon Y P))) :
    (((LMSupport Y P S).seamCut (LMSeams Y P S)).normalize.faceVertexSet f).image
      (LMSeamLab Y P S)=lmTrigonTest Y P f.val := by
  rw [(LMSupport Y P S).normalizedActualLabel_face_set (LMSideLabels Y P S) (LMSeams Y P S)
    ((LMQ Y P).support_every_edge _) ((LMX Y).faithfulMismatchSeams_coherent P.classLabel _) f]
  have H (i : Fin 3) :
      (LMSideLabels Y P S).endpoint ((LMSideLabels Y P S).representative f i) ((LMSupport Y P S).boundary f i).2 =
      (LMX Y).start ((LMX Y).boundary f.val.val i) :=
    (LMX Y).crossingActualEndpoint_start P.classLabel _ ((LMX Y).trigon_cross P.classLabel f.val i)
  ext v
  simp only [mem_image,mem_univ,true_and,H,lmTrigonTest,originalTriangleTest,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem lm_crossing_endpoint_pair (a : (LMX Y).CrossEdge P.classLabel) :
    s((LMX Y).crossingActualEndpoint P.classLabel a false,(LMX Y).crossingActualEndpoint P.classLabel a true)=
      originalEdgeTest _ a.val := by
  by_cases h : P.classLabel ((LMX Y).endpoint a.val false)<P.classLabel ((LMX Y).endpoint a.val true)
  · change P.classLabel a.val.val.1<P.classLabel a.val.val.2 at h
    simp [TriComplex.crossingActualEndpoint,h,originalEdgeTest,actualLMTriComplex,originalTriComplex,originalEndpoint]
  · change ¬ P.classLabel a.val.val.1<P.classLabel a.val.val.2 at h
    simp [TriComplex.crossingActualEndpoint,h,originalEdgeTest,actualLMTriComplex,originalTriComplex,originalEndpoint]
    exact Or.inr rfl

theorem lm_crossing_simple (a b : (LMX Y).CrossEdge P.classLabel)
    (h : ((LMX Y).crossingActualEndpoint P.classLabel a false=(LMX Y).crossingActualEndpoint P.classLabel b false ∧
      (LMX Y).crossingActualEndpoint P.classLabel a true=(LMX Y).crossingActualEndpoint P.classLabel b true) ∨
      ((LMX Y).crossingActualEndpoint P.classLabel a false=(LMX Y).crossingActualEndpoint P.classLabel b true ∧
      (LMX Y).crossingActualEndpoint P.classLabel a true=(LMX Y).crossingActualEndpoint P.classLabel b false)) :
    a=b := by
  apply Subtype.ext
  apply originalEdgeTest_injective
  rw [← lm_crossing_endpoint_pair Y P a,← lm_crossing_endpoint_pair Y P b]
  exact Sym2.eq_iff.mpr h

theorem lm_seam_nonboundary_simple (a b : (LMSupport Y P S).SeamSplitEdge (LMSeams Y P S))
    (ha : ((LMSupport Y P S).seamCut (LMSeams Y P S)).degree a≠1)
    (hb : ((LMSupport Y P S).seamCut (LMSeams Y P S)).degree b≠1)
    (hpar : ((LMSupport Y P S).seamCut (LMSeams Y P S)).normalize.ParallelEndpoints a b) :
    a=b := by
  by_contra hn
  obtain ⟨u,v,rfl,rfl⟩ := (LMX Y).faithful_parallel_edges_are_cut P.classLabel
    (↑S : Set (LMTrigon Y P)) (LMSeams Y P S)
    ((LMX Y).faithfulMismatchSeams_coherent P.classLabel _) (lm_crossing_simple Y P) a b hn hpar
  exact ha ((LMSupport Y P S).seamCut_copy_degree (LMSeams Y P S) u)

end LM
end RandomThresholds

import RandomThresholds.ActualFlagRoleCharge
import RandomThresholds.ActualLMRoleBudget
import RandomThresholds.MergerNodeLedger
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

/-- Every quotient support class contains at least one actual original
label used by the selected flag test family. -/
theorem flag_tests_child_touch {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (S : Finset (FlagQFace G P)) (A : Finset (Fin n))
    (hA : A∈P.blocksUsed ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P)))) :
    ∃ v∈A,v∈flagTestLabels G P S := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hA
  obtain ⟨e,b,rfl⟩ := ((FlagQX G P).supportLabels_mem_iff _ _).mp hw
  obtain ⟨t,ht,hproj⟩ := mem_image.mp (flagActualTests_quotient_edges_covered G P S e)
  have hx : (FlagQX G P).endpoint e.val b∈Sym2.map P.classLabel t := by
    rw [hproj]
    cases b <;> simp [originalEdgeTest,originalTriComplex,originalEndpoint]
  obtain ⟨v,hv,he⟩ := Sym2.mem_map.mp hx
  refine ⟨v,?_,mem_biUnion.mpr ⟨t,ht,Sym2.mem_toFinset.mpr hv⟩⟩
  rw [← he]
  exact (P.block_unique (P.block_mem v) (P.classLabel_mem v)).symm ▸ P.mem_block v

/-- Each actual LM trigon support class has an original trigon label, and
therefore remains touched when extra genuine digon tests are retained. -/
theorem lm_tests_child_touch {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P)) (A : Finset (Fin n))
    (hA : A∈P.blocksUsed ((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P)))) :
    ∃ v∈A,v∈(lmActualTests Y P S D).biUnion id := by
  let X := LMX Y
  let Q := LMQ Y P
  letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
  letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hA
  obtain ⟨e,b,rfl⟩ := (Q.supportLabels_mem_iff _ _).mp hw
  obtain ⟨f,i,hi⟩ := Q.support_every_edge (↑S : Set (LMTrigon Y P)) e
  have he : (Q.boundary f.val i).1=e.val := congrArg Subtype.val hi
  let d := X.boundary f.val.val i
  have hc := X.trigon_cross P.classLabel f.val i
  have h : ∃ j : Fin 3, P.classLabel (X.start (X.boundary f.val.val j))=Q.endpoint e.val b := by
    rw [← he]
    by_cases hb : b=(Q.boundary f.val i).2
    · exact ⟨i,hb.symm ▸ (X.trigon_start P.classLabel f.val i).symm⟩
    · have hb' : b=!(Q.boundary f.val i).2 := by
        cases h : (Q.boundary f.val i).2 <;> cases b <;> simp_all
      rw [hb']
      exact ⟨i+1,(congrArg P.classLabel (X.cyclic f.val.val i).symm).trans
        (X.trigon_finish P.classLabel f.val i).symm⟩
  obtain ⟨j,hj⟩ := h
  let v := X.start (X.boundary f.val.val j)
  have hv : v∈lmTrigonTest Y P f.val := by
    fin_cases j <;> simp [v,X,actualLMTriComplex,originalTriComplex,originalBoundary,originalEndpoint,TriComplex.start,lmTrigonTest,originalTriangleTest]
  refine ⟨v,?_,mem_biUnion.mpr ⟨lmTrigonTest Y P f.val,mem_union_left _
    (mem_image.mpr ⟨f.val,f.property,rfl⟩),hv⟩⟩
  rw [← hj]
  exact (P.block_unique (P.block_mem v) (P.classLabel_mem v)).symm ▸ P.mem_block v

end RandomThresholds

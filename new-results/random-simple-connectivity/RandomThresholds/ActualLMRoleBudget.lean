import RandomThresholds.ActualDigonRoleCharge
import RandomThresholds.TopologySeamCoherence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
noncomputable local instance actualLMRoleBudgetLocal1 : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance actualLMRoleBudgetLocal2 : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance actualLMRoleBudgetLocal3 : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance actualLMRoleBudgetLocal4 : Fintype (LMDigon Y P) := Fintype.ofFinite _

/-- Actual original trigon corners are among the selected crossing-role labels. -/
theorem lmTrigonTest_roleLabels (S : Finset (LMTrigon Y P)) (f : LMTrigon Y P)
    (hf : f∈S) (v : Fin n) (hv : v∈lmTrigonTest Y P f) :
    v∈(LMX Y).roleLabels P.classLabel (lmSupportFoldedEdges Y P S) := by
  have H : ∃ i : Fin 3, (LMX Y).start ((LMX Y).boundary f.val i)=v := by
    simp only [lmTrigonTest,originalTriangleTest,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨i,rfl⟩ := H
  let X := LMX Y
  let u := X.crossOfDart P.classLabel (X.boundary f.val i) (X.trigon_cross P.classLabel f i)
  have hu : X.foldEdge P.classLabel u∈lmSupportFoldedEdges Y P S :=
    ⟨((LMQ Y P).supportComplex (↑S : Set (LMTrigon Y P))).boundary ⟨f,hf⟩ i |>.1,rfl⟩
  exact ⟨(⟨u,hu⟩,(X.foldDart P.classLabel (X.boundary f.val i) (X.trigon_cross P.classLabel f i)).2),
    X.crossEndpoint_foldDart P.classLabel _ (X.trigon_cross P.classLabel f i)⟩

/-- Exact used original-test label charge for the faithful LM quotient.
The actual test set has card f+h, and the number W of all actual labels
used by those tests is at most k+h, where k is the normalized support
vertex count. No representative choices are allowed to bypass digon
test costs. -/
theorem lm_actual_role_budget (S : Finset (LMTrigon Y P)) :
    ∃ D : Finset (LMDigon Y P),
      ((lmActualTests Y P S D).biUnion id).card ≤
        Nat.card ((LMQ Y P).supportComplex (↑S : Set (LMTrigon Y P))).NormalVertex+D.card ∧
      (lmActualTests Y P S D).card=S.card+D.card ∧
      Y∈testEvent (lmActualTests Y P S D) ∧
      (∀ t∈lmActualTests Y P S D,t.card=3) ∧
      (let F := P.blocksUsed ((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P)))
       ∀ t∈lmActualTests Y P S D,t⊆mergeUnion F ∧ ∀ A∈F,¬t⊆A) ∧
      Nat.card (((LMQ Y P).supportComplex (↑S : Set (LMTrigon Y P))).ExtraSeams
        ((LMX Y).faithfulMismatchSeams P.classLabel (↑S : Set (LMTrigon Y P))))≤D.card := by
  obtain ⟨D,hD,hcount,hcard,hreal,hvalid,hloc,κ,a,ha,hRan,hfaithful⟩ :=
    lm_actual_selected_digon_forest Y P S
  let X := LMX Y
  let E := lmSupportFoldedEdges Y P S
  have hD' (g : LMDigon Y P) (hg : g∈D) : g∈X.testsAbove P.classLabel E := by
    obtain ⟨e,he⟩ := hD g hg
    exact ⟨e,he.symm⟩
  have ha' (i : κ) : (a i).val∈D := by
    have h : (a i).val∈Set.range (fun i => (a i).val) := ⟨i,rfl⟩
    rw [hRan] at h
    exact h
  have hW := X.original_role_charge P.classLabel (↑S : Set (LMTrigon Y P)) D hD' a ha' hfaithful
  let W := (lmActualTests Y P S D).biUnion id
  have hsub : ∀ v∈W,v∈X.roleLabels P.classLabel E := by
    intro v hv
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
      exact lmTrigonTest_roleLabels Y P S f hf v hv
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      have H : ∃ i : Fin 3, X.start (X.boundary g.val i)=v := by
        have hv' : v∈lmDigonTest Y P g := hv
        simp only [lmDigonTest,originalTriangleTest,mem_insert,mem_singleton] at hv'
        rcases hv' with rfl|rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
      obtain ⟨i,rfl⟩ := H
      exact X.selected_digon_corner_mem_roleLabels P.classLabel E ⟨g,hD' g hg⟩ i
  have hle : W.card≤Nat.card (X.roleLabels P.classLabel E) := by
    let j : W → X.roleLabels P.classLabel E := fun v => ⟨v.val,hsub v.val v.property⟩
    have hj := Nat.card_le_card_of_injective j (fun u v h => Subtype.ext (congrArg (fun z : X.roleLabels P.classLabel E => z.val) h))
    simpa [Nat.card_eq_fintype_card] using hj
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite _
  let A := X.rolesAbove P.classLabel E
  have hrep (f : (↑S : Set (LMTrigon Y P))) (i : Fin 3) :
      (X.faithfulSupportActualSideLabels P.classLabel (↑S : Set (LMTrigon Y P))).representative f i∈A := by
    change X.foldEdge P.classLabel (X.crossOfDart P.classLabel (X.boundary f.val.val i)
      (X.trigon_cross P.classLabel f.val i)) ∈ E
    exact ⟨((LMQ Y P).supportComplex (↑S : Set (LMTrigon Y P))).boundary f i |>.1,rfl⟩
  have hm := X.faithful_support_mismatch_charge P.classLabel (↑S : Set (LMTrigon Y P))
    A (X.testsAbove P.classLabel E) (X.testsAbove_endpoints P.classLabel E) a hfaithful hrep
  have hκ : Nat.card κ=D.card := by
    have hU : (univ.image (fun i : κ => (a i).val))=D := by
      ext t
      simp only [mem_image,mem_univ,true_and]
      change t∈Set.range (fun i=> (a i).val) ↔ t∈(↑D : Set _)
      rw [hRan]
    rw [←hU,card_image_of_injective _ (show Function.Injective (fun i => (a i).val) from Subtype.val_injective.comp ha),card_univ,Nat.card_eq_fintype_card]
  exact ⟨D,hle.trans hW,hcard,hreal,hvalid,hloc,hm.trans_eq hκ⟩

end RandomThresholds

import RandomThresholds.MergerLedger
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
noncomputable local instance : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance : Fintype (LMDigon Y P) := Fintype.ofFinite _

/-- Genuine selected quotient-edge identities of a trigon support. -/
def lmSupportFoldedEdges (S : Finset (LMTrigon Y P)) : Set (LMEdge Y P) :=
  Set.range (fun e : (LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P)) => e.val)

/-- Actual genuine digon forest across all used quotient edge classes.
The selected tests are distinct original triangles, localized to the
selected classes and valid in the actual sample. The graph of actual
crossing roles is preserved, so all trigon lifts can be compared without
identifying any unrelated original crossing edges. -/
theorem lm_actual_selected_digon_forest (S : Finset (LMTrigon Y P)) :
    ∃ (D : Finset (LMDigon Y P)),
      (∀ g∈D, ∃ e : (LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P)),
        (LMX Y).foldEdge P.classLabel ((LMX Y).digonTestFirst P.classLabel g)=e.val) ∧
      D.card + Nat.card (lmSupportFoldedEdges Y P S) =
        Nat.card ((LMX Y).rolesAbove P.classLabel (lmSupportFoldedEdges Y P S)) ∧
      (lmActualTests Y P S D).card=S.card+D.card ∧
      Y∈testEvent (lmActualTests Y P S D) ∧
      (∀ t∈lmActualTests Y P S D,t.card=3) ∧
      (let F := P.blocksUsed ((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P)))
       ∀ t∈lmActualTests Y P S D,t⊆mergeUnion F ∧ ∀ A∈F,¬t⊆A) ∧
      (let E := lmSupportFoldedEdges Y P S
       ∃ (κ : Type) (a : κ → (LMX Y).testsAbove P.classLabel E),
         Function.Injective a ∧ Set.range (fun i => (a i).val)=(↑D : Set (LMDigon Y P)) ∧
         ∀ v w : (LMX Y).rolesAbove P.classLabel E,
           (((LMX Y).relevantDigonTestGraph P.classLabel ((LMX Y).rolesAbove P.classLabel E)
             ((LMX Y).testsAbove P.classLabel E) ((LMX Y).testsAbove_endpoints P.classLabel E)).graphSelect a).graphSetoid.r v w ↔
             (LMX Y).foldEdge P.classLabel v.val = (LMX Y).foldEdge P.classLabel w.val) := by
  let E := lmSupportFoldedEdges Y P S
  obtain ⟨κ,a,ha,hfaithful,hcount⟩ :=
    (LMX Y).selected_folded_class_test_forest P.classLabel E
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite _
  let D := univ.image (fun i => (a i).val)
  have hD (g : LMDigon Y P) (hg : g∈D) :
      ∃ e : (LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P)),
        (LMX Y).foldEdge P.classLabel ((LMX Y).digonTestFirst P.classLabel g)=e.val := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    have h : (LMX Y).foldEdge P.classLabel ((LMX Y).digonTestFirst P.classLabel (a i).val)∈E :=
      (a i).property
    obtain ⟨e,he⟩ := h
    exact ⟨e,he.symm⟩
  have hcard : D.card=Nat.card κ := by
    rw [show D=univ.image (fun i => (a i).val) from rfl,
      card_image_of_injective _ (show Function.Injective (fun i => (a i).val) from Subtype.val_injective.comp ha),card_univ,Nat.card_eq_fintype_card]
  refine ⟨D,hD,by rw [hcard]; exact hcount,lmActualTests_card Y P S D,
    lmActualTests_realized Y P S D,lmActualTests_valid Y P S D,
    lmActualTests_local_crossing Y P S D hD,κ,a,ha,?_,hfaithful⟩
  ext g
  simp [D]

end RandomThresholds

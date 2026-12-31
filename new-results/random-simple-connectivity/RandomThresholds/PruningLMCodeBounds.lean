import RandomThresholds.PruningActualRootMetrics
import RandomThresholds.LMRelativeMarginCode

namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
local instance lmCodeEdgeFinite : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
local instance lmCodeEdgeFintype : Fintype (LMEdge Y P) := Fintype.ofFinite _
local instance lmCodeTrigFintype : Fintype (LMTrigon Y P) := Fintype.ofFinite _
local instance lmCodeDigFintype : Fintype (LMDigon Y P) := Fintype.ofFinite _
variable [Nonempty (Fin n)] [Nonempty (LMEdge Y P)]

def LMSmallBoundaryCodeExcluded (M B : ℕ) : Prop :=
  ∀ S : Finset (LMTrigon Y P), ∀ j : ℕ,
    let q := (lmRelativeClasses Y P S).card
    0<j → q≤M → B*(j+1)<q →
    ∀ D : Finset (LMDigon Y P),
      let U := lmActualTests Y P S D
      let W := lmRelativeLabels Y P S D
      let H := ((U.card:ℤ)-2*q+j+2).toNat
      let R := 3*H+j+1
      let A := 200000*(R+1+nearSurfaceRoleBound q R)
      ¬∃ (a : BoundedOrdinaryAtlas q W.card A) (l : Fin W.card→Fin n),
        Y∈testEvent U ∧ (∀ t∈U,t.card=3) ∧
        (U.card:ℤ)=2*q-j-2+H ∧ q≤W.card ∧ W.card≤q+H ∧
        W.image P.classLabel=lmRelativeClasses Y P S ∧
        univ.image l=W ∧ boundedOrdinaryTriangles a l=U ∧
        (∀ t∈U,t⊆mergeUnion (P.blocksUsed (lmRelativeClasses Y P S)) ∧
          ∀ A∈P.blocksUsed (lmRelativeClasses Y P S),¬t⊆A)

def LMNearSurfaceCodeExcluded (M q0 R : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (LMTrigon Y P),
    let q := (lmRelativeClasses Y P S).card
    q≤M → q0<q →
    ∀ D : Finset (LMDigon Y P),
      let U := lmActualTests Y P S D
      let W := lmRelativeLabels Y P S D
      let j := 9*q/R
      let J := j+2
      let H := ((U.card:ℤ)-2*q+J).toNat
      let R' := 3*(H+J)+j+6
      let A := 200000*(R'+1+nearSurfaceRoleBound q R')
      (2-ε)*(q:ℝ)≤(U.card:ℝ) →
      ¬∃ (a : BoundedOrdinaryAtlas q W.card A) (l : Fin W.card→Fin n),
        Y∈testEvent U ∧ (∀ t∈U,t.card=3) ∧
        (U.card:ℤ)=2*q-J+H ∧ q≤W.card ∧ W.card≤q+H ∧
        W.image P.classLabel=lmRelativeClasses Y P S ∧
        univ.image l=W ∧ boundedOrdinaryTriangles a l=U ∧
        (∀ t∈U,t⊆mergeUnion (P.blocksUsed (lmRelativeClasses Y P S)) ∧
          ∀ A∈P.blocksUsed (lmRelativeClasses Y P S),¬t⊆A)

theorem lmAmbientPureLabelBound_of_code (M B : ℕ)
    (hex : LMSmallBoundaryCodeExcluded Y P M B) :
    AmbientPureLabelBound (LMQ Y P) M B (fun _ _=>True) := by
  classical
  intro S j hj hM hcon hχ hd _
  letI : Fintype S := Fintype.ofFinite _
  let A := S.toFinset
  have heq : (↑A : Set (LMTrigon Y P))=S := Set.coe_toFinset _
  have hM' : (lmRelativeClasses Y P A).card≤M := by
    unfold lmRelativeClasses
    rw [heq,(LMQ Y P).supportLabels_card]
    exact hM
  have hcon' : (LMSupport Y P A).DualConnected := by
    unfold LMSupport
    rw [heq]
    exact hcon
  have hχ' : (LMSupport Y P A).normalizedChi≤1 := by
    unfold LMSupport
    rw [heq]
    exact hχ
  letI : Fintype (↑A : Set (LMTrigon Y P)) := Fintype.ofFinite _
  letI : Fintype ((LMQ Y P).SupportEdge (↑A : Set (LMTrigon Y P))) := Fintype.ofFinite _
  let prop : Set (LMTrigon Y P)→Prop := fun Z =>
    letI : Fintype ((LMQ Y P).SupportEdge Z) := Fintype.ofFinite _
    ((LMQ Y P).supportComplex Z).freeEdges.card≤j
  have hd0 : prop S := by
    unfold prop
    convert hd using 1; congr; apply Subsingleton.elim
  have hd' : (LMSupport Y P A).freeEdges.card≤j := by
    have H : prop (↑A : Set (LMTrigon Y P)) := heq.symm ▸ hd0
    unfold prop at H
    convert H using 1; congr; apply Subsingleton.elim
  have hbound : (lmRelativeClasses Y P A).card≤ B*(j+1) := by
    by_contra hn
    obtain ⟨D,hcode⟩ := lm_relative_small_code_crossing Y P A j hcon' hχ' hd'
    exact hex A j hj hM' (Nat.lt_of_not_ge hn) D hcode
  unfold lmRelativeClasses at hbound
  rw [heq,(LMQ Y P).supportLabels_card] at hbound
  exact hbound

theorem lmNearSurfaceLabelExcluded_of_code (M q0 R : ℕ) (ε : ℝ)
    (hex : LMNearSurfaceCodeExcluded Y P M q0 R ε) :
    LMNearSurfaceLabelExcluded (LMQ Y P) M q0 R ε := by
  classical
  intro S hM hcon hχ hq hden hd
  letI : Fintype S := Fintype.ofFinite _
  let A := S.toFinset
  have heq : (↑A : Set (LMTrigon Y P))=S := Set.coe_toFinset _
  let q := (lmRelativeClasses Y P A).card
  let j := 9*q/R
  have hM' : q≤M := by unfold q lmRelativeClasses; rwa [heq]
  have hq' : q0<q := by unfold q lmRelativeClasses; rwa [heq]
  have hcon' : (LMSupport Y P A).DualConnected := by unfold LMSupport; rwa [heq]
  have hχ' : (LMSupport Y P A).normalizedChi≤1 := by unfold LMSupport; rwa [heq]
  letI : Fintype (↑A : Set (LMTrigon Y P)) := Fintype.ofFinite _
  letI : Fintype ((LMQ Y P).SupportEdge (↑A : Set (LMTrigon Y P))) := Fintype.ofFinite _
  let prop : Set (LMTrigon Y P)→Prop := fun Z =>
    letI : Fintype ((LMQ Y P).SupportEdge Z) := Fintype.ofFinite _
    ((LMQ Y P).supportComplex Z).freeEdges.card≤9*((LMQ Y P).supportLabels Z).card/R
  have hd0 : prop S := by
    unfold prop
    convert hd using 1; congr; apply Subsingleton.elim
  have hd' : (LMSupport Y P A).freeEdges.card≤j := by
    have H : prop (↑A : Set (LMTrigon Y P)) := heq.symm ▸ hd0
    unfold prop at H
    change (LMSupport Y P A).freeEdges.card≤9*((LMQ Y P).supportLabels (↑A : Set (LMTrigon Y P))).card/R
    convert H using 1; congr; apply Subsingleton.elim
  let X := LMSupport Y P A
  have hp : ∀ e,1≤X.degree e := by
    intro e
    obtain ⟨f,i,hi⟩ := (LMQ Y P).support_every_edge _ e
    unfold TriComplex.degree
    exact Finset.card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,⟨i,hi⟩⟩⟩
  have Hdef := (X.normalized_edge_face_defect_identities hp).2
  have hcard : Nat.card (↑A : Set (LMTrigon Y P))=A.card := by simp
  have hbound : 2*Nat.card X.NormalVertex≤A.card+(j+2) := by
    change (Nat.card (↑A : Set (LMTrigon Y P)):ℤ)=_ at Hdef
    rw [hcard] at Hdef
    change X.normalizedChi≤1 at hχ'
    change X.freeEdges.card≤j at hd'
    omega
  obtain ⟨D,hcode⟩ := lm_relative_margin_code_crossing Y P A j (j+2) hcon' (hχ'.trans (by decide)) hd' hbound
  have hden' : (2-ε)*(q:ℝ)≤((lmActualTests Y P A D).card:ℝ) := by
    have ha : A.card=Nat.card S := by rw [← hcard,heq]
    have hsub : A.image (lmTrigonTest Y P)⊆lmActualTests Y P A D := by
      unfold lmActualTests
      exact subset_union_left
    have hsize := card_le_card hsub
    rw [card_image_of_injective _ (lmTrigonTest_injective Y P)] at hsize
    unfold q lmRelativeClasses
    rw [heq]
    exact hden.trans (by exact_mod_cast ha ▸ hsize)
  exact hex A hM' hq' D hden' hcode

#print axioms lmAmbientPureLabelBound_of_code
#print axioms lmNearSurfaceLabelExcluded_of_code
end
end RandomThresholds.Pruning

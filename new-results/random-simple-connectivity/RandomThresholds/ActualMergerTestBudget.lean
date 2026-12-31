import RandomThresholds.ActualFlagTests
import RandomThresholds.ActualLMDigonTests
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance (S : Set F) : Fintype S := Fintype.ofFinite _
noncomputable local instance (S : Set F) : Fintype (X.SupportEdge S) := Fintype.ofFinite _
noncomputable local instance (S : Set F) : Fintype (X.SupportVertex S) := Fintype.ofFinite _

theorem supportLabels_le_normalized (S : Set F) :
    (X.supportLabels S).card ≤ Nat.card (X.supportComplex S).NormalVertex := by
  letI : Finite (X.supportComplex S).NormalVertex := by unfold TriComplex.NormalVertex; infer_instance
  rw [X.supportLabels_card]
  apply Nat.card_le_card_of_surjective (X.supportComplex S).normalProjection
  apply (X.supportComplex S).normalProjection_surjective
  intro v
  obtain ⟨e,b,h⟩ := X.support_every_vertex S v
  exact ⟨(e,b),h⟩

end TriComplex

/-- Actual flag merger test budget: strict positive excess over the planar
baseline, charged to distinct original crossing graph edges. -/
theorem flag_merger_test_budget {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    (F : Finset (Finset (Fin n))) (h : flagMergerObstruction G M F) :
    ∃ T : Finset (Sym2 (Fin n)),
      (∀ e∈T,e∈G.edgeSet) ∧ (∀ e∈T,¬e.IsDiag) ∧
      (∀ e∈T,e.toFinset⊆mergeUnion F ∧ ∀ A∈F,¬e.toFinset⊆A) ∧
      3*(F.card-1)+1 ≤ T.card := by
  obtain ⟨P,S,hS,hm,hF⟩ := h
  let X := FlagQX G P
  let s := (Set.toFinite S).toFinset
  have hs : (↑s : Set (FlagQFace G P))=S := Set.Finite.coe_toFinset (Set.toFinite S)
  have hfc : F.card=(X.supportLabels S).card := by
    rw [hF]
    exact P.blocksUsed_card _ (fun v hv => flag_support_label_fixed G P S hv)
  let T := flagActualTests G P s
  refine ⟨T,flagActualTests_realized G P s,flagActualTests_notDiag G P s,?_,?_⟩
  · intro e he
    obtain ⟨h1,h2⟩ := flagActualTests_local_crossing G P s e he
    have hF' : F=P.blocksUsed (X.supportLabels (↑s : Set _)) :=
      hF.trans (congrArg (fun A : Set (FlagQFace G P) => P.blocksUsed (X.supportLabels A)) hs.symm)
    exact ⟨hF'.symm ▸ h1,fun A hA => h2 A (hF' ▸ hA)⟩
  · have hcount := flagActualTests_count_ge_edges G P s
    change Nat.card (X.SupportEdge (↑s : Set _)) ≤ T.card at hcount
    rw [hs] at hcount
    have hq : F.card ≤ Nat.card (X.supportComplex S).NormalVertex := by
      rw [hfc]
      exact X.supportLabels_le_normalized S
    have hstrict : (Nat.card (X.SupportEdge S):ℤ) > 3*((Nat.card (X.supportComplex S).NormalVertex:ℤ)-1) := hS.2.2.2.2
    have hq3 : 3 ≤ F.card := by
      rw [hfc]
      exact X.supportLabels_card_ge_three S hS.2.1.1
    omega

/-- Actual LM merger base test budget: distinct original trigon faces
already give excess at least two. Additional genuine digon tests only
increase the surplus and are used by the sharp geometric code. -/
theorem lm_merger_test_budget {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ → ℕ)
    (F : Finset (Finset (Fin n))) (h : lmMergerObstruction Y M allow F) :
    ∃ T : Finset (Finset (Fin n)),
      Y∈testEvent T ∧ (∀ t∈T,t.card=3) ∧
      (∀ t∈T,t⊆mergeUnion F ∧ ∀ A∈F,¬t⊆A) ∧
      2*(F.card-1)+2 ≤ T.card := by
  obtain ⟨P,S,hS,hF⟩ := h
  let X := LMX Y
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  let Q := X.digonQuotient P.classLabel
  let s := (Set.toFinite S).toFinset
  have hs : (↑s : Set (LMTrigon Y P))=S := Set.Finite.coe_toFinset (Set.toFinite S)
  let T := lmActualTests Y P s ∅
  refine ⟨T,lmActualTests_realized Y P s ∅,lmActualTests_valid Y P s ∅,?_,?_⟩
  · intro t ht
    obtain ⟨h1,h2⟩ := lmActualTests_local_crossing Y P s ∅ (by simp) t ht
    have hF' : F=P.blocksUsed (Q.supportLabels (↑s : Set _)) :=
      hF.trans (congrArg (fun A : Set (LMTrigon Y P) => P.blocksUsed (Q.supportLabels A)) hs.symm)
    exact ⟨hF'.symm ▸ h1,fun A hA => h2 A (hF' ▸ hA)⟩
  · have hfc : F.card=(Q.supportLabels S).card := by
      rw [hF]
      apply P.blocksUsed_card
      intro v hv
      obtain ⟨e,b,rfl⟩ := (Q.supportLabels_mem_iff S v).mp hv
      exact lm_folded_endpoint_fixed Y P e.val b
    have hq : F.card ≤ Nat.card (Q.supportComplex S).NormalVertex := by
      rw [hfc]
      exact Q.supportLabels_le_normalized S
    have hq3 : 3≤F.card := by
      rw [hfc]
      exact Q.supportLabels_card_ge_three S hS.2.1.1
    have hstrict : (Nat.card S:ℤ) ≥ 2*(Nat.card (Q.supportComplex S).NormalVertex:ℤ) := hS.2.2.2.2
    have hcount : T.card=Nat.card S := by
      dsimp [T]
      rw [lmActualTests_card,card_empty,add_zero]
      change s.card=Nat.card S
      exact (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
    omega

end RandomThresholds

import RandomThresholds.ActualMergerTouch
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

/-- Exact actual local support/test record, including the chosen quotient
and minimum genuine closed offending face support. -/
def FlagTopEligible {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    (F : Finset (Finset (Fin n))) (T : Finset (Sym2 (Fin n))) : Prop :=
  ∃ P : MergePartition (Fin n),∃ S : Finset (FlagQFace G P),
    (FlagQX G P).IsFlagMergerSupport M (↑S : Set (FlagQFace G P)) ∧
    (∀ S' : Set (FlagQFace G P),(FlagQX G P).IsFlagMergerSupport M S' → S.card≤Nat.card S') ∧
    F=P.blocksUsed ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))) ∧
    T=flagActualTests G P S

theorem flagTopEligible_properties {n : ℕ} {G : SimpleGraph (Fin n)} {M : ℕ}
    {F : Finset (Finset (Fin n))} {T : Finset (Sym2 (Fin n))}
    (h : FlagTopEligible G M F T) :
    (∀ t∈T,t∈G.edgeSet) ∧
    (∀ t∈T,t.toFinset⊆mergeUnion F ∧ ∀ A∈F,¬t.toFinset⊆A) ∧
    3*(F.card-1)+1≤T.card ∧
    (∀ A∈F,∃ v∈A,v∈T.biUnion Sym2.toFinset) ∧
    (T.biUnion Sym2.toFinset).card≤F.card+2*(T.card-3*(F.card-1)) := by
  obtain ⟨P,S,hS,hm,hF,rfl⟩ := h
  let X := FlagQX G P
  have hfc : F.card=(X.supportLabels (↑S : Set _)).card := by
    rw [hF]
    exact P.blocksUsed_card _ (fun v hv => flag_support_label_fixed G P _ hv)
  have hq : F.card≤Nat.card (FlagSupport G P S).NormalVertex := by
    rw [hfc]
    exact X.supportLabels_le_normalized _
  have hq3 : 3≤F.card := by rw [hfc]; exact X.supportLabels_card_ge_three _ hS.2.1.1
  have hstrict : (Nat.card (FlagSupportEdge G P S):ℤ)>3*((Nat.card (FlagSupport G P S).NormalVertex:ℤ)-1) :=
    hS.2.2.2.2
  have hcard := flagActualTests_count_ge_edges G P S
  change Nat.card (FlagSupportEdge G P S) ≤ (flagActualTests G P S).card at hcard
  have hbudget : 3*(F.card-1)+1≤(flagActualTests G P S).card := by omega
  have hrole := flag_actual_role_charge G P S
  refine ⟨flagActualTests_realized G P S,?_,hbudget,?_,?_⟩
  · rw [hF]
    exact flagActualTests_local_crossing G P S
  · rw [hF]
    exact flag_tests_child_touch G P S
  · change (flagTestLabels G P S).card ≤ _
    omega

theorem flagTopEligible_exists {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    (F : Finset (Finset (Fin n))) (h : flagMergerObstruction G M F) :
    ∃ T,FlagTopEligible G M F T := by
  obtain ⟨P,S,hS,hm,hF⟩ := h
  let s := (Set.toFinite S).toFinset
  have hs : (↑s : Set (FlagQFace G P))=S := Set.Finite.coe_toFinset (Set.toFinite S)
  have hcard : s.card=Nat.card S := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
  refine ⟨flagActualTests G P s,P,s,?_,?_,?_,rfl⟩
  · rwa [hs]
  · intro S' hS'
    rw [hcard]
    exact hm S' hS'
  · rwa [hs]

/-- Actual flag class certificates have a finite exact node enumeration,
exact total surplus, and full coverage of every original label. -/
theorem flag_candidate_nodes {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    {A : Finset (Fin n)} (hA : MergerCandidate (flagMergerObstruction G M) A)
    (hA2 : 2≤A.card) :
    ∃ (T : Finset (Sym2 (Fin n))) (J H : ℕ) (N : Fin J→MergerNode (Fin n) (Sym2 (Fin n))),
      T.card=3*(A.card-1)+H ∧ J≤A.card-1 ∧ J≤H ∧
      (∀ i,FlagTopEligible G M (N i).children (N i).tests ∧
        2≤(N i).arity ∧ 3*((N i).arity-1)+1≤(N i).tests.card) ∧
      (∑ i,((N i).arity-1))=A.card-1 ∧ (∑ i,(N i).excess 3)=H ∧
      (univ.biUnion fun i => (N i).tests)=T ∧
      (univ.biUnion fun i => (N i).labels Sym2.toFinset)=A ∧
      (∑ i,((N i).labels Sym2.toFinset).card)≤A.card-1+J+2*H ∧
      (∀ t∈T,t∈G.edgeSet) := by
  obtain ⟨T,J,H,h⟩ := MergerCandidate.exists_ledger
    (eligible:=FlagTopEligible G M) (support:=Sym2.toFinset) (d:=3) (k:=1)
    (fun F hF => by
      obtain ⟨T,hT⟩ := flagTopEligible_exists G M F hF
      have hp := flagTopEligible_properties hT
      exact ⟨T,hT,hp.2.1,hp.2.2.1⟩) hA
  have ha := h.accounting Sym2.toFinset_ne_empty
  obtain ⟨N,hN,hq,hH,hT,hloc,hcover⟩ := h.node_family
    (fun F top ht => (flagTopEligible_properties ht).2.2.2.1)
  have hsum : (∑ i,((N i).labels Sym2.toFinset).card)≤
      ∑ i,((N i).arity+2*(N i).excess 3) :=
    sum_le_sum fun i _ => (flagTopEligible_properties (hN i).1).2.2.2.2
  rw [sum_add_distrib,← Finset.mul_sum,hH] at hsum
  have hq' : (∑ i,(N i).arity)=A.card-1+J :=
    sum_arity_of_deficit (fun i => (N i).arity) (fun i => by have := (hN i).2.1; omega) hq
  rw [hq'] at hsum
  exact ⟨T,J,H,N,ha.2.2.1,ha.2.2.2.1,by simpa using ha.2.2.2.2,
    hN,hq,hH,hT,hcover hA2,hsum,h.all_tests (fun _ _ ht => (flagTopEligible_properties ht).1)⟩

end RandomThresholds

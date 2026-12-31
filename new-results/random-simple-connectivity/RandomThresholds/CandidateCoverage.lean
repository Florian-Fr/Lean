import RandomThresholds.CandidateBinProbability
import RandomThresholds.ActualMergerProbability
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds

theorem mem_taggedCandidateFamily_iff {κ : Type} (S K : ℕ) (F : ℕ→ℕ→Finset κ)
    (i j : ℕ) (w : κ) :
    (i,j,w)∈taggedCandidateFamily S K F ↔ i<S ∧ j<K ∧ w∈F i j := by
  unfold taggedCandidateFamily
  simp only [mem_biUnion,mem_range,Finset.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,v,hv,he⟩
    change (a,b,v)=(i,j,w) at he
    injection he with hi hj
    injection hj with hj hw
    subst a; subst b; subst v
    exact ⟨ha,hb,hv⟩
  · rintro ⟨hi,hj,hw⟩
    exact ⟨i,hi,j,hj,w,hw,rfl⟩

theorem mergeUnion_card_le_mul {n M L : ℕ} (F : Finset (Finset (Fin n))) (hF : F.card≤M)
    (hL : ∀ A∈F,A.card<L) : (mergeUnion F).card≤M*L := by
  calc
    _ ≤ ∑ A∈F,A.card := card_biUnion_le
    _ ≤ ∑ _A∈F,L := sum_le_sum fun A hA=>(hL A hA).le
    _ = F.card*L := by simp
    _ ≤ _ := Nat.mul_le_mul_right L hF

theorem flagMergerObstruction_card_le {n M : ℕ} {G : SimpleGraph (Fin n)}
    {F : Finset (Finset (Fin n))} (h : flagMergerObstruction G M F) : F.card≤M := by
  obtain ⟨P,S,hS,hm,hF⟩ := h
  rw [hF,P.blocksUsed_card _ (fun v hv=>flag_support_label_fixed G P S hv)]
  exact hS.1

theorem lmMergerObstruction_card_le {n M : ℕ} {Y : Set (Finset (Fin n))} {allow : ℕ→ℕ}
    {F : Finset (Finset (Fin n))} (h : lmMergerObstruction Y M allow F) : F.card≤M := by
  obtain ⟨P,S,hS,hF⟩ := h
  letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
  letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  have hc : F.card=((LMQ Y P).supportLabels S).card := by
    rw [hF]
    apply P.blocksUsed_card
    intro v hv
    obtain ⟨e,b,rfl⟩ := ((LMQ Y P).supportLabels_mem_iff _ _).mp hv
    exact lm_folded_endpoint_fixed Y P e.val b
  rw [hc]
  exact hS.1

/-- Coverage of actual nonsingleton candidates in the small size grid, with a
bounded local supplier. Surplus bounds come from distinct actual tests. -/
theorem flag_small_bin_coverage {n : ℕ} (G : SimpleGraph (Fin n)) (M L cap : ℕ)
    (hcap : L≤cap)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (Sym2 (Fin n)))
    (hsupply : ∀ F T,FlagTopEligible G M F T → F.card≤cap → T.card-3*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Sym2.toFinset).card (T.card-3*(F.card-1)))
        (l : Fin (T.biUnion Sym2.toFinset).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Sym2.toFinset)
    {A : Finset (Fin n)} (hA : A∈smallCandidateSets (flagMergerObstruction G M) L) :
    ∃ w∈taggedCandidateFamily (L-2) (cap^3+1)
      (fun i j=>globalCandidateFamily (i+2) n (1+j) 3 3 Sym2.toFinset decode),
      A=w.2.2.labels ∧ ∀ e∈w.2.2.tests,e∈G.edgeSet := by
  simp only [smallCandidateSets,mem_filter,mem_univ,true_and] at hA
  obtain ⟨H,hH,t,ht,hl,hr⟩ := flag_candidate_mem_actual_bin_bounded G M cap B decode hsupply
    hA.1 hA.2.1 (by omega)
  obtain ⟨hsize,hcard,hint⟩ := globalCandidateFamily_properties Sym2.toFinset decode ht
  have hT := flag_internal_test_count t hint
  have hHmax : H≤cap^3 := by
    rw [hl] at hT
    have hpow : A.card^2≤cap^3 :=
      (Nat.pow_le_pow_left (by omega : A.card≤cap) _).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  refine ⟨(A.card-2,H-1,t),?_,hl.symm,hr⟩
  apply (mem_taggedCandidateFamily_iff _ _ _ _ _ _).mpr
  refine ⟨by omega,by omega,?_⟩
  rw [show A.card-2+2=A.card by omega,show 1+(H-1)=H by omega]
  exact ht

theorem lm_small_bin_coverage {n : ℕ} (Y : Set (Finset (Fin n))) (M L cap : ℕ)
    (allow : ℕ→ℕ) (hcap : L≤cap)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (LMTestCoord n))
    (hsupply : ∀ F T,LMTopEligible Y M allow F T → F.card≤cap → T.card-2*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
        (l : Fin (T.biUnion Subtype.val).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Subtype.val)
    {A : Finset (Fin n)} (hA : A∈smallCandidateSets (lmMergerObstruction Y M allow) L) :
    ∃ w∈taggedCandidateFamily (L-2) (cap^3+1)
      (fun i j=>globalCandidateFamily (i+2) n (2+j) 2 2 Subtype.val decode),
      A=(lmDecodedCandidate w.2.2).labels ∧ Y∈testEvent (lmDecodedCandidate w.2.2).tests := by
  simp only [smallCandidateSets,mem_filter,mem_univ,true_and] at hA
  obtain ⟨H,hH,t,ht,hl,hr⟩ := lm_candidate_mem_actual_bin_bounded Y M cap allow B decode hsupply
    hA.1 hA.2.1 (by omega)
  obtain ⟨hsize,hcard,hint⟩ := globalCandidateFamily_properties Subtype.val decode ht
  have hT := lm_internal_test_count t hint
  have hHmax : H≤cap^3 := by
    rw [hl] at hT
    have hpow : A.card^3≤cap^3 := Nat.pow_le_pow_left (by omega) _
    omega
  refine ⟨(A.card-2,H-2,t),?_,hl.symm,?_⟩
  · apply (mem_taggedCandidateFamily_iff _ _ _ _ _ _).mpr
    refine ⟨by omega,by omega,?_⟩
    rw [show A.card-2+2=A.card by omega,show 2+(H-2)=H by omega]
    exact ht
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hr x hx


theorem combinedCandidate_card_ge_two {n : ℕ} {E : Finset (Finset (Fin n))→Prop}
    (F : Finset (Finset (Fin n))) (hF : 2≤F.card)
    (hd : (↑F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hc : ∀ A∈F,MergerCandidate E A) : 2≤(mergeUnion F).card := by
  have hh : F.card≤∑ A∈F,A.card := by
    calc
      _=∑ _A∈F,1 := by simp
      _≤_ := sum_le_sum fun A hA=>card_pos.mpr ((hc A hA).nonempty)
  exact hF.trans (hh.trans (card_biUnion hd).ge)

theorem flag_large_bin_coverage {n : ℕ} (G : SimpleGraph (Fin n)) (M L cap : ℕ)
    (hcap : M*L≤cap)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (Sym2 (Fin n)))
    (hsupply : ∀ F T,FlagTopEligible G M F T → F.card≤cap → T.card-3*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Sym2.toFinset).card (T.card-3*(F.card-1)))
        (l : Fin (T.biUnion Sym2.toFinset).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Sym2.toFinset)
    (F : Finset (Finset (Fin n))) (hF : 2≤F.card)
    (hd : (↑F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hc : ∀ A∈F,MergerCandidate (flagMergerObstruction G M) A ∧ A.card<L)
    (hE : flagMergerObstruction G M F) (hL : L≤(mergeUnion F).card) :
    ∃ w∈taggedCandidateFamily (cap+1) (cap^3+1)
      (fun i j=>globalCandidateFamily (L+i) n (1+j) 3 3 Sym2.toFinset decode),
      mergeUnion F=w.2.2.labels ∧ ∀ e∈w.2.2.tests,e∈G.edgeSet := by
  let A := mergeUnion F
  have hA : MergerCandidate (flagMergerObstruction G M) A := MergerCandidate.combine F hF hd hE (fun B hB=>(hc B hB).1)
  have hA2 : 2≤A.card := combinedCandidate_card_ge_two F hF hd (fun B hB=>(hc B hB).1)
  have hAcap : A.card≤cap := (mergeUnion_card_le_mul F (flagMergerObstruction_card_le hE) (fun B hB=>(hc B hB).2)).trans hcap
  obtain ⟨H,hH,t,ht,hl,hr⟩ := flag_candidate_mem_actual_bin_bounded G M cap B decode hsupply
    hA hA2 hAcap
  obtain ⟨hsize,hcard,hint⟩ := globalCandidateFamily_properties Sym2.toFinset decode ht
  have hT := flag_internal_test_count t hint
  have hHmax : H≤cap^3 := by
    rw [hl] at hT
    have hpow : A.card^2≤cap^3 :=
      (Nat.pow_le_pow_left hAcap _).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  refine ⟨(A.card-L,H-1,t),?_,hl.symm,hr⟩
  apply (mem_taggedCandidateFamily_iff _ _ _ _ _ _).mpr
  refine ⟨by omega,by omega,?_⟩
  rw [show L+(A.card-L)=A.card by exact Nat.add_sub_of_le hL,show 1+(H-1)=H by omega]
  exact ht

theorem lm_large_bin_coverage {n : ℕ} (Y : Set (Finset (Fin n))) (M L cap : ℕ)
    (allow : ℕ→ℕ) (hcap : M*L≤cap)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (LMTestCoord n))
    (hsupply : ∀ F T,LMTopEligible Y M allow F T → F.card≤cap → T.card-2*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
        (l : Fin (T.biUnion Subtype.val).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Subtype.val)
    (F : Finset (Finset (Fin n))) (hF : 2≤F.card)
    (hd : (↑F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hc : ∀ A∈F,MergerCandidate (lmMergerObstruction Y M allow) A ∧ A.card<L)
    (hE : lmMergerObstruction Y M allow F) (hL : L≤(mergeUnion F).card) :
    ∃ w∈taggedCandidateFamily (cap+1) (cap^3+1)
      (fun i j=>globalCandidateFamily (L+i) n (2+j) 2 2 Subtype.val decode),
      mergeUnion F=(lmDecodedCandidate w.2.2).labels ∧ Y∈testEvent (lmDecodedCandidate w.2.2).tests := by
  let A := mergeUnion F
  have hA : MergerCandidate (lmMergerObstruction Y M allow) A := MergerCandidate.combine F hF hd hE (fun B hB=>(hc B hB).1)
  have hA2 : 2≤A.card := combinedCandidate_card_ge_two F hF hd (fun B hB=>(hc B hB).1)
  have hAcap : A.card≤cap := (mergeUnion_card_le_mul F (lmMergerObstruction_card_le hE) (fun B hB=>(hc B hB).2)).trans hcap
  obtain ⟨H,hH,t,ht,hl,hr⟩ := lm_candidate_mem_actual_bin_bounded Y M cap allow B decode hsupply
    hA hA2 hAcap
  obtain ⟨hsize,hcard,hint⟩ := globalCandidateFamily_properties Subtype.val decode ht
  have hT := lm_internal_test_count t hint
  have hHmax : H≤cap^3 := by
    rw [hl] at hT
    have hpow : A.card^3≤cap^3 := Nat.pow_le_pow_left hAcap _
    omega
  refine ⟨(A.card-L,H-2,t),?_,hl.symm,?_⟩
  · apply (mem_taggedCandidateFamily_iff _ _ _ _ _ _).mpr
    refine ⟨by omega,by omega,?_⟩
    rw [show L+(A.card-L)=A.card by exact Nat.add_sub_of_le hL,show 2+(H-2)=H by omega]
    exact ht
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hr x hx



end RandomThresholds

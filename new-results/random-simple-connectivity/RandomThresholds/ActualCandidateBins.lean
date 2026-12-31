import RandomThresholds.GlobalCandidateBins
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

theorem flag_candidate_mem_actual_bin {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (Sym2 (Fin n)))
    (hsupply : ∀ F T,FlagTopEligible G M F T →
      ∃ (b : B F.card (T.biUnion Sym2.toFinset).card (T.card-3*(F.card-1)))
        (l : Fin (T.biUnion Sym2.toFinset).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Sym2.toFinset)
    {A : Finset (Fin n)} (hA : MergerCandidate (flagMergerObstruction G M) A) (hA2 : 2 ≤ A.card) :
    ∃ H, 1 ≤ H ∧ ∃ t∈globalCandidateFamily A.card n H 3 3 Sym2.toFinset decode,
      t.labels=A ∧ ∀ e∈t.tests,e∈G.edgeSet := by
  obtain ⟨J,H,code,hJ,hJ1,hJH,hl,hT,hunion,hreal⟩ :=
    flag_candidate_allocated_atlas G M B decode hsupply hA hA2
  let idx : {j : Fin (A.card+1) // j.val ≤ H ∧ 1 ≤ j.val} :=
    ⟨⟨J,by omega⟩,hJH,hJ1⟩
  let g : GlobalCandidateBin A.card n H 3 B := ⟨idx,code⟩
  let t := globalCandidateDecode decode g
  refine ⟨H,by omega,t,?_,hl,hreal⟩
  apply (mem_globalCandidateFamily Sym2.toFinset decode t).mpr
  refine ⟨⟨g,rfl⟩,hT,?_⟩
  intro e he
  change e.toFinset⊆allocatedGlobalAtlasLabels code
  rw [hl,←hunion]
  exact fun v hv=>mem_biUnion.mpr ⟨e,he,hv⟩

theorem lm_candidate_mem_actual_bin {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ→ℕ)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (LMTestCoord n))
    (hsupply : ∀ F T,LMTopEligible Y M allow F T →
      ∃ (b : B F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
        (l : Fin (T.biUnion Subtype.val).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Subtype.val)
    {A : Finset (Fin n)} (hA : MergerCandidate (lmMergerObstruction Y M allow) A) (hA2 : 2 ≤ A.card) :
    ∃ H, 2 ≤ H ∧ ∃ t∈globalCandidateFamily A.card n H 2 2 Subtype.val decode,
      t.labels=A ∧ ∀ e∈t.tests,e.val∈Y := by
  obtain ⟨J,H,code,hJ,hJ1,hJH,hl,hT,hunion,hreal⟩ :=
    lm_candidate_allocated_atlas Y M allow B decode hsupply hA hA2
  let idx : {j : Fin (A.card+1) // j.val ≤ H ∧ 1 ≤ j.val} :=
    ⟨⟨J,by omega⟩,by change J ≤ H; omega,hJ1⟩
  let g : GlobalCandidateBin A.card n H 2 B := ⟨idx,code⟩
  let t := globalCandidateDecode decode g
  refine ⟨H,by omega,t,?_,hl,hreal⟩
  apply (mem_globalCandidateFamily Subtype.val decode t).mpr
  refine ⟨⟨g,rfl⟩,hT,?_⟩
  intro e he
  change e.val⊆allocatedGlobalAtlasLabels code
  rw [hl,←hunion]
  exact fun v hv=>mem_biUnion.mpr ⟨e,he,hv⟩

theorem flag_candidate_mem_actual_bin_bounded {n : ℕ} (G : SimpleGraph (Fin n)) (M cap : ℕ)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (Sym2 (Fin n)))
    (hsupply : ∀ F T,FlagTopEligible G M F T → F.card≤cap → T.card-3*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Sym2.toFinset).card (T.card-3*(F.card-1)))
        (l : Fin (T.biUnion Sym2.toFinset).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Sym2.toFinset)
    {A : Finset (Fin n)} (hA : MergerCandidate (flagMergerObstruction G M) A) (hA2 : 2 ≤ A.card) (hAcap : A.card≤cap) :
    ∃ H, 1 ≤ H ∧ ∃ t∈globalCandidateFamily A.card n H 3 3 Sym2.toFinset decode,
      t.labels=A ∧ ∀ e∈t.tests,e∈G.edgeSet := by
  obtain ⟨J,H,code,hJ,hJ1,hJH,hl,hT,hunion,hreal⟩ :=
    flag_candidate_allocated_atlas_bounded G M cap B decode hsupply hA hA2 hAcap
  let idx : {j : Fin (A.card+1) // j.val ≤ H ∧ 1 ≤ j.val} :=
    ⟨⟨J,by omega⟩,hJH,hJ1⟩
  let g : GlobalCandidateBin A.card n H 3 B := ⟨idx,code⟩
  let t := globalCandidateDecode decode g
  refine ⟨H,by omega,t,?_,hl,hreal⟩
  apply (mem_globalCandidateFamily Sym2.toFinset decode t).mpr
  refine ⟨⟨g,rfl⟩,hT,?_⟩
  intro e he
  change e.toFinset⊆allocatedGlobalAtlasLabels code
  rw [hl,←hunion]
  exact fun v hv=>mem_biUnion.mpr ⟨e,he,hv⟩

theorem lm_candidate_mem_actual_bin_bounded {n : ℕ} (Y : Set (Finset (Fin n))) (M cap : ℕ) (allow : ℕ→ℕ)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (LMTestCoord n))
    (hsupply : ∀ F T,LMTopEligible Y M allow F T → F.card≤cap → T.card-2*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
        (l : Fin (T.biUnion Subtype.val).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Subtype.val)
    {A : Finset (Fin n)} (hA : MergerCandidate (lmMergerObstruction Y M allow) A) (hA2 : 2 ≤ A.card) (hAcap : A.card≤cap) :
    ∃ H, 2 ≤ H ∧ ∃ t∈globalCandidateFamily A.card n H 2 2 Subtype.val decode,
      t.labels=A ∧ ∀ e∈t.tests,e.val∈Y := by
  obtain ⟨J,H,code,hJ,hJ1,hJH,hl,hT,hunion,hreal⟩ :=
    lm_candidate_allocated_atlas_bounded Y M cap allow B decode hsupply hA hA2 hAcap
  let idx : {j : Fin (A.card+1) // j.val ≤ H ∧ 1 ≤ j.val} :=
    ⟨⟨J,by omega⟩,by change J ≤ H; omega,hJ1⟩
  let g : GlobalCandidateBin A.card n H 2 B := ⟨idx,code⟩
  let t := globalCandidateDecode decode g
  refine ⟨H,by omega,t,?_,hl,hreal⟩
  apply (mem_globalCandidateFamily Subtype.val decode t).mpr
  refine ⟨⟨g,rfl⟩,hT,?_⟩
  intro e he
  change e.val⊆allocatedGlobalAtlasLabels code
  rw [hl,←hunion]
  exact fun v hv=>mem_biUnion.mpr ⟨e,he,hv⟩


end RandomThresholds

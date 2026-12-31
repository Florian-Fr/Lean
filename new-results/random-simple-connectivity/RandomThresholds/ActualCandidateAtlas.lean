import RandomThresholds.ActualInternalCounts
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

theorem child_card_le_of_touched {V : Type} [DecidableEq V] (F : Finset (Finset V))
    (W : Finset V) (hdis : (↑F : Set (Finset V)).PairwiseDisjoint id)
    (htouch : ∀ A∈F,∃ v∈A,v∈W) : F.card≤W.card := by
  have H (A : ↑F) : ∃ v∈A.val,v∈W := htouch A.val A.property
  choose v hv hw using H
  let f : (↑F : Type)→(↑W : Type) := fun A => ⟨v A,hw A⟩
  have hinj : Function.Injective f := by
    intro A B he
    by_contra hn
    have hn' : A.val≠B.val := fun h => hn (Subtype.ext h)
    have h := hdis A.property B.property hn'
    have he' : v A=v B := congrArg (fun x : ↑W => x.val) he
    exact Finset.disjoint_left.mp h (hv A) (he'.symm ▸ hv B)
  have h := Nat.card_le_card_of_injective f hinj
  simpa [Nat.card_eq_fintype_card] using h

theorem flagTopEligible_arity_le_labels {n : ℕ} {G : SimpleGraph (Fin n)} {M : ℕ}
    {F : Finset (Finset (Fin n))} {T : Finset (Sym2 (Fin n))}
    (h : FlagTopEligible G M F T) :
    F.card≤(T.biUnion Sym2.toFinset).card := by
  have ht := (flagTopEligible_properties h).2.2.2.1
  obtain ⟨P,S,hS,hm,rfl,rfl⟩ := h
  exact child_card_le_of_touched _ _
    (fun A hA B hB hn => P.disjoint (P.blocksUsed_subset _ hA) (P.blocksUsed_subset _ hB) hn) ht

theorem lmTopEligible_arity_le_labels {n : ℕ} {Y : Set (Finset (Fin n))} {M : ℕ} {allow : ℕ→ℕ}
    {F : Finset (Finset (Fin n))} {T : Finset (LMTestCoord n)}
    (h : LMTopEligible Y M allow F T) :
    F.card≤(T.biUnion Subtype.val).card := by
  have ht := (lmTopEligible_properties h).2.2.2.1
  obtain ⟨P,S,D,hS,rfl,hT,hr,hl,hseam⟩ := h
  exact child_card_le_of_touched _ _
    (fun A hA B hB hn => P.disjoint (P.blocksUsed_subset _ hA) (P.blocksUsed_subset _ hB) hn) ht

def globalBlockAtlasLabels {s n J : ℕ} {W : Fin J→ℕ} {B : Fin J→Type}
    (A : GlobalBlockAtlas s n W B) : Finset (Fin n) := univ.image A.2.val

def allocatedGlobalAtlasLabels {s n J H C : ℕ} {B : ℕ→ℕ→ℕ→Type}
    (A : AllocatedGlobalAtlas s n J H C B) : Finset (Fin n) := globalBlockAtlasLabels A.2

theorem allocatedGlobalAtlasLabels_card {s n J H C : ℕ} {B : ℕ→ℕ→ℕ→Type}
    (A : AllocatedGlobalAtlas s n J H C B) :
    (allocatedGlobalAtlasLabels A).card=s := A.2.2.property

theorem allocatedGlobalAtlas_reconstruction_exact {s n J H C : ℕ} {ι : Type} [DecidableEq ι]
    (q W h : Fin J→ℕ) (hq : ∀ i,q i ≤ s) (hW : ∀ i,W i ≤ s)
    (hh : (∑ i,h i)=H) (hqsum : (∑ i,q i)=s-1+J) (hslots : (∑ i,W i)-s≤C*H)
    (B : ℕ→ℕ→ℕ→Type) (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι)
    (b : ∀ i,B (q i) (W i) (h i)) (l : ∀ i,Fin (W i)→Fin n)
    (A : Finset (Fin n)) (hA : A.card=s)
    (hlabels : (univ.biUnion (fun i => univ.image (l i)))=A) :
    ∃ code : AllocatedGlobalAtlas s n J H C B,
      allocatedGlobalAtlasTests decode code=univ.biUnion (fun i => decode (q i) (W i) (h i) (b i) (l i)) ∧
      allocatedGlobalAtlasLabels code=A := by
  let a := makeGlobalMergerAllocation q W h hq hW hh hqsum hslots
  let labels := flattenBlockLabels W l
  have hcard := (congrArg Finset.card (flattenBlockLabels_image W l)).trans ((congrArg Finset.card hlabels).trans hA)
  let code : GlobalBlockAtlas s n W (fun i => B (q i) (W i) (h i)) := (b,⟨labels,hcard⟩)
  refine ⟨⟨a,code⟩,?_,?_⟩
  · change globalAtlasTests (fun i => decode (q i) (W i) (h i)) code=_
    unfold globalAtlasTests
    apply Finset.biUnion_congr rfl
    intro i _
    congr 1
    funext v
    exact flattenBlockLabels_at W l i v
  · change univ.image labels=A
    exact (flattenBlockLabels_image W l).trans hlabels

/-- Actual flag merger candidate reconstruction using only the genuine
local support code supplier. This is the exact bridge from atlas geometry
to the adaptive finite probability family. -/
theorem flag_candidate_allocated_atlas {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    (B : ℕ→ℕ→ℕ→Type) (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (Sym2 (Fin n)))
    (hsupply : ∀ F T,FlagTopEligible G M F T →
      ∃ (b : B F.card (T.biUnion Sym2.toFinset).card (T.card-3*(F.card-1)))
        (l : Fin (T.biUnion Sym2.toFinset).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Sym2.toFinset)
    {A : Finset (Fin n)} (hA : MergerCandidate (flagMergerObstruction G M) A) (hA2 : 2≤A.card) :
    ∃ (J H : ℕ) (code : AllocatedGlobalAtlas A.card n J H 3 B),
      J≤A.card-1 ∧ 1≤J ∧ J≤H ∧
      allocatedGlobalAtlasLabels code=A ∧
      (allocatedGlobalAtlasTests decode code).card=3*(A.card-1)+H ∧
      (allocatedGlobalAtlasTests decode code).biUnion Sym2.toFinset=A ∧
      ∀ t∈allocatedGlobalAtlasTests decode code,t∈G.edgeSet := by
  obtain ⟨T,J,H,N,hcard,hJ,hJH,hN,hq,hH,hT,hlabels,hW,hreal⟩ := flag_candidate_nodes G M hA hA2
  let q := fun i => (N i).arity
  let W := fun i => ((N i).labels Sym2.toFinset).card
  let h := fun i => (N i).excess 3
  have hW' (i : Fin J) : W i≤A.card := by
    apply card_le_card
    intro v hv
    rw [← hlabels]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  have hq' (i : Fin J) : q i≤A.card :=
    (flagTopEligible_arity_le_labels (hN i).1).trans (hW' i)
  have hJ1 : 1≤J := by
    by_contra hn
    have h0 : J=0 := by omega
    subst J
    simp at hq
    omega
  have hslots : (∑ i,W i)-A.card≤3*H := by
    change (∑ i,W i)≤A.card-1+J+2*H at hW
    omega
  have hsum : (∑ i,q i)=A.card-1+J :=
    sum_arity_of_deficit q (fun i=>le_trans (by decide : 1≤2) (hN i).2.1) hq
  have hh (i : Fin J) :
      ∃ (b : B (q i) (W i) (h i)) (l : Fin (W i)→Fin n),
        decode (q i) (W i) (h i) b l=(N i).tests ∧ univ.image l=(N i).labels Sym2.toFinset :=
    hsupply (N i).children (N i).tests (hN i).1
  choose b l hdec him using hh
  have hIm : univ.biUnion (fun i => univ.image (l i))=A := by simp_rw [him]; exact hlabels
  obtain ⟨code,hcode,hClab⟩ := allocatedGlobalAtlas_reconstruction_exact q W h hq' hW' hH hsum hslots
    B decode b l A rfl hIm
  have hCT : allocatedGlobalAtlasTests decode code=T := hcode.trans (by simp_rw [hdec]; exact hT)
  refine ⟨J,H,code,hJ,hJ1,hJH,hClab,?_,?_,?_⟩
  · rwa [hCT]
  · rw [hCT,←hT,Finset.biUnion_biUnion]
    exact hlabels
  · rw [hCT]; exact hreal

theorem lm_candidate_allocated_atlas {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ→ℕ)
    (B : ℕ→ℕ→ℕ→Type) (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (LMTestCoord n))
    (hsupply : ∀ F T,LMTopEligible Y M allow F T →
      ∃ (b : B F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
        (l : Fin (T.biUnion Subtype.val).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Subtype.val)
    {A : Finset (Fin n)} (hA : MergerCandidate (lmMergerObstruction Y M allow) A) (hA2 : 2≤A.card) :
    ∃ (J H : ℕ) (code : AllocatedGlobalAtlas A.card n J H 2 B),
      J≤A.card-1 ∧ 1≤J ∧ 2*J≤H ∧
      allocatedGlobalAtlasLabels code=A ∧
      (allocatedGlobalAtlasTests decode code).card=2*(A.card-1)+H ∧
      (allocatedGlobalAtlasTests decode code).biUnion Subtype.val=A ∧
      ∀ t∈allocatedGlobalAtlasTests decode code,t.val∈Y := by
  obtain ⟨T,J,H,N,hcard,hJ,hJH,hN,hq,hH,hT,hlabels,hW,hreal⟩ := lm_candidate_nodes Y M allow hA hA2
  let q := fun i => (N i).arity
  let W := fun i => ((N i).labels Subtype.val).card
  let h := fun i => (N i).excess 2
  have hW' (i : Fin J) : W i≤A.card := by
    apply card_le_card
    intro v hv
    rw [← hlabels]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  have hq' (i : Fin J) : q i≤A.card :=
    (lmTopEligible_arity_le_labels (hN i).1).trans (hW' i)
  have hJ1 : 1≤J := by
    by_contra hn
    have h0 : J=0 := by omega
    subst J
    simp at hq
    omega
  have hslots : (∑ i,W i)-A.card≤2*H := by
    change (∑ i,W i)≤A.card-1+J+H at hW
    omega
  have hsum : (∑ i,q i)=A.card-1+J :=
    sum_arity_of_deficit q (fun i=>le_trans (by decide : 1≤2) (hN i).2.1) hq
  have hh (i : Fin J) :
      ∃ (b : B (q i) (W i) (h i)) (l : Fin (W i)→Fin n),
        decode (q i) (W i) (h i) b l=(N i).tests ∧ univ.image l=(N i).labels Subtype.val :=
    hsupply (N i).children (N i).tests (hN i).1
  choose b l hdec him using hh
  have hIm : univ.biUnion (fun i => univ.image (l i))=A := by simp_rw [him]; exact hlabels
  obtain ⟨code,hcode,hClab⟩ := allocatedGlobalAtlas_reconstruction_exact q W h hq' hW' hH hsum hslots
    B decode b l A rfl hIm
  have hCT : allocatedGlobalAtlasTests decode code=T := hcode.trans (by simp_rw [hdec]; exact hT)
  refine ⟨J,H,code,hJ,hJ1,hJH,hClab,?_,?_,?_⟩
  · rwa [hCT]
  · rw [hCT,←hT,Finset.biUnion_biUnion]
    exact hlabels
  · rw [hCT]; exact hreal

theorem flag_candidate_allocated_atlas_bounded {n : ℕ} (G : SimpleGraph (Fin n)) (M cap : ℕ)
    (B : ℕ→ℕ→ℕ→Type) (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (Sym2 (Fin n)))
    (hsupply : ∀ F T,FlagTopEligible G M F T → F.card≤cap → T.card-3*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Sym2.toFinset).card (T.card-3*(F.card-1)))
        (l : Fin (T.biUnion Sym2.toFinset).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Sym2.toFinset)
    {A : Finset (Fin n)} (hA : MergerCandidate (flagMergerObstruction G M) A) (hA2 : 2≤A.card) (hAcap : A.card≤cap) :
    ∃ (J H : ℕ) (code : AllocatedGlobalAtlas A.card n J H 3 B),
      J≤A.card-1 ∧ 1≤J ∧ J≤H ∧
      allocatedGlobalAtlasLabels code=A ∧
      (allocatedGlobalAtlasTests decode code).card=3*(A.card-1)+H ∧
      (allocatedGlobalAtlasTests decode code).biUnion Sym2.toFinset=A ∧
      ∀ t∈allocatedGlobalAtlasTests decode code,t∈G.edgeSet := by
  obtain ⟨T,J,H,N,hcard,hJ,hJH,hN,hq,hH,hT,hlabels,hW,hreal⟩ := flag_candidate_nodes G M hA hA2
  let q := fun i => (N i).arity
  let W := fun i => ((N i).labels Sym2.toFinset).card
  let h := fun i => (N i).excess 3
  have hW' (i : Fin J) : W i≤A.card := by
    apply card_le_card
    intro v hv
    rw [← hlabels]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  have hq' (i : Fin J) : q i≤A.card :=
    (flagTopEligible_arity_le_labels (hN i).1).trans (hW' i)
  have hJ1 : 1≤J := by
    by_contra hn
    have h0 : J=0 := by omega
    subst J
    simp at hq
    omega
  have hslots : (∑ i,W i)-A.card≤3*H := by
    change (∑ i,W i)≤A.card-1+J+2*H at hW
    omega
  have hsum : (∑ i,q i)=A.card-1+J :=
    sum_arity_of_deficit q (fun i=>le_trans (by decide : 1≤2) (hN i).2.1) hq
  have hU : T.biUnion Sym2.toFinset=A := by rw [←hT,Finset.biUnion_biUnion]; exact hlabels
  let t : TestedCandidate (Fin n) (Sym2 (Fin n)) := ⟨A,T⟩
  have ht : t.Internal Sym2.toFinset := by
    intro e he v hv
    change v∈A
    rw [←hU]
    exact mem_biUnion.mpr ⟨e,he,hv⟩
  have htcard := flag_internal_test_count t ht
  change T.card≤A.card^2 at htcard
  have hcap3 : A.card^2≤cap^3 := by
    calc
      _≤cap^2 := Nat.pow_le_pow_left hAcap _
      _≤cap^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hhi (i : Fin J) : h i≤cap^3 := by
    have hh : h i≤H := by rw [←hH]; exact single_le_sum (fun i _=>Nat.zero_le (h i)) (mem_univ i)
    exact le_trans hh (by omega)
  have hh (i : Fin J) :
      ∃ (b : B (q i) (W i) (h i)) (l : Fin (W i)→Fin n),
        decode (q i) (W i) (h i) b l=(N i).tests ∧ univ.image l=(N i).labels Sym2.toFinset :=
    hsupply (N i).children (N i).tests (hN i).1 ((hq' i).trans hAcap) (hhi i)
  choose b l hdec him using hh
  have hIm : univ.biUnion (fun i => univ.image (l i))=A := by simp_rw [him]; exact hlabels
  obtain ⟨code,hcode,hClab⟩ := allocatedGlobalAtlas_reconstruction_exact q W h hq' hW' hH hsum hslots
    B decode b l A rfl hIm
  have hCT : allocatedGlobalAtlasTests decode code=T := hcode.trans (by simp_rw [hdec]; exact hT)
  refine ⟨J,H,code,hJ,hJ1,hJH,hClab,?_,?_,?_⟩
  · rwa [hCT]
  · rw [hCT,←hT,Finset.biUnion_biUnion]
    exact hlabels
  · rw [hCT]; exact hreal

theorem lm_candidate_allocated_atlas_bounded {n : ℕ} (Y : Set (Finset (Fin n))) (M cap : ℕ) (allow : ℕ→ℕ)
    (B : ℕ→ℕ→ℕ→Type) (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset (LMTestCoord n))
    (hsupply : ∀ F T,LMTopEligible Y M allow F T → F.card≤cap → T.card-2*(F.card-1)≤cap^3 →
      ∃ (b : B F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
        (l : Fin (T.biUnion Subtype.val).card→Fin n),
        decode _ _ _ b l=T ∧ univ.image l=T.biUnion Subtype.val)
    {A : Finset (Fin n)} (hA : MergerCandidate (lmMergerObstruction Y M allow) A) (hA2 : 2≤A.card) (hAcap : A.card≤cap) :
    ∃ (J H : ℕ) (code : AllocatedGlobalAtlas A.card n J H 2 B),
      J≤A.card-1 ∧ 1≤J ∧ 2*J≤H ∧
      allocatedGlobalAtlasLabels code=A ∧
      (allocatedGlobalAtlasTests decode code).card=2*(A.card-1)+H ∧
      (allocatedGlobalAtlasTests decode code).biUnion Subtype.val=A ∧
      ∀ t∈allocatedGlobalAtlasTests decode code,t.val∈Y := by
  obtain ⟨T,J,H,N,hcard,hJ,hJH,hN,hq,hH,hT,hlabels,hW,hreal⟩ := lm_candidate_nodes Y M allow hA hA2
  let q := fun i => (N i).arity
  let W := fun i => ((N i).labels Subtype.val).card
  let h := fun i => (N i).excess 2
  have hW' (i : Fin J) : W i≤A.card := by
    apply card_le_card
    intro v hv
    rw [← hlabels]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  have hq' (i : Fin J) : q i≤A.card :=
    (lmTopEligible_arity_le_labels (hN i).1).trans (hW' i)
  have hJ1 : 1≤J := by
    by_contra hn
    have h0 : J=0 := by omega
    subst J
    simp at hq
    omega
  have hslots : (∑ i,W i)-A.card≤2*H := by
    change (∑ i,W i)≤A.card-1+J+H at hW
    omega
  have hsum : (∑ i,q i)=A.card-1+J :=
    sum_arity_of_deficit q (fun i=>le_trans (by decide : 1≤2) (hN i).2.1) hq
  have hU : T.biUnion Subtype.val=A := by rw [←hT,Finset.biUnion_biUnion]; exact hlabels
  let t : TestedCandidate (Fin n) (LMTestCoord n) := ⟨A,T⟩
  have ht : t.Internal Subtype.val := by
    intro e he v hv
    change v∈A
    rw [←hU]
    exact mem_biUnion.mpr ⟨e,he,hv⟩
  have htcard := lm_internal_test_count t ht
  change T.card≤A.card^3 at htcard
  have hcap3 : A.card^3≤cap^3 := Nat.pow_le_pow_left hAcap _
  have hhi (i : Fin J) : h i≤cap^3 := by
    have hh : h i≤H := by rw [←hH]; exact single_le_sum (fun i _=>Nat.zero_le (h i)) (mem_univ i)
    exact le_trans hh (by omega)
  have hh (i : Fin J) :
      ∃ (b : B (q i) (W i) (h i)) (l : Fin (W i)→Fin n),
        decode (q i) (W i) (h i) b l=(N i).tests ∧ univ.image l=(N i).labels Subtype.val :=
    hsupply (N i).children (N i).tests (hN i).1 ((hq' i).trans hAcap) (hhi i)
  choose b l hdec him using hh
  have hIm : univ.biUnion (fun i => univ.image (l i))=A := by simp_rw [him]; exact hlabels
  obtain ⟨code,hcode,hClab⟩ := allocatedGlobalAtlas_reconstruction_exact q W h hq' hW' hH hsum hslots
    B decode b l A rfl hIm
  have hCT : allocatedGlobalAtlasTests decode code=T := hcode.trans (by simp_rw [hdec]; exact hT)
  refine ⟨J,H,code,hJ,hJ1,hJH,hClab,?_,?_,?_⟩
  · rwa [hCT]
  · rw [hCT,←hT,Finset.biUnion_biUnion]
    exact hlabels
  · rw [hCT]; exact hreal


end RandomThresholds

import RandomThresholds.FlagMergerNodes
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

/-- The true LM top support and original trigon/digon test record; all
genuine original roles and paid tests remain available to the atlas code. -/
def LMTopEligible {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ→ℕ)
    (F : Finset (Finset (Fin n))) (T : Finset (LMTestCoord n)) : Prop :=
  ∃ P : MergePartition (Fin n), ∃ S : Finset (LMTrigon Y P), ∃ D : Finset (LMDigon Y P),
    letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
    letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
    letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
    (LMQ Y P).IsLMMergerSupport M allow (↑S : Set (LMTrigon Y P)) ∧
    F=P.blocksUsed ((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P))) ∧
    T.image Subtype.val=lmActualTests Y P S D ∧
    ((lmActualTests Y P S D).biUnion id).card≤
      Nat.card ((LMQ Y P).supportComplex (↑S : Set (LMTrigon Y P))).NormalVertex+D.card ∧
    (∀ t∈lmActualTests Y P S D,t⊆mergeUnion F ∧ ∀ A∈F,¬t⊆A) ∧
    Nat.card (((LMQ Y P).supportComplex (↑S : Set (LMTrigon Y P))).ExtraSeams
        ((LMX Y).faithfulMismatchSeams P.classLabel (↑S : Set (LMTrigon Y P))))≤D.card

theorem lmTestCoords_labels {n : ℕ} (T : Finset (LMTestCoord n)) :
    T.biUnion Subtype.val=(T.image Subtype.val).biUnion id := by
  ext v
  constructor
  · intro hv
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨t.val,mem_image.mpr ⟨t,ht,rfl⟩,hv⟩
  · intro hv
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact mem_biUnion.mpr ⟨u,hu,hv⟩

theorem lmTopEligible_properties {n : ℕ} {Y : Set (Finset (Fin n))} {M : ℕ} {allow : ℕ→ℕ}
    {F : Finset (Finset (Fin n))} {T : Finset (LMTestCoord n)}
    (h : LMTopEligible Y M allow F T) :
    (∀ t∈T,t.val∈Y) ∧
    (∀ t∈T,t.val⊆mergeUnion F ∧ ∀ A∈F,¬t.val⊆A) ∧
    2*(F.card-1)+2≤T.card ∧
    (∀ A∈F,∃ v∈A,v∈T.biUnion Subtype.val) ∧
    (T.biUnion Subtype.val).card≤F.card+(T.card-2*(F.card-1)) := by
  obtain ⟨P,S,D,hS,hF,hT,hrole,hloc,hseam⟩ := h
  letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
  letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  let Q := LMQ Y P
  have hfc : F.card=(Q.supportLabels (↑S : Set (LMTrigon Y P))).card := by
    rw [hF]
    apply P.blocksUsed_card
    intro v hv
    obtain ⟨e,b,rfl⟩ := (Q.supportLabels_mem_iff _ _).mp hv
    exact lm_folded_endpoint_fixed Y P e.val b
  have hq : F.card≤Nat.card (Q.supportComplex (↑S : Set (LMTrigon Y P))).NormalVertex := by
    rw [hfc]
    exact Q.supportLabels_le_normalized _
  have hq3 : 3≤F.card := by rw [hfc]; exact Q.supportLabels_card_ge_three _ hS.2.1.1
  have hf : (Nat.card (↑S : Set (LMTrigon Y P)):ℤ)≥2*(Nat.card (Q.supportComplex (↑S : Set (LMTrigon Y P))).NormalVertex:ℤ) :=
    hS.2.2.2.2
  have hsCard : Nat.card (↑S : Set (LMTrigon Y P))=S.card := by simp
  rw [hsCard] at hf
  have hc : T.card=S.card+D.card := by
    rw [← card_image_of_injective _ (show Function.Injective (Subtype.val : LMTestCoord n→Finset (Fin n)) from Subtype.val_injective),hT,lmActualTests_card]
  have hl : T.biUnion Subtype.val=(lmActualTests Y P S D).biUnion id := by rw [lmTestCoords_labels,hT]
  refine ⟨?_,?_,by omega,?_,?_⟩
  · intro t ht
    have H := lmActualTests_realized Y P S D
    exact H t.val (hT ▸ mem_image.mpr ⟨t,ht,rfl⟩)
  · intro t ht
    exact hloc t.val (hT ▸ mem_image.mpr ⟨t,ht,rfl⟩)
  · rw [hl,hF]
    exact lm_tests_child_touch Y P S D
  · rw [hl]
    change ((lmActualTests Y P S D).biUnion id).card≤Nat.card (Q.supportComplex (↑S : Set (LMTrigon Y P))).NormalVertex+D.card at hrole
    omega

theorem lmTopEligible_exists {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ→ℕ)
    (F : Finset (Finset (Fin n))) (h : lmMergerObstruction Y M allow F) :
    ∃ T,LMTopEligible Y M allow F T := by
  obtain ⟨P,S,hS,hF⟩ := h
  letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
  letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  let s := (Set.toFinite S).toFinset
  have hs : (↑s : Set (LMTrigon Y P))=S := Set.Finite.coe_toFinset (Set.toFinite S)
  obtain ⟨D,hrole,hcard,hreal,hvalid,hloc,hseam⟩ := lm_actual_role_budget Y P s
  let U := lmActualTests Y P s D
  let T : Finset (LMTestCoord n) := U.attach.map ⟨fun (e : ↥U) => ⟨e.val,hvalid e.val e.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : LMTestCoord n => x.val) h)⟩
  have hT : T.image Subtype.val=U := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      obtain ⟨v,_,hv⟩ := mem_map.mp hu
      exact (congrArg (fun x : LMTestCoord n => x.val) hv) ▸ v.property
    · intro ht
      exact mem_image.mpr ⟨⟨t,hvalid t ht⟩,mem_map.mpr ⟨⟨t,ht⟩,mem_attach _ _,rfl⟩,rfl⟩
  refine ⟨T,P,s,D,?_,?_,hT,hrole,?_,hseam⟩
  · rwa [hs]
  · rwa [hs]
  · simpa [hs,← hF] using hloc

/-- Actual faithful LM class certificates: exact global node enumeration
and original-label coverage. Total distinct-local role slots have only
J+H overhead over the s original labels of the merged class. -/
theorem lm_candidate_nodes {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ→ℕ)
    {A : Finset (Fin n)} (hA : MergerCandidate (lmMergerObstruction Y M allow) A)
    (hA2 : 2≤A.card) :
    ∃ (T : Finset (LMTestCoord n)) (J H : ℕ) (N : Fin J→MergerNode (Fin n) (LMTestCoord n)),
      T.card=2*(A.card-1)+H ∧ J≤A.card-1 ∧ 2*J≤H ∧
      (∀ i,LMTopEligible Y M allow (N i).children (N i).tests ∧
        2≤(N i).arity ∧ 2*((N i).arity-1)+2≤(N i).tests.card) ∧
      (∑ i,((N i).arity-1))=A.card-1 ∧ (∑ i,(N i).excess 2)=H ∧
      (univ.biUnion fun i => (N i).tests)=T ∧
      (univ.biUnion fun i => (N i).labels Subtype.val)=A ∧
      (∑ i,((N i).labels Subtype.val).card)≤A.card-1+J+H ∧
      (∀ t∈T,t.val∈Y) := by
  obtain ⟨T,J,H,h⟩ := MergerCandidate.exists_ledger
    (eligible:=LMTopEligible Y M allow) (support:=Subtype.val) (d:=2) (k:=2)
    (fun F hF => by
      obtain ⟨T,hT⟩ := lmTopEligible_exists Y M allow F hF
      have hp := lmTopEligible_properties hT
      exact ⟨T,hT,hp.2.1,hp.2.2.1⟩) hA
  have ha := h.accounting (fun t => by intro hn; have hh := t.property; rw [hn,card_empty] at hh; omega)
  obtain ⟨N,hN,hq,hH,hT,hloc,hcover⟩ := h.node_family
    (fun F top ht => (lmTopEligible_properties ht).2.2.2.1)
  have hsum : (∑ i,((N i).labels Subtype.val).card)≤
      ∑ i,((N i).arity+(N i).excess 2) :=
    sum_le_sum fun i _ => (lmTopEligible_properties (hN i).1).2.2.2.2
  rw [sum_add_distrib,hH] at hsum
  have hq' : (∑ i,(N i).arity)=A.card-1+J :=
    sum_arity_of_deficit (fun i => (N i).arity) (fun i => by have := (hN i).2.1; omega) hq
  rw [hq'] at hsum
  exact ⟨T,J,H,N,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2,
    hN,hq,hH,hT,hcover hA2,hsum,h.all_tests (fun _ _ ht => (lmTopEligible_properties ht).1)⟩

end RandomThresholds

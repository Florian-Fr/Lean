module

public import TopComb.Probability.RandomGraph.DeferredProgramPruning

@[expose] public section

/-! # Actual query-path freshness of the clique oracle -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

namespace BundleProgram

omit [Fintype V] in
theorem traceValid_bind {α β : Type} (G : SimpleGraph V) (E : DeferredEvidence V)
    (P : BundleProgram V α) (f : α → BundleProgram V β)
    (hP : TraceValid E (P.transcript G))
    (hf : TraceValid (recordTranscript E (P.transcript G)) ((f (P.eval G)).transcript G)) :
    TraceValid E ((P.bind f).transcript G) := by
  rw [transcript_bind,traceValid_append]
  exact ⟨hP,hf⟩

end BundleProgram

open BundleProgram

omit [Fintype V] in
theorem rootEdgeSet_mem_iff (A : Finset V) (x y : V) :
    s(x,y) ∈ rootEdgeSet A ↔ x ∈ A ∧ y ∈ A ∧ x≠y := by
  unfold rootEdgeSet
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.1 h
    obtain ⟨hu,hv,hn⟩ := mem_offDiag.1 huv
    simp at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu,hv,hn⟩
    · exact ⟨hv,hu,Ne.symm hn⟩
  · rintro ⟨hx,hy,hn⟩
    exact mem_image.2 ⟨(x,y),mem_offDiag.2 ⟨hx,hy,hn⟩,rfl⟩

omit [Fintype V] in
theorem rootEdgeSet_mono {A B : Finset V} (h : A ⊆ B) :
    rootEdgeSet A ⊆ rootEdgeSet B := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨hx,hy,hn⟩ := (rootEdgeSet_mem_iff A x y).1 he
    exact (rootEdgeSet_mem_iff B x y).2 ⟨h hx,h hy,hn⟩

omit [Fintype V] in
theorem knownInternal_subset_rootEdgeSet (G : SimpleGraph V) (A : Finset V) :
    knownInternal G A ⊆ rootEdgeSet A := filter_subset _ _

omit [Fintype V] in
theorem traceValid_candidateBatch (G : SimpleGraph V) (E : DeferredEvidence V)
    (S : Finset V) (l : List V) (hS : ∀ x ∈ l, x ∉ S) :
    TraceValid E ((candidateBatch S l).transcript G) := by
  induction l generalizing E with
  | nil => trivial
  | cons x l ih =>
    simp only [candidateBatch,transcript,TraceValid]
    refine ⟨⟨ridgeBundle_loopless (hS x List.mem_cons_self),by simp⟩,?_⟩
    apply traceValid_bind
    · exact ih _ (fun y hy => hS y (List.mem_cons_of_mem _ hy))
    · trivial

omit [Fintype V] in
theorem traceValid_singletonBatch (G : SimpleGraph V) (E : DeferredEvidence V)
    (x : V) (l : List V) (hl : l.Nodup)
    (h : ∀ y ∈ l, y≠x ∧ s(x,y) ∉ E.present) :
    TraceValid E ((singletonBatch x l).transcript G) := by
  induction l generalizing E with
  | nil => trivial
  | cons y l ih =>
    have hy := h y List.mem_cons_self
    have hn := List.nodup_cons.1 hl
    simp only [singletonBatch,transcript,TraceValid]
    refine ⟨⟨?_,fun _ => ⟨card_singleton _,?_⟩⟩,?_⟩
    · intro e he
      have he' := mem_singleton.1 he
      subst e
      simpa [Sym2.mk_isDiag_iff] using Ne.symm hy.1
    · simpa [Finset.disjoint_singleton_right] using hy.2
    · apply traceValid_bind
      · apply ih _ hn.2
        intro z hz
        obtain ⟨hzx,hzE⟩ := h z (List.mem_cons_of_mem _ hz)
        refine ⟨hzx,?_⟩
        unfold DeferredEvidence.record
        split_ifs
        · simp only [mem_union,mem_singleton,not_or]
          refine ⟨hzE,?_⟩
          intro he
          simp at he
          rcases he with he | he
          · exact hn.1 (he ▸ hz)
          · exact hzx he.2
        · exact hzE
      · trivial

/-- Every successful vertex's prescribed parent edges were exposed in the
first batch. During serial introduction, these edges may still concern
vertices not yet arrived. No other positives can involve these vertices. -/
def PartialPositive (E : DeferredEvidence V) (A S : Finset V) (xs : List V) : Prop :=
  E.present ⊆ rootEdgeSet A ∪ (xs.toFinset.biUnion fun x => ridgeBundle x S)

omit [Fintype V] in
theorem PartialPositive.singleton_fresh {E : DeferredEvidence V} {A S : Finset V}
    {x : V} {xs : List V} (h : PartialPositive E A S (x::xs))
    (hx : x ∉ A) (hS : S ⊆ A) (_hnew : ∀ z ∈ xs,z∉A) :
    ∀ y ∈ A \ S, y≠x ∧ s(x,y) ∉ E.present := by
  intro y hy
  obtain ⟨hyA,hyS⟩ := mem_sdiff.1 hy
  have hyx : y≠x := fun he => hx (he ▸ hyA)
  refine ⟨hyx,?_⟩
  intro he
  rcases mem_union.1 (h he) with he | he
  · exact hx ((rootEdgeSet_mem_iff A x y).1 he).1
  · obtain ⟨z,hz,he⟩ := mem_biUnion.1 he
    obtain ⟨w,hw,he⟩ := mem_image.1 he
    simp at he
    rcases he with he | he
    · exact hyS (he.2 ▸ hw)
    · exact hx (he.2 ▸ hS hw)

omit [Fintype V] in
theorem PartialPositive.after_singletons (G : SimpleGraph V)
    {E : DeferredEvidence V} {A S : Finset V} {x : V} {xs : List V}
    (h : PartialPositive E A S (x::xs)) (hx : x ∉ A) (hS : S ⊆ A) :
    PartialPositive (recordTranscript E ((singletonBatch x (A \ S).toList).transcript G))
      (insert x A) S xs := by
  unfold PartialPositive
  rw [recordTranscript_present,forced_singletonBatch,eval_singletonBatch,toList_toFinset]
  intro e he
  rcases mem_union.1 he with he | he
  · rcases mem_union.1 (h he) with he | he
    · exact mem_union_left _ (rootEdgeSet_mono (subset_insert x A) he)
    · have hSplit : (x::xs).toFinset.biUnion (fun x => ridgeBundle x S) =
          ridgeBundle x S ∪ xs.toFinset.biUnion (fun x => ridgeBundle x S) := by simp
      rw [hSplit] at he
      rcases mem_union.1 he with he | he
      · obtain ⟨y,hy,rfl⟩ := mem_image.1 he
        exact mem_union_left _ ((rootEdgeSet_mem_iff _ x y).2
          ⟨mem_insert_self _ _,mem_insert_of_mem (hS hy),fun he => hx (he ▸ hS hy)⟩)
      · exact mem_union_right _ he
  · obtain ⟨y,hy,rfl⟩ := mem_image.1 (mem_filter.1 he).1
    have hyA := (mem_sdiff.1 hy).1
    exact mem_union_left _ ((rootEdgeSet_mem_iff _ x y).2
      ⟨mem_insert_self _ _,mem_insert_of_mem hyA,fun he => hx (he ▸ hyA)⟩)

omit [Fintype V] in
theorem traceValid_introduceCandidates (G : SimpleGraph V) (E : DeferredEvidence V)
    (S A : Finset V) (xs : List V) (K : Finset (Sym2 V))
    (hS : S ⊆ A) (hxs : xs.Nodup) (hnew : ∀ x ∈ xs, x ∉ A)
    (hpos : PartialPositive E A S xs) :
    TraceValid E ((introduceCandidates S xs A K).transcript G) := by
  induction xs generalizing E A K with
  | nil => trivial
  | cons x xs ih =>
    have hx := hnew x List.mem_cons_self
    have hxs' := List.nodup_cons.1 hxs
    have hnew' : ∀ y ∈ xs, y ∉ A := fun y hy => hnew y (List.mem_cons_of_mem _ hy)
    unfold introduceCandidates
    apply traceValid_bind
    · exact traceValid_singletonBatch G E x _ (nodup_toList _)
        (fun y hy => hpos.singleton_fresh hx hS hnew' y (mem_toList.1 hy))
    · apply ih _ _ _ (hS.trans (subset_insert _ _)) hxs'.2
      · intro y hy h
        rcases mem_insert.1 h with he | hA
        · exact hxs'.1 (he ▸ hy)
        · exact hnew' y hy hA
      · exact hpos.after_singletons G hx hS

/-- The actual ridge-test program's entire realized history has valid fresh
marked singleton queries, with initial positive evidence internal to arrivals. -/
theorem traceValid_test (G : SimpleGraph V) (E : DeferredEvidence V)
    (state : CliqueBreadthState V) (S : Finset V) (hS : S ⊆ state.arrived)
    (hE : E.present = knownInternal G state.arrived) :
    TraceValid E (((CliqueOracleState.ofActual G state).test S).transcript G) := by
  unfold CliqueOracleState.test
  simp only [CliqueOracleState.ofActual]
  apply traceValid_bind
  · exact traceValid_candidateBatch G E S _
      (fun x hx h => (mem_sdiff.1 (mem_toList.1 hx)).2 (hS h))
  · rw [eval_candidateBatch_outside]
    apply traceValid_bind
    · apply traceValid_introduceCandidates G _ S state.arrived _ _ hS (nodup_toList _)
      · intro x hx
        exact ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).1
      · unfold PartialPositive
        rw [recordTranscript_present,forced_candidateBatch,eval_candidateBatch_outside,toList_toFinset,hE]
        exact union_subset_union (knownInternal_subset_rootEdgeSet G _) subset_rfl
    · trivial


theorem traceValid_testList (G : SimpleGraph V) (E : DeferredEvidence V)
    (state : CliqueBreadthState V) (l : List (Finset V))
    (hsub : ∀ S ∈ l, S ⊆ state.arrived) (hE : E.present = knownInternal G state.arrived) :
    TraceValid E ((CliqueOracleState.testList l (CliqueOracleState.ofActual G state)).transcript G) ∧
    (recordTranscript E ((CliqueOracleState.testList l (CliqueOracleState.ofActual G state)).transcript G)).present =
      knownInternal G (state.testList G l).arrived := by
  induction l generalizing state E with
  | nil => exact ⟨True.intro,hE⟩
  | cons S l ih =>
    have hS := hsub S List.mem_cons_self
    have hsub' : ∀ T ∈ l, T ⊆ (state.test G S).arrived :=
      fun T hT => (hsub T (List.mem_cons_of_mem _ hT)).trans (state.arrived_subset_test G S)
    have hE' := recordTranscript_test_present G E state S hS hE
    have hh := ih (recordTranscript E (((CliqueOracleState.ofActual G state).test S).transcript G))
      (state.test G S) hsub' hE'
    simp only [CliqueOracleState.testList,transcript_bind,recordTranscript_append,
      CliqueOracleState.eval_test G state S hS,traceValid_append,CliqueBreadthState.testList]
    exact ⟨⟨traceValid_test G E state S hS hE,hh.1⟩,hh.2⟩

theorem traceValid_round (G : SimpleGraph V) (E : DeferredEvidence V)
    (state : CliqueBreadthState V) (d : ℕ) (hE : E.present = knownInternal G state.arrived) :
    TraceValid E (((CliqueOracleState.ofActual G state).round d).transcript G) ∧
    (recordTranscript E (((CliqueOracleState.ofActual G state).round d).transcript G)).present =
      knownInternal G (state.round G d).arrived := by
  simp only [CliqueOracleState.round,CliqueOracleState.ofActual,CliqueBreadthState.pending,
    discoveredRidges_knownInternal]
  exact traceValid_testList G E state _ (fun S hS =>
    discoveredRidges_subset_arrived (mem_sdiff.1 (mem_toList.1 hS)).1) hE

/-- The root evidence is all its clique edges. -/
def rootEvidence (root : Finset V) : DeferredEvidence V := ⟨rootEdgeSet root,∅⟩

omit [Fintype V] in
theorem rootEvidence_loopless (root : Finset V) : (rootEvidence root).loopless := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    exact fun h => ((rootEdgeSet_mem_iff root x y).1 he).2.2 (Sym2.mk_isDiag_iff.1 h)

omit [Fintype V] in
theorem mem_rootEvidence_iff (G : SimpleGraph V) (root : Finset V) :
    G ∈ (rootEvidence root).event ↔ G.IsClique (root : Set V) := by
  change (G ∈ bundleSuccess (rootEdgeSet root) ∩ failedBundles id ∅) ↔ _
  simp only [Set.mem_inter_iff,failedBundles,Set.mem_ofPred_eq,notMem_empty,IsEmpty.forall_iff,
    implies_true,and_true]
  constructor
  · intro h x hx y hy hn
    exact (mem_edgeSet G).1 (h _ ((rootEdgeSet_mem_iff root x y).2 ⟨hx,hy,hn⟩))
  · intro h e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hx,hy,hn⟩ := (rootEdgeSet_mem_iff root x y).1 he
      exact (mem_edgeSet G).2 (h hx hy hn)

/-- Every actual full breadth run has fresh exceptional singleton requests,
and its final forced positive evidence is exactly the exposed internal graph. -/
theorem traceValid_runCliqueOracle (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) (L : ℕ) :
    TraceValid (rootEvidence root) ((runCliqueOracle d root L).transcript G) ∧
    (recordTranscript (rootEvidence root) ((runCliqueOracle d root L).transcript G)).present =
      knownInternal G (runCliqueBreadth G d root L).arrived := by
  induction L with
  | zero => exact ⟨True.intro,(knownInternal_root G root hroot).symm⟩
  | succ L ih =>
    have hh := traceValid_round G
      (recordTranscript (rootEvidence root) ((runCliqueOracle d root L).transcript G))
      (runCliqueBreadth G d root L) d ih.2
    simp only [runCliqueOracle,transcript_bind,recordTranscript_append,
      eval_runCliqueOracle G d root hroot L,traceValid_append,runCliqueBreadth]
    exact ⟨⟨ih.1,hh.1⟩,hh.2⟩

end TopComb.RandomGraph

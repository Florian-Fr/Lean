module

public import TopComb.Probability.RandomGraph.DeferredOrdinaryChildren

@[expose] public section

/-! # The exceptional older-edge budget equals the actual marked oracle hits -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem hits_candidateBatch (G : SimpleGraph V) (S : Finset V) (l : List V) :
    (candidateBatch S l).hits G = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : G ∈ bundleSuccess (ridgeBundle x S) <;>
      simp [candidateBatch,BundleProgram.hits,BundleProgram.hits_bind,
        ih,h]

omit [Fintype V] in
theorem hits_singletonBatch_eq_card_filter (G : SimpleGraph V) (x : V)
    (l : List V) (hl : l.Nodup) :
    (singletonBatch x l).hits G = (l.toFinset.filter (G.Adj x)).card := by
  induction l with
  | nil => simp [singletonBatch,BundleProgram.hits]
  | cons y l ih =>
    obtain ⟨hy,hl'⟩ := List.nodup_cons.1 hl
    have hnot : y ∉ l.toFinset.filter (G.Adj x) := by
      simp [hy]
    by_cases h : G.Adj x y <;>
      simp [singletonBatch,BundleProgram.hits,BundleProgram.hits_bind,
        ih hl',bundleSuccess,h,filter_insert,hnot,add_comm]

namespace ArrivalRanks

variable {G : SimpleGraph V} {d : ℕ} {root A : Finset V}

/-- Number of older-neighbor edges other than the prescribed parent edges. -/
def extraTotal (C : ArrivalRanks G d root A) : ℕ :=
  ∑ x ∈ A \ root, (C.olderNeighbors x \ C.parent x).card

omit [Fintype V] in
theorem extraTotal_cast {A B : Finset V} (h : A=B) (C : ArrivalRanks G d root A) :
    (h ▸ C : ArrivalRanks G d root B).extraTotal = C.extraTotal := by subst B; rfl

theorem extraTotal_initial (G : SimpleGraph V) (d : ℕ) (root : Finset V) :
    (ArrivalRanks.initial G d root).extraTotal = 0 := by simp [extraTotal]

omit [Fintype V] in
theorem olderNeighbors_insert_new (C : ArrivalRanks G d root A)
    (x : V) (S : Finset V) (hx : x ∉ A) (hS : S ⊆ A) (hcard : S.card=d)
    (hcl : G.IsClique (↑(Insert.insert x S) : Set V)) :
    (C.insert G d root A S x hx hS hcard hcl).olderNeighbors x = A.filter (G.Adj x) := by
  ext y
  simp only [olderNeighbors,ArrivalRanks.insert,mem_filter]
  by_cases hy : y=x
  · simp [hy]
  · simp [hy]
    exact fun hy _ => C.rank_bound _ hy

omit [Fintype V] in
theorem olderNeighbors_insert_old (C : ArrivalRanks G d root A)
    (x : V) (S : Finset V) (hx : x ∉ A) (hS : S ⊆ A) (hcard : S.card=d)
    (hcl : G.IsClique (↑(Insert.insert x S) : Set V)) (z : V) (hz : z ∈ A) :
    (C.insert G d root A S x hx hS hcard hcl).olderNeighbors z = C.olderNeighbors z := by
  ext y
  have hzx : z ≠ x := fun he => hx (he ▸ hz)
  simp only [olderNeighbors,ArrivalRanks.insert,mem_filter,ite_eq_right hzx]
  by_cases hy : y=x
  · have hb := C.rank_bound z hz
    simp [hy,hx,show ¬ A.card+1 < C.rank z by omega]
  · simp [hy]

omit [Fintype V] in
theorem extraTotal_insert (C : ArrivalRanks G d root A)
    (x : V) (S : Finset V) (hx : x ∉ A) (hS : S ⊆ A) (hcard : S.card=d)
    (hcl : G.IsClique (↑(Insert.insert x S) : Set V)) :
    (C.insert G d root A S x hx hS hcard hcl).extraTotal =
      C.extraTotal + ((A \ S).filter (G.Adj x)).card := by
  have hxr : x ∉ root := fun hr => hx (C.root_subset hr)
  have hset : Insert.insert x A \ root = Insert.insert x (A \ root) := by
    ext y
    by_cases hy : y=x
    · subst y; simp [hxr]
    · simp [hy]
  have hn : x ∉ A \ root := by simp [hx]
  unfold extraTotal
  rw [hset,sum_insert hn,olderNeighbors_insert_new]
  have hp : (C.insert G d root A S x hx hS hcard hcl).parent x=S := by simp [ArrivalRanks.insert]
  rw [hp]
  have hfil : A.filter (G.Adj x) \ S = (A \ S).filter (G.Adj x) := by ext y; simp; tauto
  rw [hfil,add_comm]
  congr 1
  apply sum_congr rfl
  intro y hy
  have hyA := (mem_sdiff.1 hy).1
  have hne : y ≠ x := fun he => hx (he ▸ hyA)
  rw [olderNeighbors_insert_old C x S hx hS hcard hcl y hyA]
  simp [ArrivalRanks.insert,hne]

omit [Fintype V] in
/-- A whole serial candidate introduction sequence realizes exactly the
exceptional singleton hits in its ordered rank certificate. -/
theorem introduce_exists (C : ArrivalRanks G d root A) (S : Finset V) (xs : List V)
    (E : Finset (Sym2 V)) (hS : S ⊆ A) (hc : S.card=d) (hcl : G.IsClique (S : Set V))
    (hxs : xs.Nodup) (hnew : ∀ x ∈ xs, x ∉ A)
    (hs : ∀ x ∈ xs, G ∈ bundleSuccess (ridgeBundle x S)) :
    ∃ C' : ArrivalRanks G d root (A ∪ xs.toFinset),
      C'.extraTotal = C.extraTotal + (introduceCandidates S xs A E).hits G := by
  induction xs generalizing A E with
  | nil =>
    have he : A=A ∪ ([] : List V).toFinset := by simp
    refine ⟨he ▸ C,?_⟩
    rw [extraTotal_cast he C]
    simp [introduceCandidates,BundleProgram.hits]
  | cons x xs ih =>
    have hx := hnew x List.mem_cons_self
    have hcl' := clique_insert_of_candidate G S x hcl (hs x List.mem_cons_self)
    let Cx := C.insert G d root A S x hx hS hc hcl'
    obtain ⟨C',hC'⟩ := ih Cx
      (E ∪ ridgeBundle x S ∪ (singletonBatch x (A \ S).toList).eval G)
      (hS.trans (subset_insert x A)) (List.nodup_cons.1 hxs).2
      (fun y hy => by
        intro h
        rcases mem_insert.1 h with he | hyA
        · exact (List.nodup_cons.1 hxs).1 (he ▸ hy)
        · exact hnew y (List.mem_cons_of_mem _ hy) hyA)
      (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hset : Insert.insert x A ∪ xs.toFinset = A ∪ (x::xs).toFinset := by ext y; simp
    -- Reindex the certificate along this finite-set equality.
    refine ⟨hset ▸ C',?_⟩
    have htransport : (hset ▸ C' : ArrivalRanks G d root (A ∪ (x::xs).toFinset)).extraTotal =
        C'.extraTotal := extraTotal_cast hset C'
    rw [htransport,hC']
    simp only [introduceCandidates,BundleProgram.hits_bind,
      hits_singletonBatch_eq_card_filter G x _ (nodup_toList _),toList_toFinset]
    rw [show Cx.extraTotal = _ from C.extraTotal_insert x S hx hS hc hcl']
    omega

/-- The certificate and actual hit count agree at every completed ridge test. -/
theorem test_exists_hits (C : ArrivalRanks G d root A) (S : Finset V)
    (state : CliqueBreadthState V) (hA : state.arrived=A)
    (hS : S ⊆ A) (hc : S.card=d) (hcl : G.IsClique (S : Set V)) :
    ∃ C' : ArrivalRanks G d root (state.test G S).arrived,
      C'.extraTotal = C.extraTotal + ((CliqueOracleState.ofActual G state).test S).hits G := by
  subst A
  let B := ridgeArrivals G state.arrived S
  obtain ⟨C',hC'⟩ := C.introduce_exists S B.toList (knownInternal G state.arrived)
    hS hc hcl (nodup_toList _)
    (fun x hx => ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).1)
    (fun x hx => (mem_bundleSuccess_ridgeBundle_iff G x S).2
      ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).2)
  have hset : state.arrived ∪ B.toList.toFinset = (state.test G S).arrived := by
    simp [CliqueBreadthState.test,B]
  refine ⟨hset ▸ C',?_⟩
  have ht : (hset ▸ C' : ArrivalRanks G d root (state.test G S).arrived).extraTotal =
      C'.extraTotal := extraTotal_cast hset C'
  rw [ht,hC']
  simp [CliqueOracleState.test,CliqueOracleState.ofActual,BundleProgram.hits_bind,
    hits_candidateBatch,eval_candidateBatch_outside,BundleProgram.hits,B]


theorem testList_exists_hits (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (state : CliqueBreadthState V) (l : List (Finset V))
    (C : ArrivalRanks G d root state.arrived)
    (hl : ∀ S ∈ l, S ⊆ state.arrived ∧ S.card=d ∧ G.IsClique (S : Set V)) :
    ∃ C' : ArrivalRanks G d root (state.testList G l).arrived,
      C'.extraTotal = C.extraTotal +
        (CliqueOracleState.testList l (CliqueOracleState.ofActual G state)).hits G := by
  induction l generalizing state with
  | nil => exact ⟨C,by change C.extraTotal = C.extraTotal + 0; omega⟩
  | cons S l ih =>
    obtain ⟨hS,hcard,hcl⟩ := hl S List.mem_cons_self
    obtain ⟨C',hC'⟩ := C.test_exists_hits S state rfl hS hcard hcl
    have hsub : ∀ T ∈ l, T ⊆ (state.test G S).arrived ∧ T.card=d ∧ G.IsClique (T : Set V) := by
      intro T hT
      obtain ⟨hs,hc,hcl⟩ := hl T (List.mem_cons_of_mem _ hT)
      exact ⟨hs.trans (state.arrived_subset_test G S),hc,hcl⟩
    obtain ⟨C'',hC''⟩ := ih (state.test G S) C' hsub
    change ∃ C'' : ArrivalRanks G d root (state.testList G (S::l)).arrived, _
    refine ⟨C'',?_⟩
    change C''.extraTotal = C.extraTotal + _
    rw [hC'',hC']
    simp only [CliqueOracleState.testList,BundleProgram.hits_bind,
      CliqueOracleState.eval_test G state S hS]
    omega

/-- The rank certificate of an actual run has exactly as many extra older
edges as marked successful singleton queries in the actual oracle program. -/
theorem runCliqueBreadth_exists_hits (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) (L : ℕ) :
    ∃ C : ArrivalRanks G d root (runCliqueBreadth G d root L).arrived,
      C.extraTotal = (runCliqueOracle d root L).hits G := by
  induction L with
  | zero => exact ⟨ArrivalRanks.initial G d root, extraTotal_initial G d root⟩
  | succ L ih =>
    obtain ⟨C,hC⟩ := ih
    let state := runCliqueBreadth G d root L
    have hsub : ∀ S ∈ (state.pending G d).toList,
        S ⊆ state.arrived ∧ S.card=d ∧ G.IsClique (S : Set V) := by
      intro S hS
      have h := (mem_sdiff.1 (mem_toList.1 hS)).1
      exact ⟨discoveredRidges_subset_arrived h,discoveredRidges_card_clique G d _ S h⟩
    obtain ⟨C',hC'⟩ := testList_exists_hits G d root state (state.pending G d).toList C hsub
    refine ⟨C',?_⟩
    change C'.extraTotal = _
    rw [hC',hC]
    simp only [runCliqueOracle,BundleProgram.hits_bind,eval_runCliqueOracle G d root hroot L,
      CliqueOracleState.round,CliqueOracleState.ofActual,CliqueBreadthState.pending,
      discoveredRidges_knownInternal]
    rfl

end ArrivalRanks

end TopComb.RandomGraph

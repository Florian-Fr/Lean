module

public import TopComb.Probability.RandomGraph.DeferredForestAddress

/-!
# Round-certified arrivals and the older-facet witness

The ridge test list of a breadth round is frozen at its start. The
ordinary arrival certificate can therefore simultaneously retain the
original rank and parent order, a round label strictly increasing along
parent incidences, and a containing d-face of every parent ridge that
already existed before the arrival round. The same certificate counts
exactly the extra older-edge hits in the oracle history.
-/

@[expose] public section
noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A serial rank certificate enriched with the original breadth-round
labels and an earlier containing facet for each tested parent ridge. -/
structure ArrivalRoundRanks (G : SimpleGraph V) (d : ℕ) (root A : Finset V) (L : ℕ)
    extends ArrivalRanks G d root A where
  /-- The round in which a vertex arrives. -/
  round : V → ℕ
  round_bound : ∀ x ∈ A, round x ≤ L
  round_zero : ∀ x ∈ A, round x = 0 ↔ x ∈ root
  parent_round_earlier : ∀ x ∈ A, x ∉ root → ∀ y ∈ parent x, round y < round x
  earlierFacet : ∀ x ∈ A, x ∉ root → ∃ U : Finset V,
    U ⊆ A ∧ U.card = d+1 ∧ G.IsClique (U : Set V) ∧ parent x ⊆ U ∧
      ∀ y ∈ U, rank y < rank x ∧ round y < round x

namespace ArrivalRoundRanks

variable {G : SimpleGraph V} {d L : ℕ} {root A : Finset V}

/-- Initial vertices all lie in round zero. -/
def initial (G : SimpleGraph V) (d : ℕ) (root : Finset V) :
    ArrivalRoundRanks G d root root 0 where
  toArrivalRanks := ArrivalRanks.initial G d root
  round := fun _ => 0
  round_bound := by simp
  round_zero := by simp
  parent_round_earlier := by intro x hx hn; exact (hn hx).elim
  earlierFacet := by intro x hx h; exact (h hx).elim

/-- Start the next round without changing any existing labels. -/
def nextRound (C : ArrivalRoundRanks G d root A L) :
    ArrivalRoundRanks G d root A (L+1) where
  toArrivalRanks := C.toArrivalRanks
  round := C.round
  round_bound := fun x hx => Nat.le_succ_of_le (C.round_bound x hx)
  round_zero := C.round_zero
  parent_round_earlier := C.parent_round_earlier
  earlierFacet := C.earlierFacet

/-- One new arrival in the current positive round. The containing
facet of its parent ridge uses only vertices from earlier rounds. -/
def insertArrival (C : ArrivalRoundRanks G d root A L) (hL : 0 < L)
    (x : V) (S U : Finset V) (hx : x ∉ A) (hU : U ⊆ A) (hS : S ⊆ U)
    (hUcard : U.card = d+1) (hSCard : S.card=d) (hUclique : G.IsClique (U : Set V))
    (hEarlier : ∀ y ∈ U, C.round y < L)
    (hxclique : G.IsClique (↑(Insert.insert x S) : Set V)) :
    ArrivalRoundRanks G d root (Insert.insert x A) L where
  toArrivalRanks := C.toArrivalRanks.insert G d root A S x hx (hS.trans hU) hSCard hxclique
  round y := if y=x then L else C.round y
  round_bound := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · have hn : y ≠ x := fun he => hx (he ▸ hy)
      simp [hn,C.round_bound y hy]
  round_zero := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp [hL.ne']
      exact fun h => hx (C.root_subset h)
    · have hn : y ≠ x := fun he => hx (he ▸ hy)
      simpa [hn] using C.round_zero y hy
  parent_round_earlier := by
    intro y hy hyr z hz
    by_cases hyx : y=x
    · subst y
      change z ∈ (if x=x then S else C.parent x) at hz
      simp only [ite_true] at hz
      have hzU := hS hz
      have hzx : z ≠ x := fun he => hx (he ▸ hU hzU)
      simp [hzx]
      exact hEarlier z hzU
    · have hyA := (mem_insert.mp hy).resolve_left hyx
      change z ∈ (if y=x then S else C.parent y) at hz
      simp only [ite_eq_right hyx] at hz
      have hzA := C.parent_subset y hyA hyr hz
      have hzx : z ≠ x := fun he => hx (he ▸ hzA)
      simpa [hyx,hzx] using C.parent_round_earlier y hyA hyr z hz
  earlierFacet := by
    intro y hy hyr
    by_cases hyx : y=x
    · subst y
      refine ⟨U,hU.trans (subset_insert _ _),hUcard,hUclique,?_,?_⟩
      · simpa [ArrivalRanks.insert] using hS
      · intro z hz
        have hzx : z ≠ x := fun he => hx (he ▸ hU hz)
        simp [ArrivalRanks.insert,hzx,C.rank_bound z (hU hz),hEarlier z hz]
    · have hyA := (mem_insert.mp hy).resolve_left hyx
      obtain ⟨P,hP,hpc,hpcl,hs,he⟩ := C.earlierFacet y hyA hyr
      refine ⟨P,hP.trans (subset_insert _ _),hpc,hpcl,?_,?_⟩
      · simpa [ArrivalRanks.insert,hyx] using hs
      · intro z hz
        have hzx : z ≠ x := fun h => hx (h ▸ hP hz)
        simpa [ArrivalRanks.insert,hyx,hzx] using he z hz

omit [Fintype V] in
/-- Inserting one arrival preserves every prior rank, parent and round.
This is the stability used when assigning addresses before a new ridge
is tested. -/
theorem insertArrival_old (C : ArrivalRoundRanks G d root A L) (hL : 0 < L)
    (x : V) (S U : Finset V) (hx : x ∉ A) (hU : U ⊆ A) (hS : S ⊆ U)
    (hUcard : U.card = d+1) (hSCard : S.card=d) (hUclique : G.IsClique (U : Set V))
    (hEarlier : ∀ y ∈ U, C.round y < L)
    (hxclique : G.IsClique (↑(Insert.insert x S) : Set V)) :
    let C' := C.insertArrival hL x S U hx hU hS hUcard hSCard hUclique hEarlier hxclique
    ∀ y ∈ A, C'.rank y = C.rank y ∧ C'.parent y = C.parent y ∧ C'.round y = C.round y := by
  intro C' y hy
  have he : y ≠ x := fun h => hx (h ▸ hy)
  simp [C',insertArrival,ArrivalRanks.insert,he]

omit [Fintype V] in
/-- Transport along a change of the finite set index preserves the
entire round certificate. -/
theorem cast_extraTotal {B : Finset V} (he : A = B) (C : ArrivalRoundRanks G d root A L) :
    (he ▸ C : ArrivalRoundRanks G d root B L).toArrivalRanks.extraTotal =
      C.toArrivalRanks.extraTotal := by subst B; rfl

omit [Fintype V] in
theorem cast_labels {B : Finset V} (he : A = B) (C : ArrivalRoundRanks G d root A L)
    (y : V) :
    (he ▸ C : ArrivalRoundRanks G d root B L).rank y = C.rank y ∧
    (he ▸ C : ArrivalRoundRanks G d root B L).parent y = C.parent y ∧
    (he ▸ C : ArrivalRoundRanks G d root B L).round y = C.round y := by subst B; exact ⟨rfl,rfl,rfl⟩

omit [Fintype V] in
/-- Serialized introductions at a fixed ridge extend all three
labels and count exactly the successful exceptional singleton queries. -/
theorem introduce_exists_hits (C : ArrivalRoundRanks G d root A L) (hL : 0 < L)
    (S U : Finset V) (xs : List V) (E : Finset (Sym2 V))
    (hU : U ⊆ A) (hS : S ⊆ U) (hUcard : U.card = d+1) (hc : S.card=d)
    (hcl : G.IsClique (U : Set V)) (hEarlier : ∀ y ∈ U, C.round y < L)
    (hxs : xs.Nodup) (hnew : ∀ x ∈ xs, x ∉ A)
    (hs : ∀ x ∈ xs, G ∈ bundleSuccess (ridgeBundle x S)) :
    ∃ C' : ArrivalRoundRanks G d root (A ∪ xs.toFinset) L,
      C'.toArrivalRanks.extraTotal = C.toArrivalRanks.extraTotal +
        (introduceCandidates S xs A E).hits G ∧
      ∀ y ∈ A, C'.rank y = C.rank y ∧ C'.parent y = C.parent y ∧ C'.round y = C.round y := by
  induction xs generalizing A E with
  | nil =>
    have he : A=A ∪ ([] : List V).toFinset := by simp
    refine ⟨he ▸ C,?_,?_⟩
    · rw [cast_extraTotal he C]
      simp [introduceCandidates,BundleProgram.hits]
    · exact fun y _ => cast_labels he C y
  | cons x xs ih =>
    have hx := hnew x List.mem_cons_self
    have hScl : G.IsClique (S : Set V) := hcl.subset (Finset.coe_subset.mpr hS)
    have hcl' := clique_insert_of_candidate G S x hScl (hs x List.mem_cons_self)
    let Cx := C.insertArrival hL x S U hx hU hS hUcard hc hcl hEarlier hcl'
    have hOld := C.insertArrival_old hL x S U hx hU hS hUcard hc hcl hEarlier hcl'
    obtain ⟨C',hC',hOld'⟩ := ih Cx
      (E ∪ ridgeBundle x S ∪ (singletonBatch x (A \ S).toList).eval G)
      (hU.trans (subset_insert _ _))
      (fun y hy => by rw [(hOld y (hU hy)).2.2]; exact hEarlier y hy)
      (List.nodup_cons.1 hxs).2
      (fun y hy => by
        intro h
        rcases mem_insert.1 h with he | hyA
        · exact (List.nodup_cons.1 hxs).1 (he ▸ hy)
        · exact hnew y (List.mem_cons_of_mem _ hy) hyA)
      (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hset : Insert.insert x A ∪ xs.toFinset = A ∪ (x::xs).toFinset := by ext y; simp
    refine ⟨hset ▸ C',?_,?_⟩
    · rw [cast_extraTotal hset C',hC']
      simp only [introduceCandidates,BundleProgram.hits_bind,
        hits_singletonBatch_eq_card_filter G x _ (nodup_toList _),toList_toFinset]
      rw [show Cx.toArrivalRanks.extraTotal = _ from C.toArrivalRanks.extraTotal_insert x S hx
        (hS.trans hU) hc hcl']
      omega
    · intro y hy
      have e₁ := cast_labels hset C' y
      have e₂ := hOld' y (mem_insert_of_mem hy)
      have e₃ := hOld y hy
      exact ⟨e₁.1.trans (e₂.1.trans e₃.1),e₁.2.1.trans (e₂.2.1.trans e₃.2.1),
        e₁.2.2.trans (e₂.2.2.trans e₃.2.2)⟩

/-- One completed ridge test, preserving the earlier labels and the
hit count. Its parent ridge was in a facet of the preceding round. -/
theorem test_exists_hits (C : ArrivalRoundRanks G d root A L) (hL : 0 < L)
    (S U : Finset V) (state : CliqueBreadthState V) (hA : state.arrived=A)
    (hU : U ⊆ A) (hS : S ⊆ U) (hUcard : U.card=d+1) (hc : S.card=d)
    (hcl : G.IsClique (U : Set V)) (hEarlier : ∀ y ∈ U, C.round y < L) :
    ∃ C' : ArrivalRoundRanks G d root (state.test G S).arrived L,
      C'.toArrivalRanks.extraTotal = C.toArrivalRanks.extraTotal +
        ((CliqueOracleState.ofActual G state).test S).hits G ∧
      ∀ y ∈ A, C'.rank y = C.rank y ∧ C'.parent y = C.parent y ∧ C'.round y = C.round y := by
  subst A
  let B := ridgeArrivals G state.arrived S
  obtain ⟨C',hC',hOld⟩ := C.introduce_exists_hits hL S U B.toList (knownInternal G state.arrived)
    hU hS hUcard hc hcl hEarlier (nodup_toList _)
    (fun x hx => ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).1)
    (fun x hx => (mem_bundleSuccess_ridgeBundle_iff G x S).2
      ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).2)
  have hset : state.arrived ∪ B.toList.toFinset = (state.test G S).arrived := by
    simp [CliqueBreadthState.test,B]
  refine ⟨hset ▸ C',?_,?_⟩
  · rw [cast_extraTotal hset C',hC']
    simp [CliqueOracleState.test,CliqueOracleState.ofActual,BundleProgram.hits_bind,
      hits_candidateBatch,eval_candidateBatch_outside,BundleProgram.hits,B]
  · intro y hy
    have e₁ := cast_labels hset C' y
    have e₂ := hOld y hy
    exact ⟨e₁.1.trans e₂.1,e₁.2.1.trans e₂.2.1,e₁.2.2.trans e₂.2.2⟩

/-- Test a frozen list of ridges whose containing facets all existed
before the current round. Each previous rank, parent and round is stable. -/
theorem testList_exists_hits (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (state : CliqueBreadthState V) (l : List (Finset V))
    (C : ArrivalRoundRanks G d root state.arrived L) (hL : 0 < L)
    (hl : ∀ S ∈ l, S.card=d ∧ ∃ U : Finset V,
      U ⊆ state.arrived ∧ U.card=d+1 ∧ G.IsClique (U : Set V) ∧ S ⊆ U ∧
      ∀ y ∈ U, C.round y < L) :
    ∃ C' : ArrivalRoundRanks G d root (state.testList G l).arrived L,
      C'.toArrivalRanks.extraTotal = C.toArrivalRanks.extraTotal +
        (CliqueOracleState.testList l (CliqueOracleState.ofActual G state)).hits G ∧
      ∀ y ∈ state.arrived, C'.rank y = C.rank y ∧ C'.parent y = C.parent y ∧
        C'.round y = C.round y := by
  induction l generalizing state with
  | nil => exact ⟨C,by change C.toArrivalRanks.extraTotal = C.toArrivalRanks.extraTotal + 0; omega,
      fun _ _ => ⟨rfl,rfl,rfl⟩⟩
  | cons S l ih =>
    obtain ⟨hc,U,hU,hUcard,hcl,hS,hEarlier⟩ := hl S List.mem_cons_self
    obtain ⟨C',hC',hOld⟩ := C.test_exists_hits hL S U state rfl hU hS hUcard hc hcl hEarlier
    have hsub : ∀ T ∈ l, T.card=d ∧ ∃ U : Finset V,
        U ⊆ (state.test G S).arrived ∧ U.card=d+1 ∧ G.IsClique (U : Set V) ∧ T ⊆ U ∧
        ∀ y ∈ U, C'.round y < L := by
      intro T hT
      obtain ⟨hc',P,hP,hpc,hpcl,ht,hp⟩ := hl T (List.mem_cons_of_mem _ hT)
      refine ⟨hc',P,hP.trans (state.arrived_subset_test G S),hpc,hpcl,ht,?_⟩
      intro y hy
      rw [(hOld y (hP hy)).2.2]
      exact hp y hy
    obtain ⟨C'',hC'',hOld'⟩ := ih (state.test G S) C' hsub
    refine ⟨C'',?_,?_⟩
    · change C''.toArrivalRanks.extraTotal = C.toArrivalRanks.extraTotal + _
      rw [hC'',hC']
      simp only [CliqueOracleState.testList,BundleProgram.hits_bind,
        CliqueOracleState.eval_test G state S (hS.trans hU)]
      omega
    · intro y hy
      have e₁ := hOld y hy
      have e₂ := hOld' y (state.arrived_subset_test G S hy)
      exact ⟨e₂.1.trans e₁.1,e₂.2.1.trans e₁.2.1,e₂.2.2.trans e₁.2.2⟩

/-- A single certificate for actual breadth exploration simultaneously
proves the round bounds, earlier containing facets, and counts exactly
every exceptional older-edge hit of the actual oracle program. -/
theorem runCliqueBreadth_exists_round_hits (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) (L : ℕ) :
    ∃ C : ArrivalRoundRanks G d root (runCliqueBreadth G d root L).arrived L,
      C.toArrivalRanks.extraTotal = (runCliqueOracle d root L).hits G := by
  induction L with
  | zero => exact ⟨initial G d root,ArrivalRanks.extraTotal_initial G d root⟩
  | succ L ih =>
    obtain ⟨C,hC⟩ := ih
    let state := runCliqueBreadth G d root L
    let C₀ := C.nextRound
    have hl : ∀ S ∈ (state.pending G d).toList, S.card=d ∧ ∃ U : Finset V,
      U ⊆ state.arrived ∧ U.card=d+1 ∧ G.IsClique (U : Set V) ∧ S ⊆ U ∧
      ∀ y ∈ U, C₀.round y < L+1 := by
      intro S hS
      have hs := (mem_sdiff.mp (mem_toList.mp hS)).1
      obtain ⟨U,hU,hSU⟩ := mem_biUnion.mp hs
      obtain ⟨hUA,hcard,hcl⟩ := (mem_discoveredFacets_iff G d _ U).mp hU
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hSU
      exact ⟨hc,U,hUA,hcard,hcl,hsub,fun y hy => Nat.lt_succ_of_le (C.round_bound y (hUA hy))⟩
    obtain ⟨C',hC',_⟩ := testList_exists_hits G d root state (state.pending G d).toList C₀
      (by omega) hl
    refine ⟨C',?_⟩
    change C'.toArrivalRanks.extraTotal = _
    rw [hC']
    change C.toArrivalRanks.extraTotal + _ = _
    rw [hC]
    simp only [runCliqueOracle,BundleProgram.hits_bind,eval_runCliqueOracle G d root hroot L,
      CliqueOracleState.round,CliqueOracleState.ofActual,CliqueBreadthState.pending,
      discoveredRidges_knownInternal]
    rfl

omit [Fintype V] in
/-- Serialized introductions at a fixed ridge extend all three
labels and count exactly the successful exceptional singleton queries. -/
theorem introduce_exists_hits_full (C : ArrivalRoundRanks G d root A L) (hL : 0 < L)
    (S U : Finset V) (xs : List V) (E : Finset (Sym2 V))
    (hU : U ⊆ A) (hS : S ⊆ U) (hUcard : U.card = d+1) (hc : S.card=d)
    (hcl : G.IsClique (U : Set V)) (hEarlier : ∀ y ∈ U, C.round y < L)
    (hxs : xs.Nodup) (hnew : ∀ x ∈ xs, x ∉ A)
    (hs : ∀ x ∈ xs, G ∈ bundleSuccess (ridgeBundle x S)) :
    ∃ C' : ArrivalRoundRanks G d root (A ∪ xs.toFinset) L,
      C'.toArrivalRanks.extraTotal = C.toArrivalRanks.extraTotal +
        (introduceCandidates S xs A E).hits G ∧
      (∀ y ∈ A, C'.rank y = C.rank y ∧ C'.parent y = C.parent y ∧ C'.round y = C.round y) ∧
      ∀ y ∈ xs, C'.parent y = S ∧ C'.round y = L := by
  induction xs generalizing A E with
  | nil =>
    have he : A=A ∪ ([] : List V).toFinset := by simp
    refine ⟨he ▸ C,?_,?_,?_⟩
    · rw [cast_extraTotal he C]
      simp [introduceCandidates,BundleProgram.hits]
    · exact fun y _ => cast_labels he C y
    · simp
  | cons x xs ih =>
    have hx := hnew x List.mem_cons_self
    have hScl : G.IsClique (S : Set V) := hcl.subset (Finset.coe_subset.mpr hS)
    have hcl' := clique_insert_of_candidate G S x hScl (hs x List.mem_cons_self)
    let Cx := C.insertArrival hL x S U hx hU hS hUcard hc hcl hEarlier hcl'
    have hOld := C.insertArrival_old hL x S U hx hU hS hUcard hc hcl hEarlier hcl'
    obtain ⟨C',hC',hOld',hNew'⟩ := ih Cx
      (E ∪ ridgeBundle x S ∪ (singletonBatch x (A \ S).toList).eval G)
      (hU.trans (subset_insert _ _))
      (fun y hy => by rw [(hOld y (hU hy)).2.2]; exact hEarlier y hy)
      (List.nodup_cons.1 hxs).2
      (fun y hy => by
        intro h
        rcases mem_insert.1 h with he | hyA
        · exact (List.nodup_cons.1 hxs).1 (he ▸ hy)
        · exact hnew y (List.mem_cons_of_mem _ hy) hyA)
      (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hset : Insert.insert x A ∪ xs.toFinset = A ∪ (x::xs).toFinset := by ext y; simp
    refine ⟨hset ▸ C',?_,?_,?_⟩
    · rw [cast_extraTotal hset C',hC']
      simp only [introduceCandidates,BundleProgram.hits_bind,
        hits_singletonBatch_eq_card_filter G x _ (nodup_toList _),toList_toFinset]
      rw [show Cx.toArrivalRanks.extraTotal = _ from C.toArrivalRanks.extraTotal_insert x S hx
        (hS.trans hU) hc hcl']
      omega
    · intro y hy
      have e₁ := cast_labels hset C' y
      have e₂ := hOld' y (mem_insert_of_mem hy)
      have e₃ := hOld y hy
      exact ⟨e₁.1.trans (e₂.1.trans e₃.1),e₁.2.1.trans (e₂.2.1.trans e₃.2.1),
        e₁.2.2.trans (e₂.2.2.trans e₃.2.2)⟩

    · intro y hy
      have e₁ := cast_labels hset C' y
      rcases List.mem_cons.mp hy with he | hy
      · subst y
        have e₂ := hOld' x (mem_insert_self _ _)
        have hp : Cx.parent x = S := by simp [Cx,insertArrival,ArrivalRanks.insert]
        have hr : Cx.round x = L := by simp [Cx,insertArrival]
        exact ⟨e₁.2.1.trans (e₂.2.1.trans hp),e₁.2.2.trans (e₂.2.2.trans hr)⟩
      · exact ⟨e₁.2.1.trans (hNew' y hy).1,e₁.2.2.trans (hNew' y hy).2⟩

/-- One completed ridge test, preserving the earlier labels and the
hit count. Its parent ridge was in a facet of the preceding round. -/
theorem test_exists_hits_full (C : ArrivalRoundRanks G d root A L) (hL : 0 < L)
    (S U : Finset V) (state : CliqueBreadthState V) (hA : state.arrived=A)
    (hU : U ⊆ A) (hS : S ⊆ U) (hUcard : U.card=d+1) (hc : S.card=d)
    (hcl : G.IsClique (U : Set V)) (hEarlier : ∀ y ∈ U, C.round y < L) :
    ∃ C' : ArrivalRoundRanks G d root (state.test G S).arrived L,
      C'.toArrivalRanks.extraTotal = C.toArrivalRanks.extraTotal +
        ((CliqueOracleState.ofActual G state).test S).hits G ∧
      (∀ y ∈ A, C'.rank y = C.rank y ∧ C'.parent y = C.parent y ∧ C'.round y = C.round y) ∧
      ∀ y ∈ ridgeArrivals G A S, C'.parent y = S ∧ C'.round y = L := by
  subst A
  let B := ridgeArrivals G state.arrived S
  obtain ⟨C',hC',hOld,hNew⟩ := C.introduce_exists_hits_full hL S U B.toList (knownInternal G state.arrived)
    hU hS hUcard hc hcl hEarlier (nodup_toList _)
    (fun x hx => ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).1)
    (fun x hx => (mem_bundleSuccess_ridgeBundle_iff G x S).2
      ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).2)
  have hset : state.arrived ∪ B.toList.toFinset = (state.test G S).arrived := by
    simp [CliqueBreadthState.test,B]
  refine ⟨hset ▸ C',?_,?_,?_⟩
  · rw [cast_extraTotal hset C',hC']
    simp [CliqueOracleState.test,CliqueOracleState.ofActual,BundleProgram.hits_bind,
      hits_candidateBatch,eval_candidateBatch_outside,BundleProgram.hits,B]
  · intro y hy
    have e₁ := cast_labels hset C' y
    have e₂ := hOld y hy
    exact ⟨e₁.1.trans e₂.1,e₁.2.1.trans e₂.2.1,e₁.2.2.trans e₂.2.2⟩

  · intro y hy
    have e₁ := cast_labels hset C' y
    have e₂ := hNew y (mem_toList.mpr hy)
    exact ⟨e₁.2.1.trans e₂.1,e₁.2.2.trans e₂.2⟩

end ArrivalRoundRanks
end TopComb.RandomGraph

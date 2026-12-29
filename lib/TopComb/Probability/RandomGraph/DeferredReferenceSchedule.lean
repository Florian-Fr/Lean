module

public import TopComb.Probability.RandomGraph.DeferredAddressedSchedule

@[expose] public section

/-! # Complete deterministic execution of the frozen breadth schedule

The reference execution uses the actual graph and always processes the
next scheduled ridge, even when a finite address is unavailable. The
guarded count-tree execution agrees whenever the online address scheme
supplies valid fresh addresses along this reference path.
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V A X : Type} [Fintype V] [DecidableEq V]

/-- The states of the exploration by rounds. -/
abbrev RefState (V A X : Type) [DecidableEq V] := AddressedRidgeState V A (AddressedBreadthData V X)

/-- Execute one actual graph ridge block independent of finite-address caps.
A fallback is used only in the reference record if no bounded address exists. -/
def referenceNext (scheme : RidgeAddressScheme V A X) (d : ℕ) (G : SimpleGraph V)
    (fallback : A) (state : RefState V A X) : Option (RefState V A X) :=
  match state.data.nextPending d state.oracle with
  | [] => none
  | S::_ =>
    let addr := (scheme.address state.data.labels S).getD (fallback,fallback)
    some (state.after (addressedBreadthPolicy d scheme) S addr.1 ((state.oracle.test S).actualPath G))

/-- Repeated reference execution, stationary after the schedule terminates. -/
def referenceRun (scheme : RidgeAddressScheme V A X) (d : ℕ) (G : SimpleGraph V)
    (fallback : A) : ℕ → RefState V A X → RefState V A X
  | 0,state => state
  | k+1,state =>
    match referenceNext scheme d G fallback state with
    | none => state
    | some next => referenceRun scheme d G fallback k next

/-- Actual scheduling invariants independent of online address choices. -/
structure ReferenceValid (G : SimpleGraph V) (d : ℕ) (state : RefState V A X) : Prop where
  known : state.oracle = CliqueOracleState.ofActual G state.oracle.breadth
  evidence : state.evidence.present = state.oracle.known
  pending_valid : ∀ S ∈ state.data.pending, S⊆state.oracle.breadth.arrived ∧ S.card=d
  pending_nodup : state.data.pending.Nodup
  pending_untested : ∀ S ∈ state.data.pending, S ∉ state.oracle.breadth.tested

omit [Fintype V] in
theorem referenceValid_initial (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) (L : ℕ) (labels : X) :
    ReferenceValid G d (addressedBreadthInitial (A := A) root L labels) := by
  constructor
  · simp [addressedBreadthInitial,CliqueOracleState.ofActual,CliqueBreadthState.initial,
      knownInternal_root G root hroot]
  · rfl
  · simp [addressedBreadthInitial]
  · simp [addressedBreadthInitial]
  · simp [addressedBreadthInitial]

omit [Fintype V] in
theorem ReferenceValid.nextPending_valid (G : SimpleGraph V) (d : ℕ)
    (state : RefState V A X) (h : ReferenceValid G d state) :
    (∀ S ∈ state.data.nextPending d state.oracle, S ⊆ state.oracle.breadth.arrived ∧ S.card=d) ∧
    (state.data.nextPending d state.oracle).Nodup ∧
    (∀ S ∈ state.data.nextPending d state.oracle, S ∉ state.oracle.breadth.tested) := by
  cases hp : state.data.pending with
  | nil =>
    by_cases hr : state.data.remaining=0
    · simp [AddressedBreadthData.nextPending,hp,hr]
    · have he : state.data.nextPending d state.oracle = (state.oracle.breadth.pending G d).toList := by
        have hk := (congrArg (addressedPending d) h.known).trans (addressedPending_actual G d _)
        simp [AddressedBreadthData.nextPending,hp,hr,hk]
      rw [he]
      refine ⟨?_,nodup_toList _,?_⟩
      · intro S hS
        have hs := (mem_sdiff.1 (mem_toList.1 hS)).1
        exact ⟨discoveredRidges_subset_arrived hs,(discoveredRidges_card_clique G d _ S hs).1⟩
      · intro S hS
        exact (mem_sdiff.1 (mem_toList.1 hS)).2
  | cons S l =>
    simp only [AddressedBreadthData.nextPending,hp,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    exact ⟨by simpa [hp] using h.pending_valid,by simpa [hp] using h.pending_nodup,
      by simpa [hp] using h.pending_untested⟩

theorem referenceNext_valid (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (state next : RefState V A X)
    (h : ReferenceValid G d state) (hn : referenceNext scheme d G fallback state = some next) :
    ReferenceValid G d next := by
  unfold referenceNext at hn
  cases hp : state.data.nextPending d state.oracle with
  | nil => simp [hp] at hn
  | cons S l =>
    simp only [hp,Option.some.injEq] at hn
    subst next
    have hv := h.nextPending_valid G d state
    rw [hp] at hv
    let a := ((scheme.address state.data.labels S).getD (fallback,fallback)).1
    let nxt := state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G)
    have hs := hv.1 S List.mem_cons_self
    obtain ⟨hOracle,hE,hpending,hrem⟩ := addressedBreadth_after_actual scheme d G state S a
      h.known h.evidence hs.1
    have hnO : nxt.oracle = CliqueOracleState.ofActual G (state.oracle.breadth.test G S) := hOracle
    have hnP : nxt.data.pending=l := by simpa [hp] using hpending
    change ReferenceValid G d nxt
    constructor
    · rw [hnO]; rfl
    · exact hE
    · rw [hnP,hnO]
      intro T hT
      obtain ⟨hsub,hcard⟩ := hv.1 T (List.mem_cons_of_mem _ hT)
      exact ⟨hsub.trans (state.oracle.breadth.arrived_subset_test G S),hcard⟩
    · rw [hnP]; exact (List.nodup_cons.1 hv.2.1).2
    · rw [hnP,hnO]
      intro T hT ht
      change T ∈ insert S state.oracle.breadth.tested at ht
      rcases mem_insert.1 ht with rfl | ht
      · exact (List.nodup_cons.1 hv.2.1).1 hT
      · exact hv.2.2 T (List.mem_cons_of_mem _ hT) ht

/-- Apply further complete graph-defined breadth rounds to a given state. -/
def roundsFrom (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V) : ℕ → CliqueBreadthState V
  | 0 => state
  | k+1 => (roundsFrom G d state k).round G d

theorem roundsFrom_succ_first (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V)
    (k : ℕ) : roundsFrom G d state (k+1) = roundsFrom G d (state.round G d) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (roundsFrom G d state (k+1)).round G d = (roundsFrom G d (state.round G d) k).round G d
    rw [ih]

theorem roundsFrom_initial (G : SimpleGraph V) (d : ℕ) (root : Finset V) (k : ℕ) :
    roundsFrom G d (CliqueBreadthState.initial root) k = runCliqueBreadth G d root k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [roundsFrom,runCliqueBreadth,ih]

/-- The final graph-defined breadth state represented by a reference cursor. -/
def referenceExpected (G : SimpleGraph V) (d : ℕ) (state : RefState V A X) :
    CliqueBreadthState V :=
  roundsFrom G d (state.oracle.breadth.testList G state.data.pending) state.data.remaining

/-- A single reference block leaves the planned final breadth state unchanged. -/
theorem referenceNext_expected (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (state next : RefState V A X)
    (h : ReferenceValid G d state) (hn : referenceNext scheme d G fallback state = some next) :
    referenceExpected G d next = referenceExpected G d state := by
  unfold referenceNext at hn
  cases hp : state.data.nextPending d state.oracle with
  | nil => simp [hp] at hn
  | cons S l =>
    simp only [hp,Option.some.injEq] at hn
    subst next
    have hv := h.nextPending_valid G d state
    rw [hp] at hv
    let a := ((scheme.address state.data.labels S).getD (fallback,fallback)).1
    let nxt := state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G)
    obtain ⟨hOracle,hE,hpending,hrem⟩ := addressedBreadth_after_actual scheme d G state S a
      h.known h.evidence (hv.1 S List.mem_cons_self).1
    have hnP : nxt.data.pending=l := by simpa [hp] using hpending
    change referenceExpected G d nxt = _
    unfold referenceExpected
    rw [hOracle,hnP,hrem]
    cases hs : state.data.pending with
    | nil =>
      have hr : state.data.remaining≠0 := by
        intro he
        simp [AddressedBreadthData.nextPending,hs,he] at hp
      have hpend : (state.oracle.breadth.pending G d).toList=S::l := by
        have hk := (congrArg (addressedPending d) h.known).trans (addressedPending_actual G d _)
        simpa [AddressedBreadthData.nextPending,hs,hr,hk] using hp
      have he : state.data.remaining=state.data.remaining-1+1 := by omega
      have hrem' : state.data.nextRemaining=state.data.remaining-1 := by
        simp [AddressedBreadthData.nextRemaining,hs]
      rw [hrem']
      change roundsFrom G d ((state.oracle.breadth.test G S).testList G l)
        (state.data.remaining-1) = roundsFrom G d state.oracle.breadth state.data.remaining
      have hround : state.oracle.breadth.round G d = (state.oracle.breadth.test G S).testList G l := by
        rw [CliqueBreadthState.round,hpend]; rfl
      conv_rhs => rw [he,roundsFrom_succ_first,hround]
    | cons T rest =>
      have he : T::rest=S::l := by simpa [AddressedBreadthData.nextPending,hs] using hp
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      simp [AddressedBreadthData.nextRemaining,hs,CliqueBreadthState.testList,
        CliqueOracleState.ofActual]

/-- An empty frozen schedule is already at its planned final breadth state:
if a newly started round has no pending ridge, all later rounds are stationary. -/
theorem referenceExpected_of_none (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (state : RefState V A X)
    (h : ReferenceValid G d state) (hn : referenceNext scheme d G fallback state = none) :
    referenceExpected G d state = state.oracle.breadth := by
  unfold referenceNext at hn
  have hp : state.data.nextPending d state.oracle=[] := by
    cases hs : state.data.nextPending d state.oracle with
    | nil => rfl
    | cons S l => simp [hs] at hn
  have hs : state.data.pending=[] := by
    cases hpend : state.data.pending with
    | nil => rfl
    | cons S l => simp [AddressedBreadthData.nextPending,hpend] at hp
  unfold referenceExpected
  rw [hs,CliqueBreadthState.testList]
  by_cases hr : state.data.remaining=0
  · rw [hr]; rfl
  · have hpend : (state.oracle.breadth.pending G d).toList=[] := by
      have hk := (congrArg (addressedPending d) h.known).trans (addressedPending_actual G d _)
      simpa [AddressedBreadthData.nextPending,hs,hr,hk] using hp
    have hround : state.oracle.breadth.round G d=state.oracle.breadth := by
      simp [CliqueBreadthState.round,hpend,CliqueBreadthState.testList]
    have hstay (k : ℕ) : roundsFrom G d state.oracle.breadth k = state.oracle.breadth := by
      induction k with
      | zero => rfl
      | succ k ih => rw [roundsFrom,ih,hround]
    exact hstay _


/-- The finite schedule decreases this lexicographic-like natural potential
at each reference step. -/
def referencePotential (state : RefState V A X) : ℕ :=
  state.data.remaining * (Fintype.card (Finset V)+1) + state.data.pending.length

theorem referenceNext_potential_lt (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (state next : RefState V A X)
    (h : ReferenceValid G d state) (hn : referenceNext scheme d G fallback state = some next) :
    referencePotential next < referencePotential state := by
  unfold referenceNext at hn
  cases hp : state.data.nextPending d state.oracle with
  | nil => simp [hp] at hn
  | cons S l =>
    simp only [hp,Option.some.injEq] at hn
    subst next
    have hv := h.nextPending_valid G d state
    rw [hp] at hv
    let a := ((scheme.address state.data.labels S).getD (fallback,fallback)).1
    let nxt := state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G)
    obtain ⟨hOracle,hE,hpending,hrem⟩ := addressedBreadth_after_actual scheme d G state S a
      h.known h.evidence (hv.1 S List.mem_cons_self).1
    have hnP : nxt.data.pending=l := by simpa [hp] using hpending
    have hnL : (S::l).length≤Fintype.card (Finset V) := by
      rw [← List.toFinset_card_of_nodup hv.2.1]
      exact card_le_univ _
    change referencePotential nxt < _
    unfold referencePotential
    rw [hnP,hrem]
    cases hs : state.data.pending with
    | nil =>
      have hr : state.data.remaining≠0 := by
        intro he
        simp [AddressedBreadthData.nextPending,hs,he] at hp
      simp [AddressedBreadthData.nextRemaining,hs] at *
      have he : state.data.remaining=state.data.remaining-1+1 := by omega
      conv_rhs => rw [he,Nat.add_mul,one_mul]
      omega
    | cons T rest =>
      have he : T::rest=S::l := by simpa [AddressedBreadthData.nextPending,hs] using hp
      simp [AddressedBreadthData.nextRemaining,hs,he]

/-- Sufficient fuel yields the graph-defined complete breadth state. -/
theorem referenceRun_breadth_eq_expected (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (state : RefState V A X)
    (h : ReferenceValid G d state) (fuel : ℕ) (hfuel : referencePotential state ≤ fuel) :
    (referenceRun scheme d G fallback fuel state).oracle.breadth =
      referenceExpected G d state := by
  induction fuel generalizing state with
  | zero =>
    cases hn : referenceNext scheme d G fallback state with
    | none => exact (referenceExpected_of_none scheme d G fallback state h hn).symm
    | some next =>
      have ht := referenceNext_potential_lt scheme d G fallback state next h hn
      omega
  | succ fuel ih =>
    cases hn : referenceNext scheme d G fallback state with
    | none =>
      simpa [referenceRun,hn] using (referenceExpected_of_none scheme d G fallback state h hn).symm
    | some next =>
      have hnext := referenceNext_valid scheme d G fallback state next h hn
      have ht := referenceNext_potential_lt scheme d G fallback state next h hn
      rw [referenceRun,hn]
      exact (ih next hnext (by omega)).trans (referenceNext_expected scheme d G fallback state next h hn)

/-- The initial reference schedule completes exactly L actual BFS rounds. -/
theorem referenceRun_initial_breadth (scheme : RidgeAddressScheme V A X) (d L : ℕ)
    (G : SimpleGraph V) (root : Finset V) (hroot : G.IsClique (root : Set V))
    (labels : X) (fallback : A) :
    (referenceRun scheme d G fallback (L*(Fintype.card (Finset V)+1))
      (addressedBreadthInitial root L labels)).oracle.breadth = runCliqueBreadth G d root L := by
  rw [referenceRun_breadth_eq_expected scheme d G fallback _
    (referenceValid_initial G d root hroot L labels) _
    (by simp [referencePotential,addressedBreadthInitial])]
  exact roundsFrom_initial G d root L

variable [DecidableEq A]

/-- The reference path's address conditions. The graph-validity guard is
already supplied by ReferenceValid. This recursive predicate is the only
remaining obligation for matching the concrete address scheme to the
guarded finite query tree. -/
def referenceAddressOK (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) : ℕ → Finset A → RefState V A X → Prop
  | 0,_,_ => True
  | fuel+1,avail,state =>
    match state.data.nextPending d state.oracle with
    | [] => True
    | S::_ => ∃ a aux, scheme.address state.data.labels S=some (a,aux) ∧
        a∈avail ∧ aux∈avail.erase a ∧
        referenceAddressOK scheme d G fuel ((avail.erase a).erase aux)
          (state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G))

/-- The exact actual guarded program agrees with reference execution whenever
the finite online addresses stay in range and fresh. -/
theorem addressedActual_eq_referenceRun (scheme : RidgeAddressScheme V A X)
    (d : ℕ) (G : SimpleGraph V) (fallback : A) (fuel : ℕ) (avail : Finset A)
    (state : RefState V A X) (hvalid : ReferenceValid G d state)
    (haddr : referenceAddressOK scheme d G fuel avail state) :
    runAddressedRidgeActual (addressedBreadthPolicy d scheme) d G fuel avail state =
      referenceRun scheme d G fallback fuel state := by
  induction fuel generalizing avail state with
  | zero => rfl
  | succ fuel ih =>
    cases hp : state.data.nextPending d state.oracle with
    | nil =>
      simp [runAddressedRidgeActual,addressedBreadthPolicy,hp,referenceRun,referenceNext]
    | cons S l =>
      simp only [referenceAddressOK,hp] at haddr
      obtain ⟨a,aux,ha,havail,haux,hrec⟩ := haddr
      have hS := (hvalid.nextPending_valid G d state).1 S (by rw [hp]; exact List.mem_cons_self)
      have hguard := addressedRidge_valid_of_actual G d state S hvalid.known hvalid.evidence hS.1 hS.2
      let next := state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G)
      have hn : referenceNext scheme d G fallback state = some next := by
        simp [referenceNext,hp,ha,next]
      have hnvalid := referenceNext_valid scheme d G fallback state next hvalid hn
      rw [runAddressedRidgeActual, addressedBreadth_choose_cons scheme d state S l a aux hp ha,
        referenceRun,hn]
      simp only [ite_eq_left (show state.valid d S ∧ a∈avail ∧ aux∈avail.erase a
        from ⟨hguard,havail,haux⟩)]
      exact ih _ next hnvalid hrec

end TopComb.RandomGraph

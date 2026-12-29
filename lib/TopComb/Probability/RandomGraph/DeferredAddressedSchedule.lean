module

public import TopComb.Probability.RandomGraph.DeferredAddressedOracle

@[expose] public section

/-! # Frozen pending-ridge breadth-first scheduler for online addressed tests -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V A X : Type} [DecidableEq V]

/-- Address assignment and update, independent of the breadth schedule. -/
structure RidgeAddressScheme (V A X : Type) [DecidableEq V] where
  /-- The addresses of a ridge, if it has some. -/
  address : X → Finset V → Option (A × A)
  /-- The new labels after a test, from the old and the new state of the exploration. -/
  update : X → CliqueOracleState V → Finset V → CliqueOracleState V → X

/-- Between rounds, pending is empty and remaining is the number of rounds
not yet started. Within a round, pending is the frozen untested suffix. -/
structure AddressedBreadthData (V X : Type) where
  /-- The labels of the ridges. -/
  labels : X
  /-- The number of rounds that have not started. -/
  remaining : ℕ
  /-- The ridges of the current round that have not been tested. -/
  pending : List (Finset V)

/-- All ridges pending at the beginning of the next round, computed from the
currently exposed graph only. -/
def addressedPending (d : ℕ) (state : CliqueOracleState V) : List (Finset V) :=
  (state.breadth.pending (SimpleGraph.fromEdgeSet (↑state.known)) d).toList

/-- The ridges of the current round; if this list is empty, the ridges of the next round. -/
def AddressedBreadthData.nextPending (d : ℕ) (state : CliqueOracleState V)
    (data : AddressedBreadthData V X) : List (Finset V) :=
  if data.pending.isEmpty then
    if data.remaining = 0 then [] else addressedPending d state
  else data.pending

/-- The number of rounds that remain after the start of the current test. -/
def AddressedBreadthData.nextRemaining (data : AddressedBreadthData V X) : ℕ :=
  if data.pending.isEmpty then data.remaining-1 else data.remaining

/-- A policy scheduling the actual breadth exploration, with the address
scheme applied to each frozen pending ridge. -/
def addressedBreadthPolicy (d : ℕ) (scheme : RidgeAddressScheme V A X) :
    AddressedRidgePolicy V A (AddressedBreadthData V X) where
  choose state :=
    match state.data.nextPending d state.oracle with
    | [] => none
    | S::_ => (scheme.address state.data.labels S).map fun a => (S,a.1,a.2)
  update data old S new :=
    ⟨scheme.update data.labels old S new,data.nextRemaining,(data.nextPending d old).tail⟩

/-- Initial oracle history given only the root-clique evidence. -/
def addressedBreadthInitial (root : Finset V) (L : ℕ) (labels : X) :
    AddressedRidgeState V A (AddressedBreadthData V X) :=
  ⟨⟨CliqueBreadthState.initial root,rootEdgeSet root⟩,rootEvidence root,⟨labels,L,[]⟩,[]⟩

theorem addressedPending_actual (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V) :
    addressedPending d (CliqueOracleState.ofActual G state) = (state.pending G d).toList := by
  simp [addressedPending,CliqueOracleState.ofActual,CliqueBreadthState.pending,
    discoveredRidges_knownInternal]

/-- On a pending list the addressed scheduler consumes its first ridge,
without changing the frozen remainder's order. -/
theorem addressedBreadth_choose_cons (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (state : AddressedRidgeState V A (AddressedBreadthData V X)) (S : Finset V)
    (l : List (Finset V)) (a aux : A)
    (hpend : state.data.nextPending d state.oracle = S::l)
    (haddr : scheme.address state.data.labels S = some (a,aux)) :
    (addressedBreadthPolicy d scheme).choose state = some (S,a,aux) := by
  simp [addressedBreadthPolicy,hpend,haddr]

variable [Fintype V]

theorem addressedBreadth_after_actual (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (state : AddressedRidgeState V A (AddressedBreadthData V X))
    (S : Finset V) (a : A)
    (hknown : state.oracle= CliqueOracleState.ofActual G state.oracle.breadth)
    (he : state.evidence.present=state.oracle.known)
    (hS : S⊆state.oracle.breadth.arrived) :
    let next := state.after (addressedBreadthPolicy d scheme) S a
      ((state.oracle.test S).actualPath G)
    next.oracle = CliqueOracleState.ofActual G (state.oracle.breadth.test G S) ∧
      next.evidence.present=next.oracle.known ∧
      next.data.pending=(state.data.nextPending d state.oracle).tail ∧
      next.data.remaining=state.data.nextRemaining := by
  have htest : (state.oracle.test S).eval G =
      CliqueOracleState.ofActual G (state.oracle.breadth.test G S) := by
    conv_lhs => rw [hknown]
    exact CliqueOracleState.eval_test G _ _ hS
  have heb : state.evidence.present=knownInternal G state.oracle.breadth.arrived := by
    rw [he]
    exact congrArg CliqueOracleState.known hknown
  have he' := recordTranscript_test_present G state.evidence state.oracle.breadth S hS heb
  have he'' : (BundleProgram.recordTranscript state.evidence
      (BundleProgram.transcript G (state.oracle.test S))).present =
        knownInternal G (state.oracle.breadth.test G S).arrived := by
    conv_lhs => rw [hknown]
    exact he'
  simp only [AddressedRidgeState.after,BundleProgram.pathResult_actualPath,
    BundleProgram.pathTranscript_actualPath,htest,he'',CliqueOracleState.ofActual,
    addressedBreadthPolicy]
  trivial

omit [Fintype V] in
/-- At a real completed test, its next evidence only contains actual graph
edges, so looplessness is automatic and the next support guard is fulfilled. -/
theorem addressedRidge_valid_of_actual (G : SimpleGraph V) (d : ℕ)
    (state : AddressedRidgeState V A X) (S : Finset V)
    (hknown : state.oracle = CliqueOracleState.ofActual G state.oracle.breadth)
    (he : state.evidence.present=state.oracle.known) (hS : S⊆state.oracle.breadth.arrived)
    (hcard : S.card=d) : state.valid d S := by
  have heb : state.evidence.present=knownInternal G state.oracle.breadth.arrived := by
    rw [he]
    exact congrArg CliqueOracleState.known hknown
  refine ⟨hcard,hS,?_,?_⟩
  · intro e he
    rw [heb] at he
    exact G.not_isDiag_of_mem_edgeSet (mem_filter.1 he).2
  · rw [heb]
    exact knownInternal_subset_rootEdgeSet G _

end TopComb.RandomGraph

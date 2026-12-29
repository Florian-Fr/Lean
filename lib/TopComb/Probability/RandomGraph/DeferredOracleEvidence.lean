module

public import TopComb.Probability.RandomGraph.DeferredBatchDomination

@[expose] public section

/-! # Forced-positive history is exactly the internal edge set at completed ridge tests -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

namespace BundleProgram

variable {α β : Type}

/-- The edges explicitly forced by the positive answers along the actual run. -/
def forced (G : SimpleGraph V) : BundleProgram V α → Finset (Sym2 V)
  | .pure _ => ∅
  | .ask r next =>
    let b := decide (G ∈ bundleSuccess r.bundle)
    (if b then r.bundle else ∅) ∪ forced G (next b)

omit [Fintype V] in
theorem forced_bind (G : SimpleGraph V) (P : BundleProgram V α) (f : α → BundleProgram V β) :
    forced G (P.bind f) = forced G P ∪ forced G (f (P.eval G)) := by
  induction P with
  | pure x => simp [bind, eval, forced]
  | ask r next ih => simp only [bind,eval,forced,ih,union_assoc]

omit [Fintype V] in
theorem recordTranscript_present (E : DeferredEvidence V) (P : BundleProgram V α)
    (G : SimpleGraph V) :
    (recordTranscript E (P.transcript G)).present = E.present ∪ P.forced G := by
  induction P generalizing E with
  | pure x => simp [recordTranscript,transcript,forced]
  | ask r next ih =>
    simp only [transcript,recordTranscript,forced,ih]
    by_cases hG : G ∈ bundleSuccess r.bundle <;>
      simp [hG, DeferredEvidence.record, union_assoc]

omit [Fintype V] in
theorem forced_subset_edgeSet (G : SimpleGraph V) (P : BundleProgram V α) :
    ∀ e ∈ P.forced G, e ∈ G.edgeSet := by
  induction P with
  | pure x => simp [forced]
  | ask r next ih =>
    intro e he
    by_cases hG : G ∈ bundleSuccess r.bundle
    · simp only [forced,hG,decide_true,ite_true,mem_union] at he
      exact he.elim (hG e) (ih true e)
    · simp only [forced,hG,decide_false,Bool.false_eq_true,ite_false,empty_union] at he
      exact ih false e he

end BundleProgram

omit [Fintype V] in
theorem forced_candidateBatch (G : SimpleGraph V) (S : Finset V) (l : List V) :
    (candidateBatch S l).forced G =
      ((candidateBatch S l).eval G).biUnion (fun x => ridgeBundle x S) := by
  induction l with
  | nil => simp [candidateBatch,BundleProgram.eval,BundleProgram.forced]
  | cons x l ih =>
    by_cases h : G ∈ bundleSuccess (ridgeBundle x S) <;>
      simp [candidateBatch,BundleProgram.eval,BundleProgram.forced,
        BundleProgram.eval_bind,BundleProgram.forced_bind,ih,h]

omit [Fintype V] in
theorem forced_singletonBatch (G : SimpleGraph V) (x : V) (l : List V) :
    (singletonBatch x l).forced G = (singletonBatch x l).eval G := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : G.Adj x y <;>
      simp [singletonBatch,BundleProgram.eval,BundleProgram.forced,
        BundleProgram.eval_bind,BundleProgram.forced_bind,bundleSuccess,ih,h]

omit [Fintype V] in
theorem eval_introduceCandidates_eq_forced (G : SimpleGraph V) (S A : Finset V) (l : List V)
    (E : Finset (Sym2 V)) :
    (introduceCandidates S l A E).eval G =
      E ∪ (l.toFinset.biUnion fun x => ridgeBundle x S) ∪
        (introduceCandidates S l A E).forced G := by
  induction l generalizing A E with
  | nil => simp [introduceCandidates,BundleProgram.eval,BundleProgram.forced]
  | cons x l ih =>
    simp only [introduceCandidates,BundleProgram.eval_bind,BundleProgram.forced_bind,
      forced_singletonBatch,List.toFinset_cons,biUnion_insert,ih]
    ac_rfl

/-- The forced positive evidence agrees with the final stored internal graph
for an entire actual ridge test, provided it agreed at the start. -/
theorem recordTranscript_test_present (G : SimpleGraph V) (E : DeferredEvidence V)
    (state : CliqueBreadthState V) (S : Finset V) (hS : S ⊆ state.arrived)
    (he : E.present = knownInternal G state.arrived) :
    (BundleProgram.recordTranscript E
      (((CliqueOracleState.ofActual G state).test S).transcript G)).present =
        knownInternal G (state.test G S).arrived := by
  rw [BundleProgram.recordTranscript_present]
  change E.present ∪ _ = (CliqueOracleState.ofActual G (state.test G S)).known
  rw [← CliqueOracleState.eval_test G state S hS]
  simp only [CliqueOracleState.test,BundleProgram.forced_bind,BundleProgram.eval_bind,
    CliqueOracleState.ofActual,BundleProgram.forced,union_empty,
    forced_candidateBatch,eval_candidateBatch_outside,BundleProgram.eval]
  rw [eval_introduceCandidates_eq_forced]
  simp [he,union_assoc]

end TopComb.RandomGraph

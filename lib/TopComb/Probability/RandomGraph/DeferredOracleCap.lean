module

public import TopComb.Probability.RandomGraph.DeferredOracleFreshness

@[expose] public section

/-! # Quadratic exceptional-query budget for the actual exploration -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Set unitInterval
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]
open BundleProgram

omit [Fintype V] in
theorem markedTests_candidateBatch (G : SimpleGraph V) (S : Finset V) (l : List V) :
    markedTests ((candidateBatch S l).transcript G) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [candidateBatch,transcript,transcript_bind]
    rw [show markedTests ((⟨ridgeBundle x S,false⟩, decide (G ∈ bundleSuccess (ridgeBundle x S))) ::
          ((candidateBatch S l).transcript G ++ [])) = markedTests ((candidateBatch S l).transcript G) by
      simp [markedTests], ih]

omit [Fintype V] in
theorem markedTests_singletonBatch (G : SimpleGraph V) (x : V) (l : List V) :
    markedTests ((singletonBatch x l).transcript G) = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [singletonBatch,transcript,transcript_bind]
    rw [show markedTests ((⟨{s(x,y)},true⟩, decide (G ∈ bundleSuccess {s(x,y)})) ::
          ((singletonBatch x l).transcript G ++ [])) = markedTests ((singletonBatch x l).transcript G)+1 by
      simp [markedTests], ih]
    rfl

omit [Fintype V] in
theorem markedTests_introduceCandidates_le (G : SimpleGraph V) (S A : Finset V)
    (xs : List V) (K : Finset (Sym2 V)) :
    markedTests ((introduceCandidates S xs A K).transcript G) ≤
      xs.length * (A.card+xs.length) := by
  induction xs generalizing A K with
  | nil => simp [introduceCandidates,markedTests,transcript]
  | cons x xs ih =>
    simp only [introduceCandidates,transcript_bind,markedTests_append,markedTests_singletonBatch,
      length_toList,List.length_cons]
    have h1 : (A \ S).card ≤ A.card := card_le_card sdiff_subset
    have h2 := ih (insert x A) (K ∪ ridgeBundle x S ∪
      (singletonBatch x (A \ S).toList).eval G)
    have h3 : (insert x A).card ≤ A.card+1 := card_insert_le _ _
    have h4 := Nat.mul_le_mul_left xs.length (Nat.add_le_add_right h3 xs.length)
    nlinarith

theorem markedTests_test_le (G : SimpleGraph V) (S : Finset V) (state : CliqueBreadthState V) :
    markedTests (((CliqueOracleState.ofActual G state).test S).transcript G) +
      state.arrived.card^2 ≤ (state.test G S).arrived.card^2 := by
  simp only [CliqueOracleState.test, CliqueOracleState.ofActual,transcript_bind,
    eval_candidateBatch_outside,transcript,List.append_nil,markedTests_append,markedTests_candidateBatch,zero_add]
  have hb := markedTests_introduceCandidates_le G S state.arrived
    (ridgeArrivals G state.arrived S).toList (knownInternal G state.arrived)
  simp only [length_toList] at hb
  rw [state.card_arrived_test G S]
  nlinarith

theorem markedTests_testList_le (G : SimpleGraph V) (l : List (Finset V))
    (state : CliqueBreadthState V) (hsub : ∀ S ∈ l, S ⊆ state.arrived) :
    markedTests ((CliqueOracleState.testList l (CliqueOracleState.ofActual G state)).transcript G) +
      state.arrived.card^2 ≤ (state.testList G l).arrived.card^2 := by
  induction l generalizing state with
  | nil => change 0 + state.arrived.card^2 ≤ state.arrived.card^2; omega
  | cons S l ih =>
    have hS := hsub S List.mem_cons_self
    have hh := ih (state.test G S) (fun T hT => (hsub T (List.mem_cons_of_mem _ hT)).trans
      (state.arrived_subset_test G S))
    have hb := markedTests_test_le G S state
    simp only [CliqueOracleState.testList,transcript_bind,markedTests_append,
      CliqueOracleState.eval_test G state S hS,CliqueBreadthState.testList]
    omega

theorem markedTests_round_le (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V) :
    markedTests (((CliqueOracleState.ofActual G state).round d).transcript G) +
      state.arrived.card^2 ≤ (state.round G d).arrived.card^2 := by
  simp only [CliqueOracleState.round,CliqueOracleState.ofActual,CliqueBreadthState.pending,
    discoveredRidges_knownInternal]
  exact markedTests_testList_le G _ _ (fun S hS =>
    discoveredRidges_subset_arrived (mem_sdiff.1 (mem_toList.1 hS)).1)

theorem markedTests_runCliqueOracle_le (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) (L : ℕ) :
    markedTests ((runCliqueOracle d root L).transcript G) + root.card^2 ≤
      (runCliqueBreadth G d root L).arrived.card^2 := by
  induction L with
  | zero => change 0 + root.card^2 ≤ root.card^2; omega
  | succ L ih =>
    have h := markedTests_round_le G d (runCliqueBreadth G d root L)
    simp only [runCliqueOracle,transcript_bind,markedTests_append,
      eval_runCliqueOracle G d root hroot L,runCliqueBreadth]
    omega

/-- The actual adaptive probability bound, conditional on the root clique,
for J exceptions in an exploration that has not exceeded B arrivals. -/
theorem real_root_marked_hits_le (p : I) (d : ℕ) (root : Finset V) (L B J : ℕ) :
    (G(V,p)).real {G | G.IsClique (root : Set V) ∧
      (runCliqueBreadth G d root L).arrived.card ≤ B ∧
      J ≤ (runCliqueOracle d root L).hits G} ≤
      ((B^2).choose J : ℝ) * (p:ℝ)^J * (G(V,p)).real (rootEvidence root).event := by
  apply (measureReal_mono (s₂ := (rootEvidence root).event ∩ {G |
    TraceValid (rootEvidence root) ((runCliqueOracle d root L).transcript G) ∧
    markedTests ((runCliqueOracle d root L).transcript G) ≤ B^2 ∧
    J ≤ (runCliqueOracle d root L).hits G}) ?_).trans
  · exact real_valid_marked_hits_le p _ _ (B^2) J (rootEvidence_loopless root)
  · intro G hG
    refine ⟨(mem_rootEvidence_iff G root).2 hG.1,
      (traceValid_runCliqueOracle G d root hG.1 L).1,?_,hG.2.2⟩
    have hb := markedTests_runCliqueOracle_le G d root hG.1 L
    have hsq := Nat.pow_le_pow_left hG.2.1 2
    omega

end TopComb.RandomGraph

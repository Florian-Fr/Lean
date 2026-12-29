module

public import TopComb.Probability.RandomGraph.DeferredOracleGrowth
public import TopComb.Probability.RandomGraph.DeferredRegularPoissonTree

@[expose] public section

/-! # Finite complete outcomes of a graph bundle decision tree

Encoding each full ridge-test path as one finite observation permits the
address-indexed conditional quantile coupling to reveal the entire block,
not merely its count of successful candidates.
-/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical NNReal

namespace TopComb.RandomGraph.BundleProgram

variable {V : Type} [DecidableEq V]
variable {α : Type}

/-- The sequences of answers of an adaptive computation. -/
def Path : BundleProgram V α → Type
  | .pure _ => PUnit
  | .ask _ next => Σ b, Path (next b)

noncomputable instance pathFintype (P : BundleProgram V α) : Fintype P.Path := by
  induction P with
  | pure _ => change Fintype PUnit; infer_instance
  | ask r next ih =>
    change Fintype (Σ b, (next b).Path)
    letI : ∀ b, Fintype (next b).Path := ih
    infer_instance

/-- The sequence of answers that the graph `G` gives. -/
def actualPath (G : SimpleGraph V) : (P : BundleProgram V α) → P.Path
  | .pure _ => PUnit.unit
  | .ask r next => let b := decide (G ∈ bundleSuccess r.bundle)
    ⟨b,actualPath G (next b)⟩

/-- The result of the computation for a sequence of answers. -/
def pathResult : (P : BundleProgram V α) → P.Path → α
  | .pure x,_ => x
  | .ask _ next,t => pathResult (next t.1) t.2

/-- The questions and answers along a path. -/
def pathTranscript : (P : BundleProgram V α) → P.Path → List (DeferredRequest V × Bool)
  | .pure _,_ => []
  | .ask r next,t => (r,t.1)::pathTranscript (next t.1) t.2

omit [DecidableEq V] in
theorem pathResult_actualPath (P : BundleProgram V α) (G : SimpleGraph V) :
    P.pathResult (P.actualPath G) = P.eval G := by
  induction P with
  | pure _ => rfl
  | ask r next ih => exact ih _

omit [DecidableEq V] in
theorem pathTranscript_actualPath (P : BundleProgram V α) (G : SimpleGraph V) :
    P.pathTranscript (P.actualPath G) = P.transcript G := by
  induction P with
  | pure _ => rfl
  | ask r next ih => simp [pathTranscript,actualPath,transcript,ih]

theorem recordTranscript_path_event (P : BundleProgram V α) (E : DeferredEvidence V)
    (t : P.Path) :
    (recordTranscript E (P.pathTranscript t)).event =
      E.event ∩ {G | P.actualPath G = t} := by
  induction P generalizing E with
  | pure x => ext G; simp [recordTranscript,pathTranscript,actualPath,Subsingleton.elim (PUnit.unit : PUnit) t]
  | ask r next ih =>
    obtain ⟨b,t⟩ := t
    change (recordTranscript (E.record r.bundle b) ((next b).pathTranscript t)).event = _
    rw [ih]
    ext G
    change ((G ∈ (E.record r.bundle b).event) ∧ actualPath G (next b) = t) ↔ _
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,actualPath]
    generalize hb : decide (G ∈ bundleSuccess r.bundle) = z
    cases z <;> cases b
    all_goals
      first | rw [DeferredEvidence.event_record_false] | rw [DeferredEvidence.event_record_true]
      simp only [Set.mem_inter_iff,Set.mem_compl_iff]
      simp_all [Path,Sigma.mk.injEq]

omit [DecidableEq V] in
/-- Every finite decision tree has at least one path. -/
theorem pathNonempty (P : BundleProgram V α) : Nonempty P.Path := ⟨P.actualPath ⊥⟩

/-- A full observed path encoded as a finite outcome. -/
def pathIndex (P : BundleProgram V α) : ℕ := Fintype.card P.Path-1

/-- A numbering of the sequences of answers. -/
def pathEquiv (P : BundleProgram V α) : P.Path ≃ Fin (P.pathIndex+1) :=
  Fintype.equivFinOfCardEq (by
    have hne := pathNonempty P
    have hc := Fintype.card_pos_iff.mpr hne
    unfold pathIndex
    omega)

/-- The actual finite observation of the complete internal block history. -/
def observePath (P : BundleProgram V α) (G : SimpleGraph V) : Fin (P.pathIndex+1) :=
  P.pathEquiv (P.actualPath G)

omit [DecidableEq V] in
theorem observePath_eq_iff (P : BundleProgram V α) (G : SimpleGraph V)
    (j : Fin (P.pathIndex+1)) :
    P.observePath G = j ↔ P.actualPath G = P.pathEquiv.symm j := by
  exact (Equiv.eq_symm_apply _).symm

theorem recordTranscript_observe_event (P : BundleProgram V α) (E : DeferredEvidence V)
    (j : Fin (P.pathIndex+1)) :
    (recordTranscript E (P.pathTranscript (P.pathEquiv.symm j))).event =
      E.event ∩ {G | P.observePath G = j} := by
  rw [recordTranscript_path_event]
  ext G
  simp [observePath_eq_iff]

/-- Count of an entire block, followed by a second auxiliary observation of
its full path. The auxiliary node has count zero and does not alter the
Poisson offspring law. -/
def observeCount (P : BundleProgram V α) (cnt : α → ℕ) (N : ℕ)
    (hcnt : ∀ x,cnt x ≤ N) (G : SimpleGraph V) : Fin (N+1) :=
  ⟨cnt (P.eval G),Nat.lt_succ_of_le (hcnt _)⟩

/-- The computation `P` as one step of a tree of adaptive questions: its count and its sequence of
answers are observed at the addresses `a` and `aux`, and then the tree continues with `next`. -/
def observeBlock {A β : Type} (P : BundleProgram V α) (cnt : α → ℕ) (N : ℕ)
    (hcnt : ∀ x,cnt x≤N) (a aux : A)
    (next : Fin (N+1) → P.Path → AdaptiveCountTree (SimpleGraph V) A β) :
    AdaptiveCountTree (SimpleGraph V) A β :=
  .ask a N (P.observeCount cnt N hcnt) Fin.val fun j =>
    .ask aux P.pathIndex P.observePath (fun _ => 0) fun k => next j (P.pathEquiv.symm k)

/-- The count node and auxiliary full-path node transport exactly the same
history event as the original graph bundle program, for consistent counts. -/
theorem observeBlock_event (P : BundleProgram V α) (cnt : α → ℕ) (N : ℕ)
    (hcnt : ∀ x,cnt x≤N) (E : DeferredEvidence V) (j : Fin (N+1)) (t : P.Path)
    (hj : cnt (P.pathResult t)=j.val) :
    (E.event ∩ {G | P.observeCount cnt N hcnt G = j}) ∩
      {G | P.observePath G = P.pathEquiv t} =
        (recordTranscript E (P.pathTranscript t)).event := by
  rw [recordTranscript_path_event]
  ext G
  simp only [mem_inter_iff,mem_ofPred_eq,observePath,Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨⟨he,_⟩,ht⟩
    exact ⟨he,ht⟩
  · rintro ⟨he,ht⟩
    refine ⟨⟨he,?_⟩,ht⟩
    apply Fin.ext
    change cnt (P.eval G)=j.val
    rw [← pathResult_actualPath,ht,hj]

/-- Inconsistent count/full-path pairs have empty history event. -/
theorem observeBlock_event_empty (P : BundleProgram V α) (cnt : α → ℕ) (N : ℕ)
    (hcnt : ∀ x,cnt x≤N) (E : DeferredEvidence V) (j : Fin (N+1)) (t : P.Path)
    (hj : cnt (P.pathResult t) ≠ j.val) :
    (E.event ∩ {G | P.observeCount cnt N hcnt G = j}) ∩
      {G | P.observePath G = P.pathEquiv t} = ∅ := by
  ext G
  simp only [mem_inter_iff,mem_ofPred_eq,observePath,Equiv.apply_eq_iff_eq,mem_empty_iff_false]
  refine iff_false_intro ?_
  rintro ⟨⟨_,hc⟩,ht⟩
  apply hj
  have h := congrArg Fin.val hc
  change cnt (P.eval G)=j.val at h
  rw [← pathResult_actualPath,ht] at h
  exact h

end TopComb.RandomGraph.BundleProgram

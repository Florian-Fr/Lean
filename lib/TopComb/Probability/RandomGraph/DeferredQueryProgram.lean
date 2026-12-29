module

public import TopComb.Probability.RandomGraph.DeferredGraphHistory

@[expose] public section

/-!
# Finite query programs for an adaptive graph exploration

A finite query program is a decision tree: a bundle request and two possible
continuations. Queries marked exceptional are counted separately from ordinary
bundle tests. Execution uses a single actual graph. A path is therefore a
sequence of dependent graph queries, not a family of independent trials.

The adaptive exceptional-hit bound below charges the number of marked queries,
rather than the total number of (potentially many) ordinary queries.
-/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [DecidableEq V]

/-- One all-or-nothing query; the exceptional flag marks singleton tests counted
against the exceptional-edge budget. -/
structure DeferredRequest (V : Type) where
  /-- The set of edges whose presence is asked for. -/
  bundle : Finset (Sym2 V)
  /-- Whether the question belongs to an exceptional clique. -/
  exceptional : Bool

/-- A finite adaptive computation with all-or-nothing bundle queries. -/
inductive BundleProgram (V : Type) (α : Type)
  | pure (result : α)
  | ask (request : DeferredRequest V) (next : Bool → BundleProgram V α)

namespace BundleProgram

variable {α β : Type}

/-- Sequential composition of query computations. -/
def bind : BundleProgram V α → (α → BundleProgram V β) → BundleProgram V β
  | .pure x,f => f x
  | .ask r next,f => .ask r fun b => bind (next b) f

/-- Ask a single request and return its answer. -/
def query (r : DeferredRequest V) : BundleProgram V Bool := .ask r .pure

/-- Execute the program against the actual graph. -/
def eval (G : SimpleGraph V) : BundleProgram V α → α
  | .pure x => x
  | .ask r next => eval G (next (decide (G ∈ bundleSuccess r.bundle)))

/-- The number of marked queries whose answer is success. -/
def hits (G : SimpleGraph V) : BundleProgram V α → ℕ
  | .pure _ => 0
  | .ask r next =>
    let b := decide (G ∈ bundleSuccess r.bundle)
    (if r.exceptional && b then 1 else 0) + hits G (next b)

/-- The sequence of bundle requests and answers actually queried. -/
def transcript (G : SimpleGraph V) : BundleProgram V α → List (DeferredRequest V × Bool)
  | .pure _ => []
  | .ask r next =>
    let b := decide (G ∈ bundleSuccess r.bundle)
    (r,b)::transcript G (next b)

omit [DecidableEq V] in
@[simp] theorem eval_bind (G : SimpleGraph V) (P : BundleProgram V α)
    (f : α → BundleProgram V β) : eval G (bind P f) = eval G (f (eval G P)) := by
  induction P with
  | pure x => rfl
  | ask r next ih => exact ih _

omit [DecidableEq V] in
@[simp] theorem eval_query (G : SimpleGraph V) (r : DeferredRequest V) :
    eval G (query r) = decide (G ∈ bundleSuccess r.bundle) := rfl

omit [DecidableEq V] in
theorem hits_bind (G : SimpleGraph V) (P : BundleProgram V α)
    (f : α → BundleProgram V β) :
    hits G (bind P f) = hits G P + hits G (f (eval G P)) := by
  induction P with
  | pure x => simp [bind,hits,eval]
  | ask r next ih =>
    simp only [bind,hits,eval,ih,add_assoc]

/-- The evidence obtained by executing a list of requests and answers. -/
def recordTranscript (E : DeferredEvidence V) : List (DeferredRequest V × Bool) → DeferredEvidence V
  | [] => E
  | (r,b)::t => recordTranscript (E.record r.bundle b) t

theorem mem_recordTranscript_iff (E : DeferredEvidence V) (t : List (DeferredRequest V × Bool))
    (G : SimpleGraph V) :
    G ∈ (recordTranscript E t).event ↔ G ∈ E.event ∧
      ∀ o ∈ t, decide (G ∈ bundleSuccess o.1.bundle) = o.2 := by
  induction t generalizing E with
  | nil => simp [recordTranscript]
  | cons o t ih =>
    rcases o with ⟨r,b⟩
    rw [recordTranscript,ih]
    cases b
    · rw [DeferredEvidence.event_record_false]
      simp only [mem_inter_iff,mem_compl_iff,List.mem_cons]
      constructor
      · rintro ⟨⟨hE,hn⟩,ht⟩
        refine ⟨hE,fun o ho => ?_⟩
        rcases ho with rfl | ho
        · simp [hn]
        · exact ht o ho
      · rintro ⟨hE,h⟩
        exact ⟨⟨hE,by simpa using h (r,false) (Or.inl rfl)⟩,
          fun o ho => h o (Or.inr ho)⟩
    · rw [DeferredEvidence.event_record_true]
      simp only [mem_inter_iff,List.mem_cons]
      constructor
      · rintro ⟨⟨hE,hp⟩,ht⟩
        refine ⟨hE,fun o ho => ?_⟩
        rcases ho with rfl | ho
        · simp [hp]
        · exact ht o ho
      · rintro ⟨hE,h⟩
        exact ⟨⟨hE,by simpa using h (r,true) (Or.inl rfl)⟩,
          fun o ho => h o (Or.inr ho)⟩

omit [DecidableEq V] in
/-- Every graph satisfying the actual recorded query answers follows the
same path of the adaptive computation. -/
theorem transcript_eq_of_answers (P : BundleProgram V α) (G H : SimpleGraph V)
    (h : ∀ o ∈ transcript G P, decide (H ∈ bundleSuccess o.1.bundle) = o.2) :
    transcript H P = transcript G P := by
  induction P with
  | pure x => rfl
  | ask r next ih =>
    have he := h (r,decide (G ∈ bundleSuccess r.bundle)) (by simp [transcript])
    change decide (H ∈ bundleSuccess r.bundle) = decide (G ∈ bundleSuccess r.bundle) at he
    simp only [transcript,he,List.cons.injEq,true_and]
    refine ih _ (fun o ho => h o ?_)
    exact List.mem_cons_of_mem _ ho

omit [DecidableEq V] in
theorem answers_of_transcript (P : BundleProgram V α) (G : SimpleGraph V) :
    ∀ o ∈ transcript G P, decide (G ∈ bundleSuccess o.1.bundle) = o.2 := by
  induction P with
  | pure x => simp [transcript]
  | ask r next ih =>
    intro o ho
    rcases List.mem_cons.1 ho with rfl | h
    · rfl
    · exact ih _ o h

/-- The actual decision-tree path fiber equals the decoded static evidence,
including any initial root-clique conditioning event. -/
theorem recordTranscript_event_actual (E : DeferredEvidence V) (P : BundleProgram V α)
    (G : SimpleGraph V) :
    (recordTranscript E (transcript G P)).event =
      {H | H ∈ E.event ∧ transcript H P = transcript G P} := by
  ext H
  rw [mem_recordTranscript_iff]
  constructor
  · rintro ⟨hE,h⟩
    exact ⟨hE,transcript_eq_of_answers P G H h⟩
  · rintro ⟨hE,he⟩
    exact ⟨hE,he ▸ answers_of_transcript P H⟩

/-- Along each possible continuation there are at most N marked singleton
queries; their tested edges are fresh relative to the positive evidence at
that node. All queries are loopless. -/
def Admissible (E : DeferredEvidence V) (N : ℕ) : BundleProgram V α → Prop
  | .pure _ => True
  | .ask r next =>
    (∀ e ∈ r.bundle, ¬ e.IsDiag) ∧
    (if r.exceptional then
      (0 < N ∧ r.bundle.card = 1 ∧ Disjoint E.present r.bundle ∧
        ∀ b, Admissible (E.record r.bundle b) (N-1) (next b))
     else ∀ b, Admissible (E.record r.bundle b) N (next b))

end BundleProgram

end TopComb.RandomGraph

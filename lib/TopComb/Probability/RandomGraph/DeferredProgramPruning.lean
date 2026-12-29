module

public import TopComb.Probability.RandomGraph.DeferredArrivalBudget

@[expose] public section

/-! # Capping the marked tests of a finite actual adaptive exploration -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

namespace BundleProgram

variable {α β : Type}

/-- The request's genuine freshness conditions; only marked tests need
to be singleton and disjoint from the already known positives. -/
def RequestValid (E : DeferredEvidence V) (r : DeferredRequest V) : Prop :=
  (∀ e ∈ r.bundle, ¬ e.IsDiag) ∧
    (r.exceptional = true → r.bundle.card=1 ∧ Disjoint E.present r.bundle)

/-- Every question of the list is valid for the evidence that the answers before it give. -/
def TraceValid (E : DeferredEvidence V) : List (DeferredRequest V × Bool) → Prop
  | [] => True
  | (r,b)::l => RequestValid E r ∧ TraceValid (E.record r.bundle b) l

/-- Number of marked tests (regardless of success). -/
def markedTests (t : List (DeferredRequest V × Bool)) : ℕ :=
  (t.filter fun o => o.1.exceptional).length

omit [Fintype V] [DecidableEq V] in
theorem markedTests_append (t s : List (DeferredRequest V × Bool)) :
    markedTests (t ++ s) = markedTests t + markedTests s := by simp [markedTests]

omit [Fintype V] [DecidableEq V] in
theorem transcript_bind (G : SimpleGraph V) (P : BundleProgram V α) (f : α → BundleProgram V β) :
    (P.bind f).transcript G = P.transcript G ++ (f (P.eval G)).transcript G := by
  induction P with
  | pure x => rfl
  | ask r next ih => simp only [bind,transcript,eval,ih,List.cons_append]

omit [Fintype V] in
theorem recordTranscript_append (E : DeferredEvidence V) (t s : List (DeferredRequest V × Bool)) :
    recordTranscript E (t++s) = recordTranscript (recordTranscript E t) s := by
  induction t generalizing E with
  | nil => rfl
  | cons o t ih => exact ih (E.record o.1.bundle o.2)

omit [Fintype V] in
theorem traceValid_append (E : DeferredEvidence V) (t s : List (DeferredRequest V × Bool)) :
    TraceValid E (t++s) ↔ TraceValid E t ∧ TraceValid (recordTranscript E t) s := by
  induction t generalizing E with
  | nil => simp [TraceValid,recordTranscript]
  | cons o t ih =>
    rcases o with ⟨r,b⟩
    simp only [List.cons_append,TraceValid,recordTranscript,ih,and_assoc]

/-- Truncate immediately before any invalid request or the (N+1)st marked
query. The program still uses the actual graph at each remaining request. -/
def prune (P : BundleProgram V α) (E : DeferredEvidence V) (N : ℕ) :
    BundleProgram V (Option α) :=
  match P with
  | .pure x => .pure (some x)
  | .ask r next =>
    if RequestValid E r ∧ (r.exceptional = true → 0<N) then
      .ask r fun b => prune (next b) (E.record r.bundle b) (N - if r.exceptional then 1 else 0)
    else .pure none

omit [Fintype V] in
theorem admissible_prune (P : BundleProgram V α) (E : DeferredEvidence V) (N : ℕ) :
    (prune P E N).Admissible E N := by
  induction P generalizing E N with
  | pure x => trivial
  | ask r next ih =>
    by_cases h : RequestValid E r ∧ (r.exceptional = true → 0<N)
    · rw [prune,ite_eq_left h]
      unfold Admissible
      refine ⟨h.1.1,?_⟩
      cases hr : r.exceptional
      · simpa [hr] using fun b => ih b (E.record r.bundle b) N
      · have hh := h.1.2 hr
        simpa [hr] using (show 0<N ∧ r.bundle.card=1 ∧ Disjoint E.present r.bundle ∧
          ∀ b, (prune (next b) (E.record r.bundle b) (N-1)).Admissible (E.record r.bundle b) (N-1) from
          ⟨h.2 hr,hh.1,hh.2,fun b => ih b (E.record r.bundle b) (N-1)⟩)
    · rw [prune,ite_eq_right h]; trivial

omit [Fintype V] in
theorem hits_prune_eq (G : SimpleGraph V) (P : BundleProgram V α) (E : DeferredEvidence V)
    (N : ℕ) (hValid : TraceValid E (P.transcript G))
    (hN : markedTests (P.transcript G) ≤ N) :
    (prune P E N).hits G = P.hits G := by
  induction P generalizing E N with
  | pure x => rfl
  | ask r next ih =>
    let b := decide (G ∈ bundleSuccess r.bundle)
    change RequestValid E r ∧ TraceValid (E.record r.bundle b) ((next b).transcript G) at hValid
    have hN' : (if r.exceptional then 1 else 0) + markedTests ((next b).transcript G) ≤ N := by
      cases hr : r.exceptional <;> simp [transcript,b,markedTests,hr] at hN ⊢ <;> omega
    have h : RequestValid E r ∧ (r.exceptional=true → 0<N) := by
      refine ⟨hValid.1,fun hr => ?_⟩
      simp [hr] at hN'
      omega
    rw [prune,ite_eq_left h]
    simp only [hits]
    change _ + (prune (next b) _ _).hits G = _ + (next b).hits G
    rw [ih b _ _ hValid.2]
    cases hr : r.exceptional <;> simp [hr] at hN' ⊢ <;> omega

/-- An actual path which is valid and has at most N marked tests satisfies
the exceptional union bound, without requiring any constraints on unrealized
branches of the original unpruned program. -/
theorem real_valid_marked_hits_le (p : I) (P : BundleProgram V α)
    (E : DeferredEvidence V) (N J : ℕ) (hE : E.loopless) :
    (G(V,p)).real (E.event ∩ {G | TraceValid E (P.transcript G) ∧
      markedTests (P.transcript G) ≤ N ∧ J ≤ P.hits G}) ≤
      (N.choose J : ℝ) * (p:ℝ)^J * (G(V,p)).real E.event := by
  apply (measureReal_mono (s₂ := E.event ∩ {G | J ≤ (prune P E N).hits G}) ?_).trans
  · exact real_marked_hits_le p _ E N J hE (admissible_prune P E N)
  · intro G hG
    refine ⟨hG.1,?_⟩
    change J ≤ (prune P E N).hits G
    rw [hits_prune_eq G P E N hG.2.1 hG.2.2.1]
    exact hG.2.2.2

end BundleProgram

end TopComb.RandomGraph

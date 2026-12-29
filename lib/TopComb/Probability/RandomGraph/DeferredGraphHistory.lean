module

public import TopComb.Probability.RandomGraph.DeferredBundleBounds
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Actual adaptive histories of deferred graph queries

A query asks whether every edge of a finite bundle is present. The boolean
answer reveals all its edges on success and only failure of the bundle on
failure. A policy may choose its next bundle using the entire realized history.
The fiber of every history is proved to coincide with the static event of
forced positive coordinates and failed bundles. Thus the Harris inequalities
apply to the actual history, not to a history conditioned on later good events.
-/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The constraints revealed by a deferred sequence of queries. A negative
singleton is a failed bundle, just like any other all-or-nothing failure. -/
structure DeferredEvidence (V : Type) [DecidableEq V] where
  /-- The edges that are known to be present. -/
  present : Finset (Sym2 V)
  /-- Sets of edges that are known not to be present as a whole. -/
  failed : Finset (Finset (Sym2 V))

/-- The exact event imposed by the recorded constraints. -/
def DeferredEvidence.event (E : DeferredEvidence V) : Set (SimpleGraph V) :=
  bundleSuccess E.present ∩ failedBundles id E.failed

/-- Update the constraints after a positive or negative bundle test. -/
def DeferredEvidence.record (E : DeferredEvidence V) (A : Finset (Sym2 V)) (b : Bool) :
    DeferredEvidence V :=
  if b then ⟨E.present ∪ A,E.failed⟩ else ⟨E.present,insert A E.failed⟩

omit [Fintype V] in
theorem DeferredEvidence.event_record_true (E : DeferredEvidence V) (A : Finset (Sym2 V)) :
    (E.record A true).event = E.event ∩ bundleSuccess A := by
  ext G
  simp only [DeferredEvidence.record, ite_true,DeferredEvidence.event,
    bundleSuccess_union,mem_inter_iff]
  tauto

omit [Fintype V] in
theorem DeferredEvidence.event_record_false (E : DeferredEvidence V) (A : Finset (Sym2 V)) :
    (E.record A false).event = E.event ∩ (bundleSuccess A)ᶜ := by
  ext G
  simp only [DeferredEvidence.record,Bool.false_eq_true,ite_false,DeferredEvidence.event,
    failedBundles,Set.mem_ofPred_eq,mem_inter_iff,mem_compl_iff,Finset.mem_insert,id_eq]
  constructor
  · rintro ⟨hP,hF⟩
    exact ⟨⟨hP,fun B hB => hF B (Or.inr hB)⟩,hF A (Or.inl rfl)⟩
  · rintro ⟨⟨hP,hF⟩,hA⟩
    refine ⟨hP,fun B hB => ?_⟩
    rcases hB with rfl | h
    · exact hA
    · exact hF B h

/-- A policy reads the entire earlier answer list (most recent first). -/
abbrev BundlePolicy (V : Type) := List Bool → Finset (Sym2 V)

/-- The actual adaptive transcript for a graph, padded by whatever query the
policy prescribes if the algorithm has already stopped. -/
def bundleTrace (P : BundlePolicy V) (G : SimpleGraph V) : ℕ → List Bool
  | 0 => []
  | k+1 => let t := bundleTrace P G k
    decide (G ∈ bundleSuccess (P t)) :: t

/-- Decode any transcript as definite edge presences and failed tests. -/
def decodeEvidence (P : BundlePolicy V) (E : DeferredEvidence V) :
    List Bool → DeferredEvidence V
  | [] => E
  | b::t => (decodeEvidence P E t).record (P t) b

omit [Fintype V] [DecidableEq V] in
@[simp] theorem length_bundleTrace (P : BundlePolicy V) (G : SimpleGraph V) (k : ℕ) :
    (bundleTrace P G k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bundleTrace,ih]

omit [Fintype V] in
/-- A decoded transcript is exactly the actual history fiber, intersected with
any initial evidence (e.g. the presence of the root clique). -/
theorem mem_decodeEvidence_iff (P : BundlePolicy V) (E : DeferredEvidence V)
    (G : SimpleGraph V) (t : List Bool) :
    G ∈ (decodeEvidence P E t).event ↔ G ∈ E.event ∧ bundleTrace P G t.length = t := by
  induction t with
  | nil => simp [decodeEvidence,bundleTrace]
  | cons b t ih =>
    cases b
    · rw [decodeEvidence, DeferredEvidence.event_record_false]
      simp only [mem_inter_iff,mem_compl_iff,ih,List.length_cons,bundleTrace,List.cons.injEq]
      constructor
      · rintro ⟨⟨hE,ht⟩,hn⟩
        exact ⟨hE,by simpa [ht] using hn,ht⟩
      · rintro ⟨hE,hb,ht⟩
        exact ⟨⟨hE,ht⟩,by simpa [ht] using hb⟩
    · rw [decodeEvidence,DeferredEvidence.event_record_true]
      simp only [mem_inter_iff,ih,List.length_cons,bundleTrace,List.cons.injEq]
      constructor
      · rintro ⟨⟨hE,ht⟩,hp⟩
        exact ⟨hE,by simpa [ht] using hp,ht⟩
      · rintro ⟨hE,hb,ht⟩
        exact ⟨⟨hE,ht⟩,by simpa [ht] using hb⟩

omit [Fintype V] in
/-- Exact set equality of the static and dynamic history events. -/
theorem decodeEvidence_event (P : BundlePolicy V) (E : DeferredEvidence V) (t : List Bool) :
    (decodeEvidence P E t).event =
      {G | G ∈ E.event ∧ bundleTrace P G t.length = t} := by
  ext G
  exact mem_decodeEvidence_iff P E G t

/-- Absence of diagonal edges in the forced-present evidence. -/
def DeferredEvidence.loopless (E : DeferredEvidence V) : Prop :=
  ∀ e ∈ E.present, ¬ e.IsDiag

omit [Fintype V] in
theorem DeferredEvidence.loopless_record (E : DeferredEvidence V) (A : Finset (Sym2 V))
    (b : Bool) (hE : E.loopless) (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    (E.record A b).loopless := by
  cases b
  · exact hE
  · intro e he
    exact (Finset.mem_union.1 he).elim (hE e) (hA e)

omit [Fintype V] in
theorem decodeEvidence_loopless (P : BundlePolicy V) (E : DeferredEvidence V)
    (t : List Bool) (hE : E.loopless) (hP : ∀ t e, e ∈ P t → ¬ e.IsDiag) :
    (decodeEvidence P E t).loopless := by
  induction t with
  | nil => exact hE
  | cons b t ih => exact DeferredEvidence.loopless_record _ _ _ ih (hP t)

/-- Harris's upper bound on the very next adaptive query in a realized
history. Freshness is disjointness from the decoded positive evidence. -/
theorem real_next_bundle_given_trace_le (p : I) (P : BundlePolicy V)
    (E : DeferredEvidence V) (t : List Bool)
    (hE : E.loopless) (hP : ∀ t e, e ∈ P t → ¬ e.IsDiag)
    (hfresh : Disjoint (decodeEvidence P E t).present (P t)) :
    (G(V,p)).real ({G | G ∈ E.event ∧ bundleTrace P G t.length = t} ∩
      bundleSuccess (P t)) ≤ (p : ℝ)^(P t).card *
        (G(V,p)).real {G | G ∈ E.event ∧ bundleTrace P G t.length = t} := by
  rw [← decodeEvidence_event]
  exact real_deferred_bundle_upper_with_forced p (decodeEvidence P E t).present (P t)
    id (decodeEvidence P E t).failed (decodeEvidence_loopless P E t hE hP)
    (hP t) hfresh

end TopComb.RandomGraph

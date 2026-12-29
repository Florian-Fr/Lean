module

public import TopComb.Probability.RandomGraph.DeferredQueryProgram

@[expose] public section

/-! # Adaptive exceptional-edge bound for actual graph query programs -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

theorem DeferredEvidence.real_record_add (p : I) (E : DeferredEvidence V)
    (A : Finset (Sym2 V)) :
    (G(V,p)).real (E.record A true).event + (G(V,p)).real (E.record A false).event =
      (G(V,p)).real E.event := by
  rw [DeferredEvidence.event_record_true, DeferredEvidence.event_record_false]
  rw [← measureReal_union (by rw [Set.disjoint_left]; exact fun G h1 h2 => h2.2 h1.2 : Disjoint (E.event ∩ bundleSuccess A)
    (E.event ∩ (bundleSuccess A)ᶜ)) (measurableSet_simpleGraph _)]
  congr 1
  ext G
  simp

namespace BundleProgram

variable {α : Type}

/-- Marked successes on a finite adaptive query program are bounded by the
binomial union bound, even with arbitrarily many intervening unmarked queries. -/
theorem real_marked_hits_le (p : I) (P : BundleProgram V α)
    (E : DeferredEvidence V) (N J : ℕ) (hE : E.loopless) (hP : P.Admissible E N) :
    (G(V,p)).real (E.event ∩ {G | J ≤ P.hits G}) ≤
      (N.choose J : ℝ) * (p : ℝ)^J * (G(V,p)).real E.event := by
  induction P generalizing E N J with
  | pure x =>
    cases J with
    | zero => simp
    | succ j => simp [hits]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)) measureReal_nonneg
  | ask r next ih =>
    cases J with
    | zero => simp
    | succ j =>
      have hloop := hP.1
      have hsplit := E.real_record_add p r.bundle
      cases hr : r.exceptional with
      | false =>
        have hcont : ∀ b, (next b).Admissible (E.record r.bundle b) N := by
          simpa [Admissible, hr] using hP.2
        have hset : E.event ∩ {G | j+1 ≤ (ask r next).hits G} =
            ((E.record r.bundle true).event ∩ {G | j+1 ≤ (next true).hits G}) ∪
            ((E.record r.bundle false).event ∩ {G | j+1 ≤ (next false).hits G}) := by
          ext G
          by_cases hg : G ∈ bundleSuccess r.bundle <;>
            simp [hits,hr,hg,DeferredEvidence.event_record_true,DeferredEvidence.event_record_false]
        rw [hset]
        calc
          _ ≤ _ + _ := measureReal_union_le _ _
          _ ≤ _ := add_le_add
            (ih true _ _ _ (E.loopless_record _ _ hE hloop) (hcont true))
            (ih false _ _ _ (E.loopless_record _ _ hE hloop) (hcont false))
          _ = _ := by rw [← mul_add,hsplit]
      | true =>
        have hdata : 0 < N ∧ r.bundle.card=1 ∧ Disjoint E.present r.bundle ∧
            ∀ b, (next b).Admissible (E.record r.bundle b) (N-1) := by
          simpa [Admissible,hr] using hP.2
        obtain ⟨hN,hcard,hfresh,hcont⟩ := hdata
        have hset : E.event ∩ {G | j+1 ≤ (ask r next).hits G} =
            ((E.record r.bundle true).event ∩ {G | j ≤ (next true).hits G}) ∪
            ((E.record r.bundle false).event ∩ {G | j+1 ≤ (next false).hits G}) := by
          ext G
          by_cases hg : G ∈ bundleSuccess r.bundle
          · simp [hits,hr,hg,DeferredEvidence.event_record_true,DeferredEvidence.event_record_false,
              Nat.add_comm 1]
          · simp [hits,hr,hg,DeferredEvidence.event_record_true,DeferredEvidence.event_record_false]
        have hpos : (G(V,p)).real (E.record r.bundle true).event ≤
            (p:ℝ) * (G(V,p)).real E.event := by
          rw [DeferredEvidence.event_record_true]
          simpa [DeferredEvidence.event,hcard] using
            real_deferred_bundle_upper_with_forced p E.present r.bundle id E.failed hE hloop hfresh
        have hneg : (G(V,p)).real (E.record r.bundle false).event ≤
            (G(V,p)).real E.event := by
          rw [DeferredEvidence.event_record_false]
          exact measureReal_mono inter_subset_left
        rw [hset]
        calc
          _ ≤ _ + _ := measureReal_union_le _ _
          _ ≤ _ := add_le_add
            (ih true _ _ _ (E.loopless_record _ _ hE hloop) (hcont true))
            (ih false _ _ _ (E.loopless_record _ _ hE hloop) (hcont false))
          _ ≤ (↑((N-1).choose j) * (p:ℝ)^j) * ((p:ℝ) * (G(V,p)).real E.event) +
              (↑((N-1).choose (j+1)) * (p:ℝ)^(j+1)) * (G(V,p)).real E.event :=
            add_le_add (mul_le_mul_of_nonneg_left hpos (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)))
              (mul_le_mul_of_nonneg_left hneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)))
          _ = _ := by
            have he : N.choose (j+1) = (N-1).choose j + (N-1).choose (j+1) := by
              have hn : N-1+1=N := by omega
              conv_lhs => rw [← hn, Nat.choose_succ_succ]
            rw [he, Nat.cast_add, pow_succ]
            ring

end BundleProgram
end TopComb.RandomGraph

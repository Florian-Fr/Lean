import RandomThresholds.ActualMergerWitness
import RandomThresholds.PoolMomentsTransfer
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open TopComb.RandomGraph

/-- The actual LM terminal-partition consequence of deterministic test
extraction and sharp hierarchy entropy. The test alphabet contains exactly
the genuinely sampled original triples. -/
theorem lm_actual_merger_terminal_whp {c : ℝ}
    (L M : ℕ → ℕ) (allow : ℕ → ℕ → ℕ)
    {κ κ' : ℕ → Type*}
    (small : ∀ n, Finset (κ n)) (C : ∀ n, κ n → TestedCandidate (Fin n) (Finset (Fin n)))
    (large : ∀ n, Finset (κ' n)) (T : ∀ n, κ' n → Finset (Finset (Fin n)))
    (hT : ∀ n, ∀ x ∈ small n, ∀ t ∈ (C n x).tests, t.card=3)
    (hL : ∀ᶠ n : ℕ in atTop, 1<L n)
    (hlarge : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      (⋃ x ∈ large n, testEvent (T n x))) atTop (𝓝 0))
    (hmass : Tendsto (fun n =>
      (∑ v : Fin n, rootCandidateWeight (scaledParam 2 c n) (small n) (C n) v)/(n:ℝ))
       atTop (𝓝 0))
    (hoversize : ∀ n Y (F : Finset (Finset (Fin n))), 2 ≤ F.card →
      (↑F : Set (Finset (Fin n))).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate (lmMergerObstruction Y (M n) (allow n)) A ∧ A.card<L n) →
      lmMergerObstruction Y (M n) (allow n) F → L n ≤ (mergeUnion F).card →
      ∃ w ∈ large n, Y ∈ testEvent (T n w))
    (hcover : ∀ n Y A, A ∈ smallCandidateSets (lmMergerObstruction Y (M n) (allow n)) (L n) →
      ∃ w ∈ small n, A=(C n w).labels ∧ Y ∈ testEvent (C n w).tests) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ P, LowerTerminal (lmMergerObstruction Y (M n) (allow n)) (L n) ((n:ℝ)/1000) P})
      atTop (𝓝 1) := by
  have H := terminal_merger_whp_from_certificates
    (V:=fun n => Fin n) (ι:=fun n => Finset (Fin n))
    (fun n => {s : Finset (Fin n) | s.card=3}) (scaledParam 2 c)
    (fun n Y => lmMergerObstruction Y (M n) (allow n)) L small C large T
    hT (by filter_upwards [eventually_gt_atTop 0] with n hn; simpa using hn)
    hL hlarge (by simpa using hmass) hoversize hcover (ε:=1/1000) (by norm_num)
  refine H.congr ?_
  intro n
  congr 1
  ext Y
  simp only [Set.mem_ofPred_eq,Fintype.card_fin,LowerTerminal]
  constructor <;> rintro ⟨P,hc,hs,ht,hb⟩ <;>
    exact ⟨P,hc,hs,ht,by convert hb using 1; ring⟩

/-- Same actual terminal consequence for flag graphs. Sampling independent
diagonal coordinates in the Bernoulli representation is irrelevant, as
verified by the exact map to the simple graph law. -/
theorem flag_actual_merger_terminal_whp {c : ℝ}
    (L M : ℕ → ℕ) {κ κ' : ℕ → Type*}
    (small : ∀ n, Finset (κ n)) (C : ∀ n, κ n → TestedCandidate (Fin n) (Sym2 (Fin n)))
    (large : ∀ n, Finset (κ' n)) (T : ∀ n, κ' n → Finset (Sym2 (Fin n)))
    (hL : ∀ᶠ n : ℕ in atTop, 1<L n)
    (hlarge : Tendsto (fun n => (setBernoulli (Set.univ : Set (Sym2 (Fin n)))
      (scaledParam 3 c n)).real (⋃ x ∈ large n,testEvent (T n x))) atTop (𝓝 0))
    (hmass : Tendsto (fun n =>
      (∑ v : Fin n, rootCandidateWeight (scaledParam 3 c n) (small n) (C n) v)/(n:ℝ))
       atTop (𝓝 0))
    (hoversize : ∀ n (ω : Set (Sym2 (Fin n))) (F : Finset (Finset (Fin n))), 2 ≤ F.card →
      (↑F : Set (Finset (Fin n))).PairwiseDisjoint id →
      (∀ A ∈ F, MergerCandidate (flagMergerObstruction (SimpleGraph.fromEdgeSet ω) (M n)) A ∧ A.card<L n) →
      flagMergerObstruction (SimpleGraph.fromEdgeSet ω) (M n) F → L n ≤ (mergeUnion F).card →
      ∃ w ∈ large n, ω ∈ testEvent (T n w))
    (hcover : ∀ n (ω : Set (Sym2 (Fin n))) A,
      A ∈ smallCandidateSets (flagMergerObstruction (SimpleGraph.fromEdgeSet ω) (M n)) (L n) →
      ∃ w ∈ small n,A=(C n w).labels ∧ ω ∈ testEvent (C n w).tests) :
    WHP (scaledParam 3 c) (fun n G => ∃ P,
      LowerTerminal (flagMergerObstruction G (M n)) (L n) ((n:ℝ)/10000000) P) := by
  have H := terminal_merger_whp_from_certificates
    (V:=fun n => Fin n) (ι:=fun n => Sym2 (Fin n))
    (fun _ => Set.univ) (scaledParam 3 c)
    (fun n ω => flagMergerObstruction (SimpleGraph.fromEdgeSet ω) (M n)) L small C large T
    (fun _ _ _ => Set.subset_univ _) (by filter_upwards [eventually_gt_atTop 0] with n hn; simpa using hn)
    hL hlarge (by simpa using hmass) hoversize hcover (ε:=1/10000000) (by norm_num)
  refine H.congr ?_
  intro n
  change _ = (flagGraphLaw n _).real _
  rw [flagGraphLaw,← bernoulli_all_map_graph]
  simp only [measureReal_def]
  rw [Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  congr 2
  ext ω
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,Fintype.card_fin,LowerTerminal]
  constructor <;> rintro ⟨P,hc,hs,ht,hb⟩ <;>
    exact ⟨P,hc,hs,ht,by convert hb using 1; ring⟩

end RandomThresholds

import RandomThresholds.Hierarchy

/-!
# Actual finite test certificates for adaptive mergers

A candidate class is certified by finitely many original random tests on its labels.
At a merger, crossing tests meet more than one child, and cannot coincide with an
internal test. The following proofs justify multiplication of probabilities for actual
encoded certificates, even when the eventual partition is chosen adaptively from the
random sample.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

variable {V ι κ : Type*}

/-- A candidate contains its actual (not projected) vertex labels and tested coordinates. -/
structure TestedCandidate (V ι : Type*) where
  labels : Finset V
  tests : Finset ι

/-- Every test lies entirely on the candidate labels. -/
def TestedCandidate.Internal (support : ι → Finset V) (C : TestedCandidate V ι) : Prop :=
  ∀ t ∈ C.tests, support t ⊆ C.labels

/-- Distinct disjoint candidate classes use disjoint actual tests. Nonempty supports
are necessary, and hold for original graph edges and LM triangle tests. -/
theorem candidate_tests_disjoint (support : ι → Finset V)
    {A B : TestedCandidate V ι}
    (hsupport : ∀ t ∈ A.tests, (support t).Nonempty)
    (hA : A.Internal support) (hB : B.Internal support)
    (hAB : Disjoint A.labels B.labels) : Disjoint A.tests B.tests := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨v,hv⟩ := hsupport t ht
  exact Finset.disjoint_left.mp hAB (hA t ht hv) (hB t ht' hv)

/-- LCA isolation: any two merger nodes have disjoint label sets or one lies
inside a single child of the other. A node's genuinely crossing test cannot
be allocated to both. -/
theorem laminar_crossing_tests_pairwiseDisjoint
    (support : ι → Finset V)
    (F : Finset κ) (S : κ → Finset V) (children : κ → Finset κ)
    (T : κ → Finset ι) (hsupport : ∀ i ∈ F, ∀ t ∈ T i, (support t).Nonempty)
    (hlaminar : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      Disjoint (S i) (S j) ∨ (∃ k ∈ children i, S j ⊆ S k) ∨
        (∃ k ∈ children j, S i ⊆ S k))
    (hlocal : ∀ i ∈ F, ∀ t ∈ T i, support t ⊆ S i)
    (hcross : ∀ i ∈ F, ∀ t ∈ T i, ∀ k ∈ children i, ¬ support t ⊆ S k) :
    (↑F : Set κ).PairwiseDisjoint T := by
  intro i hi j hj hij
  change Disjoint (T i) (T j)
  rw [Finset.disjoint_left]
  intro t ht ht'
  rcases hlaminar i hi j hj hij with hd | h | h
  · obtain ⟨v,hv⟩ := hsupport i hi t ht
    exact Finset.disjoint_left.mp hd (hlocal i hi t ht hv) (hlocal j hj t ht' hv)
  · obtain ⟨k,hk,hsub⟩ := h
    exact hcross i hi t ht k hk ((hlocal j hj t ht').trans hsub)
  · obtain ⟨k,hk,hsub⟩ := h
    exact hcross j hj t ht' k hk ((hlocal i hi t ht).trans hsub)

/-- The actual test count and law for an entire laminar hierarchy with local
density budgets. -/
theorem real_laminar_hierarchy [DecidableEq ι]
    (support : ι → Finset V) (u : Set ι) (hsupport : ∀ t ∈ u, (support t).Nonempty)
    (p : unitInterval) (F : Finset κ)
    (S : κ → Finset V) (children : κ → Finset κ) (T : κ → Finset ι)
    (d : ℕ) (a h : κ → ℕ)
    (hlaminar : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      Disjoint (S i) (S j) ∨ (∃ k ∈ children i, S j ⊆ S k) ∨
        (∃ k ∈ children j, S i ⊆ S k))
    (hlocal : ∀ i ∈ F, ∀ t ∈ T i, support t ⊆ S i)
    (hcross : ∀ i ∈ F, ∀ t ∈ T i, ∀ k ∈ children i, ¬ support t ⊆ S k)
    (hT : ∀ i ∈ F, (↑(T i) : Set ι) ⊆ u)
    (hbudget : ∀ i ∈ F, (T i).card = d*a i+h i) :
    (setBernoulli u p).real (testEvent (F.biUnion T)) =
      (p : ℝ)^(d*(∑ i ∈ F, a i)+(∑ i ∈ F, h i)) := by
  have hdisj := laminar_crossing_tests_pairwiseDisjoint support F S children T
    (fun i hi t ht => hsupport t (hT i hi ht)) hlaminar hlocal hcross
  have hsub : (↑(F.biUnion T) : Set ι) ⊆ u := by
    intro t ht
    obtain ⟨i,hi,hti⟩ := Finset.mem_biUnion.mp ht
    exact hT i hi hti
  rw [real_testEvent u p _ hsub,
    card_hierarchy_tests_general F T d a h hdisj hbudget]

section Merge
variable [DecidableEq V] [DecidableEq ι]

/-- Parent certificate built from q children and original top tests. -/
def mergeCandidate {q : ℕ} (C : Fin q → TestedCandidate V ι) (top : Finset ι) :
    TestedCandidate V ι :=
  ⟨univ.biUnion (fun i => (C i).labels), (univ.biUnion (fun i => (C i).tests)) ∪ top⟩

/-- A merge certificate remains an internal certificate on its union of labels. -/
theorem mergeCandidate_internal {q : ℕ} (support : ι → Finset V)
    (C : Fin q → TestedCandidate V ι) (top : Finset ι)
    (hC : ∀ i, (C i).Internal support)
    (htop : ∀ t ∈ top, support t ⊆ (mergeCandidate C top).labels) :
    (mergeCandidate C top).Internal support := by
  intro t ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨i,mem_univ _,hC i t hi hv⟩
  · exact htop t h

/-- Exact original-label count for disjoint merger children. -/
theorem mergeCandidate_label_card {q : ℕ} (C : Fin q → TestedCandidate V ι)
    (top : Finset ι) (hdisj : (Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C i).labels)) :
    (mergeCandidate C top).labels.card = ∑ i, (C i).labels.card := by
  unfold mergeCandidate
  apply Finset.card_biUnion
  simpa using hdisj

/-- The parent's probability is the product of the probabilities of its disjoint
children and the genuinely crossing top tests. This is an exact identity,
not an independence assumption about a randomly chosen partition. -/
theorem mergeCandidate_probability {q : ℕ} (support : ι → Finset V)
    (u : Set ι) (hsupport : ∀ t ∈ u, (support t).Nonempty) (p : unitInterval)
    (C : Fin q → TestedCandidate V ι) (top : Finset ι)
    (hC : ∀ i, (C i).Internal support)
    (hdisj : (Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C i).labels))
    (hcross : ∀ t ∈ top, ∀ i, ¬ support t ⊆ (C i).labels)
    (hu : ∀ i, (↑(C i).tests : Set ι) ⊆ u)
    (htop : (↑top : Set ι) ⊆ u) :
    (setBernoulli u p).real (testEvent (mergeCandidate C top).tests) =
      (p : ℝ)^top.card * ∏ i, (p : ℝ)^(C i).tests.card := by
  have hd : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      (fun i => (C i).tests) := by
    intro i _ j _ hij
    exact candidate_tests_disjoint support (fun t ht => hsupport t (hu i ht)) (hC i) (hC j)
      (hdisj (Set.mem_univ _) (Set.mem_univ _) hij)
  have hdtop : Disjoint (univ.biUnion (fun i => (C i).tests)) top := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    exact hcross t ht' i (hC i t hi)
  have hu' : (↑(univ.biUnion (fun i => (C i).tests)) : Set ι) ⊆ u := by
    intro t ht
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    exact hu i hi
  rw [mergeCandidate, real_testEvent_union u p _ _ hu' htop hdtop,
    real_testEvent_biUnion u p univ (fun i => (C i).tests) (fun i _ => hu i) hd,
    real_testEvent u p top htop]
  simp_rw [real_testEvent u p _ (hu _)]
  exact mul_comm _ _


/-- A sum over any valid subset of ordered choices and top encodings can be
bounded by the product of the child sums and the number of top encodings.
This justifies dropping invalid or intersecting tuples only *after*
individual valid certificates have been charged their actual probability. -/
theorem weighted_valid_tuple_sum_le {q : ℕ} {η : Type*}
    (F : Fin q → Finset κ) (B : Finset η)
    (good : Finset (η × (Fin q → κ)))
    (w : Fin q → κ → ℝ) (b : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hb : 0 ≤ b)
    (hgood : ∀ x ∈ good, x.1 ∈ B ∧ ∀ i, x.2 i ∈ F i) :
    (∑ x ∈ good, b * ∏ i, w i (x.2 i)) ≤
      (B.card : ℝ) * b * ∏ i, ∑ v ∈ F i, w i v := by
  classical
  have hsub : good ⊆ B.product (Fintype.piFinset F) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨(hgood x hx).1,Fintype.mem_piFinset.mpr (hgood x hx).2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
    mul_nonneg hb (Finset.prod_nonneg fun i _ => hw i (x.2 i)))).trans_eq ?_
  refine (Finset.sum_product B (Fintype.piFinset F)
    (fun x : η × (Fin q → κ) => b * ∏ i, w i (x.2 i))).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.prod_univ_sum]
  ring

/-- Finite certificate family with actual top tests and disjoint child classes.
The weighted sum counts all candidate encodings (multiplicity is harmless).
The only coding input is the available finite set B of top encodings and
the deterministic set of valid tuples. -/
theorem actual_merged_family_first_moment {q : ℕ} {η : Type*}
    (support : ι → Finset V) (u : Set ι) (hsupport : ∀ t ∈ u, (support t).Nonempty)
    (p : unitInterval)
    (F : Fin q → Finset κ) (B : Finset η)
    (C : Fin q → κ → TestedCandidate V ι) (top : η → (Fin q → κ) → Finset ι)
    (good : Finset (η × (Fin q → κ))) (r : ℕ)
    (hgood : ∀ x ∈ good, x.1 ∈ B ∧ ∀ i, x.2 i ∈ F i)
    (hinternal : ∀ x ∈ good, ∀ i, (C i (x.2 i)).Internal support)
    (hdisj : ∀ x ∈ good, (Set.univ : Set (Fin q)).PairwiseDisjoint
      (fun i => (C i (x.2 i)).labels))
    (hcross : ∀ x ∈ good, ∀ t ∈ top x.1 x.2, ∀ i, ¬ support t ⊆ (C i (x.2 i)).labels)
    (hu : ∀ x ∈ good, ∀ i, (↑(C i (x.2 i)).tests : Set ι) ⊆ u)
    (htop : ∀ x ∈ good, (↑(top x.1 x.2) : Set ι) ⊆ u)
    (hr : ∀ x ∈ good, r ≤ (top x.1 x.2).card) :
    (∑ x ∈ good, (setBernoulli u p).real
        (testEvent (mergeCandidate (fun i => C i (x.2 i)) (top x.1 x.2)).tests)) ≤
      (B.card : ℝ) * (p : ℝ)^r * ∏ i, ∑ v ∈ F i, (p : ℝ)^(C i v).tests.card := by
  calc
    _ ≤ ∑ x ∈ good, (p : ℝ)^r * ∏ i, (p : ℝ)^(C i (x.2 i)).tests.card := by
      refine Finset.sum_le_sum fun x hx => ?_
      have heq := mergeCandidate_probability support u hsupport p
        (fun i => C i (x.2 i)) (top x.1 x.2) (hinternal x hx) (hdisj x hx)
        (hcross x hx) (hu x hx) (htop x hx)
      rw [heq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.2.1 p.2.2 (hr x hx))
        (Finset.prod_nonneg fun _ _ => pow_nonneg p.2.1 _)
    _ ≤ _ := weighted_valid_tuple_sum_le F B good
      (fun i v => (p : ℝ)^(C i v).tests.card) ((p : ℝ)^r)
      (fun _ _ => pow_nonneg p.2.1 _) (pow_nonneg p.2.1 _) hgood

/-- Probability that any valid encoding is realized: an actual union of original
test events, prior to choosing an adaptive terminal partition. -/
theorem actual_merged_family_union_bound {q : ℕ} {η : Type*}
    (support : ι → Finset V) (u : Set ι) (hsupport : ∀ t ∈ u, (support t).Nonempty)
    (p : unitInterval)
    (F : Fin q → Finset κ) (B : Finset η)
    (C : Fin q → κ → TestedCandidate V ι) (top : η → (Fin q → κ) → Finset ι)
    (good : Finset (η × (Fin q → κ))) (r : ℕ)
    (hgood : ∀ x ∈ good, x.1 ∈ B ∧ ∀ i, x.2 i ∈ F i)
    (hinternal : ∀ x ∈ good, ∀ i, (C i (x.2 i)).Internal support)
    (hdisj : ∀ x ∈ good, (Set.univ : Set (Fin q)).PairwiseDisjoint
      (fun i => (C i (x.2 i)).labels))
    (hcross : ∀ x ∈ good, ∀ t ∈ top x.1 x.2, ∀ i, ¬ support t ⊆ (C i (x.2 i)).labels)
    (hu : ∀ x ∈ good, ∀ i, (↑(C i (x.2 i)).tests : Set ι) ⊆ u)
    (htop : ∀ x ∈ good, (↑(top x.1 x.2) : Set ι) ⊆ u)
    (hr : ∀ x ∈ good, r ≤ (top x.1 x.2).card) :
    (setBernoulli u p).real (⋃ x ∈ good,
        testEvent (mergeCandidate (fun i => C i (x.2 i)) (top x.1 x.2)).tests) ≤
      (B.card : ℝ) * (p : ℝ)^r * ∏ i, ∑ v ∈ F i, (p : ℝ)^(C i v).tests.card := by
  exact (measureReal_biUnion_finset_le _ _).trans
    (actual_merged_family_first_moment support u hsupport p F B C top good r hgood
      hinternal hdisj hcross hu htop hr)


end Merge

variable [DecidableEq V]

/-- Actual total weight of candidate encodings incident to a root label. -/
def rootCandidateWeight (p : unitInterval) (F : Finset κ)
    (C : κ → TestedCandidate V ι) (v : V) : ℝ :=
  ∑ x ∈ F, if v ∈ (C x).labels then (p : ℝ)^(C x).tests.card else 0

/-- The rooted/unrooted averaging identity s/n is exact whenever all candidates
have s distinct original labels. No assumption about identical projected
label sets is made. -/
theorem rootCandidateWeight_sum [Fintype V] (p : unitInterval) (F : Finset κ)
    (C : κ → TestedCandidate V ι) (s : ℕ)
    (hsize : ∀ x ∈ F, (C x).labels.card = s) :
    ∑ v : V, rootCandidateWeight p F C v =
      (s : ℝ) * ∑ x ∈ F, (p : ℝ)^(C x).tests.card := by
  unfold rootCandidateWeight
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, hsize x hx]

/-- The probability a fixed root lies in some realized candidate certificate
is bounded by its weighted encoding count. -/
theorem root_candidate_event_bound (u : Set ι) (p : unitInterval)
    (F : Finset κ) (C : κ → TestedCandidate V ι) (v : V)
    (hT : ∀ x ∈ F, (↑(C x).tests : Set ι) ⊆ u) :
    (setBernoulli u p).real
      (⋃ x ∈ F.filter (fun x => v ∈ (C x).labels), testEvent (C x).tests) ≤
      rootCandidateWeight p F C v := by
  unfold rootCandidateWeight
  rw [← Finset.sum_filter]
  exact test_certificate_union_bound u p _ (fun x => (C x).tests)
    (fun x hx => hT x (Finset.mem_filter.mp hx).1)

/-- An actual counted root event in a finite probability space. -/
def rootEventCount {Ω α : Type*} (F : Finset α) (E : α → Set Ω) : Ω → ℝ :=
  fun ω => ∑ i ∈ F, (E i).indicator (1 : Ω → ℝ) ω

theorem rootEventCount_nonneg {Ω α : Type*} (F : Finset α) (E : α → Set Ω) (ω : Ω) :
    0 ≤ rootEventCount F E ω := by
  unfold rootEventCount
  exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Markov's inequality for the actual number of exceptional root events. -/
theorem rootEventCount_markov {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Finset α) (E : α → Set Ω)
    (hE : ∀ i ∈ F, MeasurableSet (E i)) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ rootEventCount F E ω} ≤
      (∑ i ∈ F, μ.real (E i))/a := by
  have hin : Integrable (rootEventCount F E) μ := by
    unfold rootEventCount
    exact integrable_finsetSum _ fun i hi => (integrable_const (1 : ℝ)).indicator (hE i hi)
  have hI : ∫ ω, rootEventCount F E ω ∂μ = ∑ i ∈ F, μ.real (E i) :=
    PaperLib.ProbabilityTheory.integral_sum_indicator_one μ F E hE
  rw [← hI, le_div_iff₀ ha, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (rootEventCount_nonneg F E)) hin a

/-- If the weighted expected candidate mass per original label tends to zero,
then the probability that any fixed positive fraction of labels is exceptional
tends to zero. This is a Markov statement for the actual random root events. -/
theorem root_candidate_fraction_vanish {V κ ι : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Finite (ι n)]
    (u : ∀ n, Set (ι n)) (p : ℕ → unitInterval) (F : ∀ n, Finset (κ n))
    (C : ∀ n, κ n → TestedCandidate (V n) (ι n))
    (hT : ∀ n, ∀ x ∈ F n, (↑(C n x).tests : Set (ι n)) ⊆ u n)
    (E : ∀ n, V n → Set (Set (ι n)))
    (hE : ∀ n v, E n v = ⋃ x ∈ (F n).filter (fun x => v ∈ (C n x).labels),
      testEvent (C n x).tests)
    (hV : ∀ᶠ n : ℕ in Filter.atTop, 0 < Fintype.card (V n))
    (hmass : Filter.Tendsto (fun n =>
      (∑ v : V n, rootCandidateWeight (p n) (F n) (C n) v)/(Fintype.card (V n) : ℝ))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n => (setBernoulli (u n) (p n)).real
      {ω | ε*(Fintype.card (V n) : ℝ) ≤ rootEventCount Finset.univ (E n) ω})
      Filter.atTop (nhds 0) := by
  have hh : Filter.Tendsto (fun n =>
      ((∑ v : V n, rootCandidateWeight (p n) (F n) (C n) v)/(Fintype.card (V n) : ℝ))/ε)
      Filter.atTop (nhds 0) := by simpa using hmass.div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hV] with n hn
  have hp : 0 < (Fintype.card (V n) : ℝ) := by exact_mod_cast hn
  have hm : ∀ v : V n, (setBernoulli (u n) (p n)).real (E n v) ≤
      rootCandidateWeight (p n) (F n) (C n) v := by
    intro v
    rw [hE]
    exact root_candidate_event_bound (u n) (p n) (F n) (C n) v (hT n)
  calc
    _ ≤ (∑ v : V n, (setBernoulli (u n) (p n)).real (E n v)) /
        (ε*(Fintype.card (V n) : ℝ)) :=
      rootEventCount_markov _ _ _ (fun i _ => (Set.toFinite _).measurableSet) (mul_pos hε hp)
    _ ≤ (∑ v : V n, rootCandidateWeight (p n) (F n) (C n) v) /
        (ε*(Fintype.card (V n) : ℝ)) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => hm v) (mul_pos hε hp).le
    _ = _ := by ring


/-- The arity-deficit identity for an actual finite rooted hierarchy: children
partition all nonroot nodes, and internal nodes have at least one child.
The number of leaves is s, hence the sum of q-1 over internal nodes is s-1. -/
theorem hierarchy_arity_deficit {α : Type*} [DecidableEq α]
    (L I : Finset α) (r : α) (children : α → Finset α)
    (hLI : Disjoint L I) (hr : r ∈ L ∪ I)
    (hchild : (↑I : Set α).PairwiseDisjoint children)
    (hcover : I.biUnion children = (L ∪ I).erase r)
    (hnonempty : ∀ i ∈ I, (children i).Nonempty) :
    ∑ i ∈ I, ((children i).card - 1) = L.card-1 := by
  have hsum : ∑ i ∈ I, (children i).card = L.card+I.card-1 := by
    rw [← Finset.card_biUnion hchild, hcover, Finset.card_erase_of_mem hr,
      Finset.card_union_of_disjoint hLI]
  have hs : ∑ i ∈ I, ((children i).card-1) + I.card = ∑ i ∈ I, (children i).card := by
    rw [← (show (∑ _i ∈ I, (1 : ℕ)) = I.card by simp), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Nat.sub_add_cancel (Finset.Nonempty.card_pos (hnonempty i hi))
  have hL : 1 ≤ L.card := by
    by_contra! hn
    have hcard : L.card = 0 := by omega
    have hI : 0 < I.card := by
      rw [Finset.card_eq_zero] at hcard
      rw [hcard, empty_union] at hr
      exact Finset.card_pos.mpr ⟨r,hr⟩
    omega
  omega

/-- Nonempty support for every original LM triangle. -/
theorem lm_triangle_support_nonempty {n : ℕ} (t : Finset (Fin n)) (ht : t.card = 3) :
    t.Nonempty := Finset.card_pos.mp (by omega)

/-- Nonempty support for every graph test (including the diagonal coordinates
which are not sampled). -/
theorem sym2_support_nonempty {V : Type*} [DecidableEq V] (e : Sym2 V) :
    e.toFinset.Nonempty := by
  induction e using Sym2.ind with
  | _ a b =>
    exact ⟨a, Sym2.mem_toFinset.mpr (by simp)⟩

/-- Exact original LM triangle sampling for a laminar hierarchy whose node budgets
are expressed by arity deficit and excess. -/
theorem lm_laminar_hierarchy_probability {n : ℕ} (p : unitInterval)
    (F : Finset κ) (S : κ → Finset (Fin n)) (children : κ → Finset κ)
    (T : κ → Finset (Finset (Fin n))) (a h : κ → ℕ)
    (hlaminar : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      Disjoint (S i) (S j) ∨ (∃ k ∈ children i, S j ⊆ S k) ∨
        (∃ k ∈ children j, S i ⊆ S k))
    (hlocal : ∀ i ∈ F, ∀ t ∈ T i, t ⊆ S i)
    (hcross : ∀ i ∈ F, ∀ t ∈ T i, ∀ k ∈ children i, ¬ t ⊆ S k)
    (hT : ∀ i ∈ F, ∀ t ∈ T i, t.card = 3)
    (hbudget : ∀ i ∈ F, (T i).card = 2*a i+h i) :
    (lmLaw n p).real (testEvent (F.biUnion T)) =
      (p : ℝ)^(2*(∑ i ∈ F, a i)+(∑ i ∈ F, h i)) := by
  exact real_laminar_hierarchy (fun t => t) {t | t.card=3}
    (fun t ht => lm_triangle_support_nonempty t ht) p F S children T 2 a h
    hlaminar hlocal hcross hT hbudget

/-- Exact original random graph sampling for a laminar hierarchy. The event is
stated in the actual graph law, and the original edges are not quotient edges. -/
theorem flag_laminar_hierarchy_probability {n : ℕ} (p : unitInterval)
    (F : Finset κ) (S : κ → Finset (Fin n)) (children : κ → Finset κ)
    (T : κ → Finset (Sym2 (Fin n))) (a h : κ → ℕ)
    (hlaminar : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      Disjoint (S i) (S j) ∨ (∃ k ∈ children i, S j ⊆ S k) ∨
        (∃ k ∈ children j, S i ⊆ S k))
    (hlocal : ∀ i ∈ F, ∀ t ∈ T i, t.toFinset ⊆ S i)
    (hcross : ∀ i ∈ F, ∀ t ∈ T i, ∀ k ∈ children i, ¬ t.toFinset ⊆ S k)
    (hT : ∀ i ∈ F, ∀ t ∈ T i, ¬ t.IsDiag)
    (hbudget : ∀ i ∈ F, (T i).card = 3*a i+h i) :
    (flagGraphLaw n p).real {G | ∀ t ∈ F.biUnion T, t ∈ G.edgeSet} =
      (p : ℝ)^(3*(∑ i ∈ F, a i)+(∑ i ∈ F, h i)) := by
  have hd := laminar_crossing_tests_pairwiseDisjoint Sym2.toFinset
    F S children T (fun _ _ t _ => sym2_support_nonempty t) hlaminar hlocal hcross
  rw [flagGraphLaw_real_tests n p _ (fun t ht => by
    obtain ⟨i,hi,hti⟩ := Finset.mem_biUnion.mp ht
    exact hT i hi t hti), card_hierarchy_tests_general F T 3 a h hd hbudget]

end RandomThresholds

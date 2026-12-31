import TopComb.Expansion.RandomComplex.Basic
import TopComb.Probability.RandomGraph.InducedCopies

/-!
# Independent actual tests

The random tests in the two quotient-count arguments are original faces (Linial–Meshulam)
or original edges (the binomial random graph), not projected cells. A finite set of
distinct tests carries one factor of the sampling probability per test.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Finset unitInterval
open scoped ENNReal

namespace RandomThresholds

variable {ι : Type*} {κ : Type*}

/-- The event that every prescribed test in a finite set is present. -/
def testEvent (T : Finset ι) : Set (Set ι) := {ω | ∀ i ∈ T, i ∈ ω}

/-- Simultaneous present and absent tests. The two finite test sets are required to be disjoint
in the probability theorem. -/
def signedTestEvent (A B : Finset ι) : Set (Set ι) :=
  {ω | (∀ i ∈ A, i ∈ ω) ∧ (∀ i ∈ B, i ∉ ω)}

theorem testEvent_union [DecidableEq ι] (A B : Finset ι) :
    testEvent (A ∪ B) = testEvent A ∩ testEvent B := by
  ext ω
  simp only [testEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨hA,hB⟩ i (hi | hi)
    · exact hA i hi
    · exact hB i hi

/-- Exact product probability for a finite set of present tests. -/
theorem real_testEvent (u : Set ι) (p : unitInterval) (T : Finset ι)
    (hT : (↑T : Set ι) ⊆ u) :
    (setBernoulli u p).real (testEvent T) = (p : ℝ) ^ T.card := by
  rw [measureReal_def, setBernoulli_apply']
  have h1 : (fun q : ι → Prop => {i | q i}) ⁻¹' testEvent T =
      Set.pi (T : Set ι) fun _ => {True} := by
    ext q
    simp [testEvent, Set.mem_pi]
  rw [h1, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.singleton _, ENNReal.toReal_prod,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← measureReal_def, bernoulliMeasure_real_apply_of_mem_of_notMem _
    (MeasurableSet.singleton _) (by simp [hT hi]) (by simp)]

/-- Exact probability for disjoint present and absent tests. -/
theorem real_signedTestEvent [DecidableEq ι] (u : Set ι) (p : unitInterval)
    (A B : Finset ι) (hA : (↑A : Set ι) ⊆ u) (hB : (↑B : Set ι) ⊆ u)
    (hAB : Disjoint A B) :
    (setBernoulli u p).real (signedTestEvent A B) =
      (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ B.card := by
  rw [measureReal_def, setBernoulli_apply']
  have h1 : (fun q : ι → Prop => {i | q i}) ⁻¹' signedTestEvent A B =
      Set.pi ((A ∪ B : Finset ι) : Set ι) (fun i => if i ∈ A then {True} else {False}) := by
    ext q
    simp only [signedTestEvent, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi,
      Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨ha,hb⟩ i (hi | hi)
      · simp [hi, ha i hi]
      · have hn : i ∉ A := fun h => Finset.disjoint_left.mp hAB h hi
        simp [hn, hb i hi]
    · intro h
      constructor
      · intro i hi
        simpa [hi] using h i (Or.inl hi)
      · intro i hi
        have hn : i ∉ A := fun h => Finset.disjoint_left.mp hAB h hi
        simpa [hn] using h i (Or.inr hi)
  rw [h1, Measure.infinitePi_pi _ (fun i _ => by split_ifs <;> exact MeasurableSet.singleton _),
    ENNReal.toReal_prod, Finset.prod_union hAB]
  congr 1
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hi, ite_true]
    rw [← measureReal_def, bernoulliMeasure_real_apply_of_mem_of_notMem _
      (MeasurableSet.singleton _) (by simp [hA hi]) (by simp)]
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hn : i ∉ A := fun h => Finset.disjoint_left.mp hAB h hi
    simp only [hn, ite_false]
    rw [← measureReal_def, bernoulliMeasure_real_apply_of_notMem_of_mem _
      (MeasurableSet.singleton _) (by simp [hB hi]) (by simp)]

/-- Disjoint actual test lists multiply exactly. -/
theorem real_testEvent_union [DecidableEq ι] (u : Set ι) (p : unitInterval)
    (A B : Finset ι) (hA : (↑A : Set ι) ⊆ u) (hB : (↑B : Set ι) ⊆ u)
    (hAB : Disjoint A B) :
    (setBernoulli u p).real (testEvent (A ∪ B)) =
      (setBernoulli u p).real (testEvent A) * (setBernoulli u p).real (testEvent B) := by
  rw [real_testEvent _ _ _ (by simpa using Set.union_subset hA hB),
    real_testEvent _ _ _ hA, real_testEvent _ _ _ hB,
    Finset.card_union_of_disjoint hAB, pow_add]

/-- Union bound over genuine finite test certificates. Enumeration is a separate input. -/
theorem test_certificate_union_bound (u : Set ι) (p : unitInterval)
    (F : Finset κ) (T : κ → Finset ι) (hT : ∀ i ∈ F, (↑(T i) : Set ι) ⊆ u) :
    (setBernoulli u p).real (⋃ i ∈ F, testEvent (T i)) ≤
      ∑ i ∈ F, (p : ℝ) ^ (T i).card := by
  calc
    _ ≤ ∑ i ∈ F, (setBernoulli u p).real (testEvent (T i)) :=
      measureReal_biUnion_finset_le _ _
    _ = _ := Finset.sum_congr rfl fun i hi => real_testEvent u p (T i) (hT i hi)

/-- A uniform lower bound on the number of distinct required tests gives a union bound. -/
theorem test_certificate_count_bound (u : Set ι) (p : unitInterval)
    (F : Finset κ) (T : κ → Finset ι) (r : ℕ)
    (hT : ∀ i ∈ F, (↑(T i) : Set ι) ⊆ u) (hr : ∀ i ∈ F, r ≤ (T i).card) :
    (setBernoulli u p).real (⋃ i ∈ F, testEvent (T i)) ≤
      (F.card : ℝ) * (p : ℝ) ^ r := by
  refine (test_certificate_union_bound u p F T hT).trans ?_
  calc
    _ ≤ ∑ _i ∈ F, (p : ℝ) ^ r := Finset.sum_le_sum
      fun i hi => pow_le_pow_of_le_one p.2.1 p.2.2 (hr i hi)
    _ = _ := by simp

/-- The actual independent-triangle model used here is TopComb's Linial–Meshulam law. -/
abbrev lmLaw (n : ℕ) (p : unitInterval) :=
  TopComb.Expansion.linialMeshulam (Fin n) 2 p

theorem lmLaw_real_tests (n : ℕ) (p : unitInterval) (T : Finset (Finset (Fin n)))
    (hT : ∀ t ∈ T, t.card = 3) :
    (lmLaw n p).real (testEvent T) = (p : ℝ) ^ T.card := by
  exact real_testEvent _ _ _ hT

/-- The actual graph model is Mathlib's binomial random graph. -/
abbrev flagGraphLaw (n : ℕ) (p : unitInterval) := SimpleGraph.binomialRandom (Fin n) p

theorem flagGraphLaw_real_tests (n : ℕ) (p : unitInterval) (T : Finset (Sym2 (Fin n)))
    (hT : ∀ t ∈ T, ¬ t.IsDiag) :
    (flagGraphLaw n p).real {G | ∀ t ∈ T, t ∈ G.edgeSet} =
      (p : ℝ) ^ T.card := TopComb.RandomGraph.real_forall_mem_edgeSet p hT

/-- LCA-disjoint actual triangle/edge families pay the sum of their cardinalities.
This is the probability step after the combinatorial LCA argument. -/
theorem real_testEvent_biUnion [DecidableEq ι] (u : Set ι) (p : unitInterval)
    (F : Finset κ) (T : κ → Finset ι)
    (hT : ∀ i ∈ F, (↑(T i) : Set ι) ⊆ u)
    (hdisj : (↑F : Set κ).PairwiseDisjoint T) :
    (setBernoulli u p).real (testEvent (F.biUnion T)) =
      ∏ i ∈ F, (setBernoulli u p).real (testEvent (T i)) := by
  have hsub : (↑(F.biUnion T) : Set ι) ⊆ u := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hT i hi hxi
  rw [real_testEvent u p _ hsub, Finset.card_biUnion hdisj]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i hi => (real_testEvent u p (T i) (hT i hi)).symm

/-- Exact accounting for a hierarchy whose node test budget is twice its arity deficit
plus its positive surplus (the LM hierarchy). No geometry is assumed here. -/
theorem card_hierarchy_tests [DecidableEq ι] (F : Finset κ)
    (T : κ → Finset ι) (a h : κ → ℕ)
    (hdisj : (↑F : Set κ).PairwiseDisjoint T)
    (ht : ∀ i ∈ F, (T i).card = 2 * a i + h i) :
    (F.biUnion T).card = 2 * (∑ i ∈ F, a i) + ∑ i ∈ F, h i := by
  rw [Finset.card_biUnion hdisj]
  simp_rw [Finset.sum_congr rfl ht]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Bounds on the total number of bad root indicators. -/
theorem finite_root_mass_bound {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset κ) (E : κ → Set Ω)
    (b : ℝ) (hprob : ∀ i ∈ F, μ.real (E i) ≤ b) :
    (∑ i ∈ F, μ.real (E i)) ≤ (F.card : ℝ) * b := by
  calc
    _ ≤ ∑ _i ∈ F, b := Finset.sum_le_sum fun i hi => hprob i hi
    _ = _ := by simp


/-- Disjoint root constraints and new tests are independent, including absent chords. -/
theorem real_signed_root_with_tests [DecidableEq ι] (u : Set ι) (p : unitInterval)
    (A B T : Finset ι) (hA : (↑A : Set ι) ⊆ u) (hB : (↑B : Set ι) ⊆ u)
    (hT : (↑T : Set ι) ⊆ u) (hAB : Disjoint A B) (hAT : Disjoint A T)
    (hBT : Disjoint B T) :
    (setBernoulli u p).real (signedTestEvent A B ∩ testEvent T) =
      ((p : ℝ)^A.card * (1-(p : ℝ))^B.card) * (p : ℝ)^T.card := by
  have hset : signedTestEvent A B ∩ testEvent T = signedTestEvent (A ∪ T) B := by
    ext ω
    simp only [signedTestEvent, testEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨fun i hi => hi.elim (h1 i) (h3 i), h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨fun i hi => h1 i (.inl hi), h2⟩, fun i hi => h1 i (.inr hi)⟩
  rw [hset, real_signedTestEvent _ _ _ _ (by simpa using Set.union_subset hA hT) hB
    (disjoint_union_left.mpr ⟨hAB,hBT.symm⟩), Finset.card_union_of_disjoint hAT, pow_add]
  ring

/-- Rooted first moment after conditioning: the exact root sampling factor is retained,
so no lower bound on the probability of a root is needed to state the inequality. -/
theorem signed_root_certificate_count_bound [DecidableEq ι] (u : Set ι) (p : unitInterval)
    (A B : Finset ι) (F : Finset κ) (T : κ → Finset ι) (r : ℕ)
    (hA : (↑A : Set ι) ⊆ u) (hB : (↑B : Set ι) ⊆ u) (hAB : Disjoint A B)
    (hT : ∀ i ∈ F, (↑(T i) : Set ι) ⊆ u)
    (hAT : ∀ i ∈ F, Disjoint A (T i)) (hBT : ∀ i ∈ F, Disjoint B (T i))
    (hr : ∀ i ∈ F, r ≤ (T i).card) :
    (setBernoulli u p).real
      (signedTestEvent A B ∩ (⋃ i ∈ F, testEvent (T i))) ≤
      ((p : ℝ)^A.card * (1-(p : ℝ))^B.card) * ((F.card : ℝ) * (p : ℝ)^r) := by
  rw [Set.inter_iUnion]
  simp_rw [Set.inter_iUnion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ = ∑ i ∈ F, (((p : ℝ)^A.card * (1-(p : ℝ))^B.card) * (p : ℝ)^(T i).card) :=
      Finset.sum_congr rfl fun i hi => real_signed_root_with_tests u p A B (T i) hA hB
        (hT i hi) hAB (hAT i hi) (hBT i hi)
    _ ≤ ∑ _i ∈ F, (((p : ℝ)^A.card * (1-(p : ℝ))^B.card) * (p : ℝ)^r) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one p.2.1 p.2.2 (hr i hi)) ?_
      exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    _ = _ := by simp; ring

/-- A general hierarchy test budget with critical density exponent d. -/
theorem card_hierarchy_tests_general [DecidableEq ι] (F : Finset κ)
    (T : κ → Finset ι) (d : ℕ) (a h : κ → ℕ)
    (hdisj : (↑F : Set κ).PairwiseDisjoint T)
    (ht : ∀ i ∈ F, (T i).card = d * a i + h i) :
    (F.biUnion T).card = d * (∑ i ∈ F, a i) + ∑ i ∈ F, h i := by
  rw [Finset.card_biUnion hdisj]
  simp_rw [Finset.sum_congr rfl ht]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

end RandomThresholds

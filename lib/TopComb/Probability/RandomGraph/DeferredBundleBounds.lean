module

public import TopComb.Probability.RandomGraph.Janson

/-!
# Deferred bundle tests in a binomial random graph

For a graph with independent Bernoulli edges, condition on known present edges
and failures of previous all-edge tests. Harris's inequality bounds the
conditional probability that a specified new bundle is present. All conditional
inequalities are expressed without dividing by the measure of the history.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Set
open scoped Finset

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The event that every pair in a given edge bundle is present. -/
def bundleSuccess (A : Finset (Sym2 V)) : Set (SimpleGraph V) :=
  {G | ∀ e ∈ A, e ∈ G.edgeSet}

/-- Each of the specified earlier edge bundles has failed its all-edge test. -/
def failedBundles {ι : Type*} (A : ι → Finset (Sym2 V)) (s : Finset ι) :
    Set (SimpleGraph V) :=
  {G | ∀ i ∈ s, G ∉ bundleSuccess (A i)}

omit [Fintype V] [DecidableEq V] in
theorem bundleSuccess_upward (A : Finset (Sym2 V)) {G H : SimpleGraph V}
    (hGH : G ≤ H) (hG : G ∈ bundleSuccess A) : H ∈ bundleSuccess A :=
  fun e he => edgeSet_mono hGH (hG e he)

omit [Fintype V] [DecidableEq V] in
theorem failedBundles_downward {ι : Type*} (A : ι → Finset (Sym2 V)) (s : Finset ι)
    {G H : SimpleGraph V} (hGH : G ≤ H) (hH : H ∈ failedBundles A s) :
    G ∈ failedBundles A s :=
  fun i hi hG => hH i hi (bundleSuccess_upward _ hGH hG)

omit [Fintype V] in
theorem bundleSuccess_union (A B : Finset (Sym2 V)) :
    bundleSuccess (A ∪ B) = bundleSuccess A ∩ bundleSuccess B := by
  ext G
  constructor
  · intro h
    exact ⟨fun e he => h e (mem_union_left _ he), fun e he => h e (mem_union_right _ he)⟩
  · intro h e he
    rcases Finset.mem_union.mp he with he | he
    · exact h.1 e he
    · exact h.2 e he

omit [Fintype V] [DecidableEq V] in
theorem bundleSuccess_lattice (A : Finset (Sym2 V)) (G H : SimpleGraph V)
    (hG : G ∈ bundleSuccess A) (hH : H ∈ bundleSuccess A) :
    G ⊓ H ∈ bundleSuccess A ∧ G ⊔ H ∈ bundleSuccess A := by
  refine ⟨?_, bundleSuccess_upward A le_sup_left hG⟩
  intro e he
  rw [edgeSet_inf]
  exact ⟨hG e he, hH e he⟩

omit [DecidableEq V] in
/-- The unconditional probability that every edge of a bundle is present. -/
theorem real_bundleSuccess (p : I) (A : Finset (Sym2 V))
    (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    (G(V, p)).real (bundleSuccess A) = (p : ℝ) ^ A.card :=
  real_forall_mem_edgeSet p hA

omit [Fintype V] [DecidableEq V] in
private theorem indicatorOne_antitone {D : Set (SimpleGraph V)}
    (hD : ∀ {G H : SimpleGraph V}, G ≤ H → H ∈ D → G ∈ D) :
    Antitone (D.indicator (1 : SimpleGraph V → ℝ)) := by
  intro G H hGH
  by_cases hH : H ∈ D
  · have hG := hD hGH hH
    simp [hG, hH]
  · by_cases hG : G ∈ D <;> simp [hG, hH]

private theorem sum_indicatorOne_eq_real_inter (p : I) (P F : Set (SimpleGraph V)) :
    (∑ G, P.indicator (bwt p) G * F.indicator (1 : SimpleGraph V → ℝ) G) =
      (G(V, p)).real (P ∩ F) := by
  rw [real_eq_sum_bwt]
  refine sum_congr rfl fun G _ => ?_
  by_cases hP : G ∈ P <;> by_cases hF : G ∈ F <;> simp [hP, hF]

private theorem sum_two_indicatorOne_eq_real_inter (p : I) (P F D : Set (SimpleGraph V)) :
    (∑ G, P.indicator (bwt p) G *
      (F.indicator (1 : SimpleGraph V → ℝ) G * D.indicator (1 : SimpleGraph V → ℝ) G)) =
      (G(V, p)).real ((P ∩ F) ∩ D) := by
  rw [real_eq_sum_bwt]
  refine sum_congr rfl fun G _ => ?_
  by_cases hP : G ∈ P <;> by_cases hF : G ∈ F <;> by_cases hD : G ∈ D <;> simp [hP, hF, hD]

/-- Negative correlation of an upward event and a downward event, conditional on a
lattice-closed event. The inequality is valid even when the conditioning event
has probability zero. -/
theorem real_inter_negative_correlation (p : I) (P B F : Set (SimpleGraph V))
    (hP : ∀ G H, G ∈ P → H ∈ P → G ⊓ H ∈ P ∧ G ⊔ H ∈ P)
    (hB : ∀ {G H : SimpleGraph V}, G ≤ H → G ∈ B → H ∈ B)
    (hF : ∀ {G H : SimpleGraph V}, G ≤ H → H ∈ F → G ∈ F) :
    (G(V, p)).real P * (G(V, p)).real ((P ∩ F) ∩ B) ≤
      (G(V, p)).real (P ∩ F) * (G(V, p)).real (P ∩ B) := by
  have hc : ∀ {G H : SimpleGraph V}, G ≤ H → H ∈ Bᶜ → G ∈ Bᶜ :=
    fun hGH hH hG => hH (hB hGH hG)
  have h := harris_indicator p hP
    (f := F.indicator (1 : SimpleGraph V → ℝ))
    (g := Bᶜ.indicator (1 : SimpleGraph V → ℝ))
    (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicatorOne_antitone hF) (indicatorOne_antitone hc)
  rw [sum_indicatorOne_eq_real_inter, sum_indicatorOne_eq_real_inter,
    ← real_eq_sum_bwt, sum_two_indicatorOne_eq_real_inter] at h
  have h1 := measureReal_inter_add_sdiff (μ := G(V, p)) (s := P) (t := B)
    (measurableSet_simpleGraph B) (measure_ne_top _ _)
  have h2 := measureReal_inter_add_sdiff (μ := G(V, p)) (s := P ∩ F) (t := B)
    (measurableSet_simpleGraph B) (measure_ne_top _ _)
  change (G(V, p)).real (P ∩ B) + (G(V, p)).real (P ∩ Bᶜ) = _ at h1
  change (G(V, p)).real ((P ∩ F) ∩ B) + (G(V, p)).real ((P ∩ F) ∩ Bᶜ) = _ at h2
  nlinarith [congrArg (fun q : ℝ => (G(V, p)).real (P ∩ F) * q) h1,
    congrArg (fun q : ℝ => (G(V, p)).real P * q) h2]

/-- Conditional upper bound for a fresh bundle, after recording present edges
`P` and arbitrary previous failed bundles. The fresh bundle is disjoint from
the already forced edges. -/
theorem real_deferred_bundle_upper_with_forced {ι : Type*} (p : I)
    (P B : Finset (Sym2 V)) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (hP : ∀ e ∈ P, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag) (hPB : Disjoint P B) :
    (G(V, p)).real ((bundleSuccess P ∩ failedBundles A s) ∩ bundleSuccess B) ≤
      (p : ℝ) ^ B.card * (G(V, p)).real (bundleSuccess P ∩ failedBundles A s) := by
  have hprod : (G(V, p)).real (bundleSuccess P ∩ bundleSuccess B) =
      (G(V, p)).real (bundleSuccess P) * (p : ℝ) ^ B.card := by
    rw [← bundleSuccess_union, real_bundleSuccess p (P ∪ B)
      (fun e he => (Finset.mem_union.mp he).elim (hP e) (hB e)),
      real_bundleSuccess p P hP, card_union_of_disjoint hPB, pow_add]
  have h := real_inter_negative_correlation p (bundleSuccess P) (bundleSuccess B)
    (failedBundles A s) (bundleSuccess_lattice P) (bundleSuccess_upward B)
    (failedBundles_downward A s)
  rw [hprod] at h
  have hμ : 0 ≤ (G(V, p)).real (bundleSuccess P) := measureReal_nonneg
  by_cases hz : (G(V, p)).real (bundleSuccess P) = 0
  · have hzero : (G(V, p)).real ((bundleSuccess P ∩ failedBundles A s) ∩ bundleSuccess B) ≤ 0 := by
      simpa only [hz] using (measureReal_mono
        (inter_subset_left.trans inter_subset_left :
          (bundleSuccess P ∩ failedBundles A s) ∩ bundleSuccess B ⊆ bundleSuccess P)
        (measure_ne_top _ _) : (G(V, p)).real _ ≤ (G(V, p)).real (bundleSuccess P))
    exact hzero.trans (mul_nonneg (pow_nonneg p.2.1 _) measureReal_nonneg)
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hμ (Ne.symm hz))
    convert h using 1; ring

/-- Conditional upper bound when only failed tests have been recorded. -/
theorem real_deferred_bundle_upper {ι : Type*} (p : I) (B : Finset (Sym2 V))
    (A : ι → Finset (Sym2 V)) (s : Finset ι) (hB : ∀ e ∈ B, ¬ e.IsDiag) :
    (G(V, p)).real (failedBundles A s ∩ bundleSuccess B) ≤
      (p : ℝ) ^ B.card * (G(V, p)).real (failedBundles A s) := by
  have he : bundleSuccess (∅ : Finset (Sym2 V)) = univ := by
    ext G
    simp [bundleSuccess]
  simpa only [he, Set.univ_inter] using
    real_deferred_bundle_upper_with_forced p ∅ B A s (by simp) hB (by simp)

/-- If each earlier bundle contains an edge outside the current bundle, its joint
success probability with the current bundle is at most one further factor of
`p`. A union bound gives a lower bound for success of the current test with
failure of every earlier one. -/
theorem real_deferred_bundle_lower {ι : Type*} (p : I) (B : Finset (Sym2 V))
    (A : ι → Finset (Sym2 V)) (s : Finset ι) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag) (hnew : ∀ i ∈ s, ¬ A i ⊆ B) :
    (p : ℝ) ^ B.card * (1 - (s.card : ℝ) * (p : ℝ)) ≤
      (G(V, p)).real (bundleSuccess B ∩ failedBundles A s) := by
  let U : Set (SimpleGraph V) := ⋃ i ∈ s, bundleSuccess (A i)
  have hF : failedBundles A s = Uᶜ := by
    ext G
    simp [failedBundles, U]
  have hset : bundleSuccess B ∩ U = ⋃ i ∈ s, bundleSuccess B ∩ bundleSuccess (A i) := by
    ext G
    simp [U, exists_and_left]
  have hpair (i : ι) (hi : i ∈ s) :
      (G(V, p)).real (bundleSuccess B ∩ bundleSuccess (A i)) ≤
        (p : ℝ) ^ (B.card + 1) := by
    have hstrict : B ⊂ B ∪ A i := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_union_left, fun he => hnew i hi (he ▸ subset_union_right)⟩
    have hcard : B.card + 1 ≤ (B ∪ A i).card := card_lt_card hstrict
    rw [← bundleSuccess_union, real_bundleSuccess p (B ∪ A i)
      (fun e he => (Finset.mem_union.mp he).elim (hB e) (hA i hi e))]
    exact pow_le_pow_of_le_one p.2.1 p.2.2 hcard
  have hbad : (G(V, p)).real (bundleSuccess B ∩ U) ≤ (s.card : ℝ) *
      (p : ℝ) ^ (B.card + 1) := by
    rw [hset]
    calc
      _ ≤ ∑ i ∈ s, (G(V, p)).real (bundleSuccess B ∩ bundleSuccess (A i)) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ s, (p : ℝ) ^ (B.card + 1) := sum_le_sum hpair
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hsplit := measureReal_inter_add_sdiff (μ := G(V, p)) (s := bundleSuccess B)
    (t := U) (measurableSet_simpleGraph U) (measure_ne_top _ _)
  change (G(V, p)).real (bundleSuccess B ∩ U) + (G(V, p)).real (bundleSuccess B ∩ Uᶜ) = _ at hsplit
  rw [← hF, real_bundleSuccess p B hB] at hsplit
  rw [pow_succ] at hbad
  linarith [hsplit, hbad]

end TopComb.RandomGraph

module

public import TopComb.Probability.RandomGraph.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The random graph process

In the filtration of Section 4 of arXiv:2209.05713 the edges appear at independent uniform
times. Each fixed time has the binomial random graph law. For disjoint families of edges,
two different deadlines give a product of powers.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open MeasureTheory SimpleGraph unitInterval Finset Filter Topology RandomGraph
open scoped Classical

/-- Arrival times of the unordered pairs. Diagonal coordinates are ignored. -/
abbrev Clock (n : ℕ) := Sym2 (Fin n) → I

/-- Product of the uniform laws on the unit interval. -/
def law (n : ℕ) : Measure (Clock n) := Measure.pi fun _ => volume

instance (n : ℕ) : IsProbabilityMeasure (law n) := by unfold law; infer_instance

variable {n : ℕ}

/-- The graph of all distinct pairs whose arrival time is at most `p`. -/
def graphAt (ω : Clock n) (p : I) : SimpleGraph (Fin n) :=
  fromEdgeSet {e | ω e ≤ p}

theorem graphAt_mono (ω : Clock n) : Monotone (graphAt ω) :=
  fun _ _ hpq _ _ h => ⟨h.1.trans hpq, h.2⟩

theorem measurable_graphAt (p : I) : Measurable (fun ω : Clock n => graphAt ω p) := by
  refine measurable_fromEdgeSet.comp (measurable_set_iff.2 fun e => ?_)
  exact (measurableSet_le (measurable_pi_apply e) measurable_const).mem

private theorem graphAt_fiber (p : I) (G : SimpleGraph (Fin n)) :
    {ω : Clock n | graphAt ω p = G} =
      (nonDiagSym2Finset (Fin n) : Set (Sym2 (Fin n))).pi
        fun e => if e ∈ G.edgeSet then Set.Iic p else Set.Ioi p := by
  ext ω
  constructor
  · rintro (rfl : graphAt ω p = G) e he
    have h := mem_nonDiagSym2Finset_iff.mp he
    by_cases h' : ω e ≤ p
    · simp only [ite_eq_left (show e ∈ (graphAt ω p).edgeSet by
        rw [graphAt, edgeSet_fromEdgeSet]
        exact ⟨h', h⟩)]
      exact h'
    · simp only [ite_eq_right (show e ∉ (graphAt ω p).edgeSet by
        rw [graphAt, edgeSet_fromEdgeSet]
        exact fun h => h' h.1)]
      exact lt_of_not_ge h'
  · intro h
    apply edgeSet_injective
    ext e
    rw [graphAt, edgeSet_fromEdgeSet]
    by_cases he : e ∈ G.edgeSet
    · have hd := G.not_isDiag_of_mem_edgeSet he
      have h' := h e (mem_nonDiagSym2Finset_iff.mpr hd)
      simp only [ite_eq_left he] at h'
      exact iff_of_true ⟨h', hd⟩ he
    · refine iff_of_false (fun hω => ?_) he
      have h' := h e (mem_nonDiagSym2Finset_iff.mpr hω.2)
      simp only [ite_eq_right he] at h'
      exact (not_lt.mpr hω.1) h'

/-- Each time slice in Section 4 of arXiv:2209.05713 has the law of Definition 2.1. -/
theorem map_graphAt (n : ℕ) (p : I) :
    (law n).map (fun ω => graphAt ω p) = G(Fin n, p) := by
  apply Measure.ext_of_singleton
  intro G
  rw [Measure.map_apply (measurable_graphAt p) (measurableSet_singleton _),
    ← inhomogeneousRandomMeasure_const_eq_binomialRandom, inhomogeneousRandomMeasure_singleton]
  change law n {ω | graphAt ω p = G} = _
  rw [graphAt_fiber, law, Measure.pi_pi_finset, inhomogeneousWeight_def,
    ENNReal.ofReal_prod_of_nonneg]
  · refine prod_congr rfl fun e _ => ?_
    split_ifs
    · exact unitInterval.volume_Iic p
    · exact unitInterval.volume_Ioi p
  · intro e _
    split_ifs
    · exact p.2.1
    · exact sub_nonneg.mpr p.2.2

/-- Probability of simultaneous deadlines on disjoint sets of pairs. -/
theorem real_two_deadlines (A B : Finset (Sym2 (Fin n))) (hd : Disjoint A B) (p q : I) :
    (law n).real {ω | (∀ e ∈ A, ω e ≤ p) ∧ (∀ e ∈ B, ω e ≤ q)} =
      (p : ℝ) ^ #A * (q : ℝ) ^ #B := by
  let F := fun e => Set.Iic (if e ∈ A then p else q)
  have hset : {ω : Clock n | (∀ e ∈ A, ω e ≤ p) ∧ (∀ e ∈ B, ω e ≤ q)} =
      (↑(A ∪ B) : Set (Sym2 (Fin n))).pi F := by
    ext ω
    constructor
    · rintro ⟨hA, hB⟩ e he
      rcases mem_union.mp he with he | he
      · simpa [F, he] using hA e he
      · simpa [F, disjoint_right.mp hd he] using hB e he
    · intro h
      constructor
      · intro e he
        simpa [F, he] using h e (mem_union_left B he)
      · intro e he
        simpa [F, disjoint_right.mp hd he] using h e (mem_union_right A he)
  rw [hset, measureReal_def, law, Measure.pi_pi_finset, prod_union hd, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1
  · rw [← prod_const]
    refine prod_congr rfl fun e he => ?_
    simp only [F, ite_eq_left he, unitInterval.volume_Iic, ENNReal.toReal_ofReal p.2.1]
  · rw [← prod_const]
    refine prod_congr rfl fun e he => ?_
    simp only [F, ite_eq_right (disjoint_right.mp hd he), unitInterval.volume_Iic,
      ENNReal.toReal_ofReal q.2.1]

/-- An event of the process holds with high probability when the probability of its
complement tends to zero. -/
def HighProb (P : ∀ n, Clock n → Prop) : Prop :=
  Tendsto (fun n => (law n).real {ω | ¬ P n ω}) atTop (𝓝 0)

namespace HighProb

variable {P Q : ∀ n, Clock n → Prop}

theorem mono (h : HighProb P) (hPQ : ∀ᶠ n in atTop, ∀ ω, P n ω → Q n ω) : HighProb Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hPQ] with n hn
  exact measureReal_mono fun ω hω hP => hω (hn ω hP)

theorem and (h : HighProb P) (h' : HighProb Q) :
    HighProb fun n ω => P n ω ∧ Q n ω := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (show Tendsto _ _ _ from h).add h')
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards with n
  refine (measureReal_mono ?_).trans
    (measureReal_union_le {ω | ¬ P n ω} {ω | ¬ Q n ω})
  intro ω hω
  by_cases hp : P n ω
  · exact Or.inr fun hq => hω ⟨hp, hq⟩
  · exact Or.inl hp

theorem forall_lt {R : ℕ → ∀ n, Clock n → Prop} (M : ℕ)
    (h : ∀ i < M, HighProb (R i)) :
    HighProb fun n ω => ∀ i < M, R i n ω := by
  induction M with
  | zero =>
    unfold HighProb
    simp
  | succ M ih =>
    refine ((ih fun i hi => h i (by omega)).and (h M (by omega))).mono ?_
    filter_upwards with n ω hω i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hω.1 i hi
    · exact hω.2

theorem of_whp {p : ℕ → I} {E : ∀ n, SimpleGraph (Fin n) → Prop} (h : WHP p E) :
    HighProb fun n ω => E n (graphAt ω (p n)) := by
  apply (whp_iff_tendsto_zero.mp h).congr
  intro n
  rw [← map_graphAt, measureReal_def, Measure.map_apply (measurable_graphAt _)
    (Set.toFinite _).measurableSet]
  rfl

theorem prob_tendsto_one (h : HighProb P) :
    Tendsto (fun n => (law n).real {ω | P n ω}) atTop (𝓝 1) := by
  have h' : Tendsto (fun n => 1 - (law n).real {ω | ¬ P n ω}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    have h1 := measureReal_union_le (μ := law n) {ω | P n ω} {ω | ¬ P n ω}
    rw [show {ω | P n ω} ∪ {ω | ¬ P n ω} = Set.univ by ext; simp [em], probReal_univ] at h1
    exact sub_le_iff_le_add.mpr h1
  · filter_upwards with n
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end HighProb

end TopComb.CliquePersistence

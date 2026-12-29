module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Adaptive exceptional-hit bound

A conditional upper bound on each success event given any intersection of earlier
success events implies a bound on the probability of observing at least `J`
successes among `N` trials. The trials need not be independent. Conditional
inequalities are stated without division, including events of measure zero.
-/

@[expose] public section

noncomputable section
open Set Finset MeasureTheory

namespace TopComb.RandomGraph

variable {Ω : Type*} {N : ℕ}

/-- The event that every trial with index in `S` succeeds. -/
def hitIntersection (A : Fin N → Set Ω) (S : Finset (Fin N)) : Set Ω :=
  {ω | ∀ i ∈ S, ω ∈ A i}

/-- The number of successful trials in the specified outcome. -/
def hitCount (A : Fin N → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin N)).filter fun i => ω ∈ A i).card

@[simp] theorem hitIntersection_empty (A : Fin N → Set Ω) :
    hitIntersection A ∅ = univ := by
  ext ω
  simp [hitIntersection]

theorem hitIntersection_insert (A : Fin N → Set Ω) (i : Fin N)
    (S : Finset (Fin N)) :
    hitIntersection A (insert i S) = hitIntersection A S ∩ A i := by
  ext ω
  constructor
  · intro h
    exact ⟨fun j hj => h j (mem_insert_of_mem hj), h i (mem_insert_self _ _)⟩
  · intro h j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact h.2
    · exact h.1 _ hj

variable [MeasurableSpace Ω]

/-- A conditional bound on the next success, written without dividing by the
probability of the preceding event. -/
def AdaptiveHitCondition (μ : Measure Ω) (A : Fin N → Set Ω) (p : ℝ) : Prop :=
  ∀ (i : Fin N) (S : Finset (Fin N)), (∀ j ∈ S, j < i) →
    μ.real (hitIntersection A S ∩ A i) ≤ p * μ.real (hitIntersection A S)

/-- An intersection of finitely many measurable hit events is measurable. -/
theorem measurableSet_hitIntersection (A : Fin N → Set Ω) (S : Finset (Fin N))
    (hS : ∀ i ∈ S, MeasurableSet (A i)) : MeasurableSet (hitIntersection A S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [hitIntersection_insert]
    exact (ih fun j hj => hS j (mem_insert_of_mem hj)).inter (hS i (mem_insert_self _ _))

/-- A bound on all events measurable with respect to the history at a given trial
implies the subset-intersection condition. Each earlier hit is assumed measurable
with respect to that history; no independence is required. -/
theorem adaptiveHitCondition_of_history (μ : Measure Ω) (A : Fin N → Set Ω)
    (p : ℝ) (history : Fin N → MeasurableSpace Ω)
    (hprev : ∀ i j : Fin N, j < i → @MeasurableSet Ω (history i) (A j))
    (hnext : ∀ (i : Fin N) (B : Set Ω), @MeasurableSet Ω (history i) B →
      μ.real (B ∩ A i) ≤ p * μ.real B) :
    AdaptiveHitCondition μ A p := by
  intro i S hS
  apply hnext
  let _ : MeasurableSpace Ω := history i
  exact measurableSet_hitIntersection A S fun j hj => hprev i j (hS j hj)

/-- The probability of simultaneous hits on a specified set of trial indices. -/
theorem measureReal_hitIntersection_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin N → Set Ω) {p : ℝ} (hp : 0 ≤ p) (hc : AdaptiveHitCondition μ A p)
    (S : Finset (Fin N)) :
    μ.real (hitIntersection A S) ≤ p ^ S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [Measure.real]
  | insert i S hmax ih =>
    have hi : i ∉ S := fun h => (lt_irrefl i) (hmax i h)
    rw [hitIntersection_insert, card_insert_of_notMem hi]
    calc
      _ ≤ p * μ.real (hitIntersection A S) := hc i S hmax
      _ ≤ p * p ^ S.card := mul_le_mul_of_nonneg_left ih hp
      _ = _ := by rw [pow_succ, mul_comm]

omit [MeasurableSpace Ω] in
/-- At least `J` hits implies the existence of a prescribed `J`-element set of hits. -/
theorem atLeastHits_subset_union (A : Fin N → Set Ω) (J : ℕ) :
    {ω | J ≤ hitCount A ω} ⊆
      ⋃ S ∈ univ.powersetCard J, hitIntersection A S := by
  classical
  intro ω hω
  change J ≤ (univ.filter fun i : Fin N => ω ∈ A i).card at hω
  obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hω
  exact Set.mem_iUnion₂.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
    fun i hi => (mem_filter.mp (hsub hi)).2⟩

/-- The adaptive union bound: the probability of at least `J` successes among
`N` trials is at most `choose N J * p^J`. -/
theorem measureReal_atLeastHits_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin N → Set Ω) {p : ℝ} (hp : 0 ≤ p) (hc : AdaptiveHitCondition μ A p)
    (J : ℕ) :
    μ.real {ω | J ≤ hitCount A ω} ≤ (N.choose J : ℝ) * p ^ J := by
  classical
  calc
    _ ≤ μ.real (⋃ S ∈ univ.powersetCard J, hitIntersection A S) :=
      measureReal_mono (atLeastHits_subset_union A J) (measure_ne_top _ _)
    _ ≤ ∑ S ∈ univ.powersetCard J, μ.real (hitIntersection A S) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ (univ : Finset (Fin N)).powersetCard J, p ^ J := by
      refine sum_le_sum fun S hS => ?_
      simpa only [(mem_powersetCard.mp hS).2] using measureReal_hitIntersection_le μ A hp hc S
    _ = _ := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The adaptive union bound directly from the measurable-history inequality. -/
theorem measureReal_atLeastHits_le_of_history (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin N → Set Ω) {p : ℝ} (hp : 0 ≤ p) (history : Fin N → MeasurableSpace Ω)
    (hprev : ∀ i j : Fin N, j < i → @MeasurableSet Ω (history i) (A j))
    (hnext : ∀ (i : Fin N) (B : Set Ω), @MeasurableSet Ω (history i) B →
      μ.real (B ∩ A i) ≤ p * μ.real B) (J : ℕ) :
    μ.real {ω | J ≤ hitCount A ω} ≤ (N.choose J : ℝ) * p ^ J :=
  measureReal_atLeastHits_le μ A hp (adaptiveHitCondition_of_history μ A p history hprev hnext) J

end TopComb.RandomGraph

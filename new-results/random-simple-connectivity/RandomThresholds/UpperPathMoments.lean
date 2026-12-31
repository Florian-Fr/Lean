import RandomThresholds.Model
import RandomThresholds.WitnessForest
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory ProbabilityTheory Finset unitInterval
open scoped BigOperators ENNReal
noncomputable section

namespace RandomThresholds.UpperPathMoments

variable {ι κ : Type*} [DecidableEq ι] [Finite ι] [Fintype κ]

/-- A family of genuinely labelled paths, each tested by the set of
    distinct required random edges (not by independent witness indicators). -/
def pathCount (T : κ → Finset ι) (ω : Set ι) : ℝ :=
  ∑ a, (testEvent (T a)).indicator (1 : Set ι → ℝ) ω

omit [DecidableEq ι] in theorem testEvent_measurable (T : Finset ι) : MeasurableSet (testEvent T) :=
  (Set.toFinite _).measurableSet

omit [Finite ι] [Fintype κ] in theorem indicator_product (T : κ → Finset ι) (b : ℕ) (q : Fin b → κ) (ω : Set ι) :
    (∏ i, (testEvent (T (q i))).indicator (1 : Set ι → ℝ) ω) =
      (testEvent ((univ : Finset (Fin b)).biUnion fun i => T (q i))).indicator
        (1 : Set ι → ℝ) ω := by
  classical
  have hiff : ω ∈ testEvent ((univ : Finset (Fin b)).biUnion fun i => T (q i)) ↔
      ∀ i, ω ∈ testEvent (T (q i)) := by
    simp only [testEvent, Set.mem_ofPred_eq, mem_biUnion, mem_univ, true_and]
    exact ⟨fun h i e he => h e ⟨i,he⟩, fun h e ⟨i,he⟩ => h i e he⟩
  by_cases h : ∀ i, ω ∈ testEvent (T (q i))
  · have h' := hiff.mpr h
    simp [Set.indicator_of_mem, h, h']
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have h' : ω ∉ testEvent ((univ : Finset (Fin b)).biUnion fun i => T (q i)) :=
      fun hh => hi (hiff.mp hh i)
    rw [Set.indicator_of_notMem h']
    exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)

omit [Finite ι] in
/-- Exact factorial expansion of every ordinary path-count moment; the
    random edge tests are united over the whole tuple before counting. -/
theorem pathCount_power (T : κ → Finset ι) (b : ℕ) (ω : Set ι) :
    pathCount T ω ^ b = ∑ q : Fin b → κ,
      (testEvent ((univ : Finset (Fin b)).biUnion fun i => T (q i))).indicator
        (1 : Set ι → ℝ) ω := by
  classical
  unfold pathCount
  rw [Fintype.sum_pow]
  exact sum_congr rfl fun q _ => indicator_product T b q ω

/-- Exact expectation of the b-th power of the actual Bernoulli path count.
    In particular b=1,2,4 are the moments used in the witness graph proof. -/
theorem pathCount_moment (u : Set ι) (p : unitInterval)
    (T : κ → Finset ι) (hT : ∀ a, (↑(T a) : Set ι) ⊆ u) (b : ℕ) :
    (∫ ω, pathCount T ω ^ b ∂(setBernoulli u p)) =
      ∑ q : Fin b → κ, (p : ℝ) ^ ((univ : Finset (Fin b)).biUnion fun i => T (q i)).card := by
  classical
  simp_rw [pathCount_power]
  rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun q _ => testEvent_measurable _)]
  apply sum_congr rfl
  intro q _
  apply real_testEvent
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact hT (q i) hi

omit [DecidableEq ι] [Finite ι] in theorem pathCount_nonneg (T : κ → Finset ι) (ω : Set ι) : 0 ≤ pathCount T ω := by
  classical
  exact sum_nonneg fun a _ => by
    by_cases h : ω ∈ testEvent (T a) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem,h]

omit [DecidableEq ι] in theorem pathCount_memLp (u : Set ι) (p : unitInterval) (T : κ → Finset ι) :
    MemLp (pathCount T) 2 (setBernoulli u p) := by
  classical
  unfold pathCount
  exact memLp_finsetSum _ fun a _ => (memLp_const (μ := setBernoulli u p) (p := 2) (1:ℝ)).indicator
    (testEvent_measurable (T a)).nullMeasurableSet

theorem pathCount_variance (u : Set ι) (p : unitInterval) (T : κ → Finset ι)
    (hT : ∀ a, (↑(T a) : Set ι) ⊆ u) :
    Var[pathCount T; setBernoulli u p] =
      (∑ q : Fin 2 → κ, (p : ℝ) ^ ((univ : Finset (Fin 2)).biUnion fun i => T (q i)).card) -
      (∫ ω, pathCount T ω ∂(setBernoulli u p))^2 := by
  rw [variance_eq_sub (pathCount_memLp u p T)]
  simp only [Pi.pow_apply]
  rw [pathCount_moment u p T hT 2]


section Roots

variable {R : Type*} [Fintype R] (P : R → Type*) [∀ r, Fintype (P r)]

/-- All the paths rooted at a given state are described by a finite type
    that is allowed to vary with the root. -/
def rootPathCount (T : ∀ r, P r → Finset ι) (r : R) (ω : Set ι) : ℝ :=
  pathCount (T r) ω

def rootAggregate (T : ∀ r, P r → Finset ι) (a : ℕ) (ω : Set ι) : ℝ :=
  ∑ r, (rootPathCount P T r ω)^a

/-- A root aggregate of a-th powers is itself the indicator sum of all
    same-root a-tuples, with a union of their genuine tests. -/
def aggregateTests (T : ∀ r, P r → Finset ι) (a : ℕ) (q : Σ r, Fin a → P r) : Finset ι :=
  (univ : Finset (Fin a)).biUnion fun i => T q.1 (q.2 i)

omit [Finite ι] in theorem rootAggregate_eq_count (T : ∀ r, P r → Finset ι) (a : ℕ) :
    rootAggregate P T a = pathCount (aggregateTests P T a) := by
  classical
  funext ω
  unfold rootAggregate rootPathCount pathCount
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  exact pathCount_power (T r) a ω

/-- Exact mixed moments of the root aggregates used for the first and second
    rooted path moments, in particular A=∑ Z_r and B=∑ Z_r², with powers 1,2. -/
theorem rootAggregate_moment (u : Set ι) (p : unitInterval)
    (T : ∀ r, P r → Finset ι) (hT : ∀ r a, (↑(T r a) : Set ι) ⊆ u) (a b : ℕ) :
    (∫ ω, rootAggregate P T a ω ^ b ∂(setBernoulli u p)) =
      ∑ q : Fin b → (Σ r, Fin a → P r),
        (p : ℝ) ^ ((univ : Finset (Fin b)).biUnion fun i => aggregateTests P T a (q i)).card := by
  rw [rootAggregate_eq_count]
  apply pathCount_moment
  intro q e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact hT q.1 (q.2 i) hi

theorem rootAggregate_memLp (u : Set ι) (p : unitInterval)
    (T : ∀ r, P r → Finset ι) (a : ℕ) :
    MemLp (rootAggregate P T a) 2 (setBernoulli u p) := by
  rw [rootAggregate_eq_count]
  exact pathCount_memLp _ _ _

theorem rootAggregate_variance (u : Set ι) (p : unitInterval)
    (T : ∀ r, P r → Finset ι) (hT : ∀ r a, (↑(T r a) : Set ι) ⊆ u) (a : ℕ) :
    Var[rootAggregate P T a; setBernoulli u p] =
      (∑ q : Fin 2 → (Σ r, Fin a → P r),
        (p : ℝ) ^ ((univ : Finset (Fin 2)).biUnion fun i => aggregateTests P T a (q i)).card) -
      (∫ ω, rootAggregate P T a ω ∂(setBernoulli u p))^2 := by
  rw [variance_eq_sub (rootAggregate_memLp P u p T a)]
  simp only [Pi.pow_apply]
  rw [rootAggregate_moment P u p T hT a 2]

/-- Deterministic Cauchy–Schwarz counting of roots with a positive path count. -/
theorem many_positive_roots (Z : R → ℝ) (hZ : ∀ r, 0 ≤ Z r) :
    (∑ r, Z r)^2 ≤ ((univ.filter fun r => 0 < Z r).card : ℝ) * ∑ r, (Z r)^2 := by
  classical
  let F := univ.filter fun r => 0 < Z r
  have hA : (∑ r ∈ F, Z r) = ∑ r, Z r := by
    apply sum_subset (filter_subset _ _)
    intro r _ hr
    exact le_antisymm (le_of_not_gt fun h => hr (mem_filter.mpr ⟨mem_univ _,h⟩)) (hZ r)
  have hB : (∑ r ∈ F, Z r ^ 2) = ∑ r, Z r ^ 2 := by
    apply sum_subset (filter_subset _ _)
    intro r _ hr
    have hh := le_antisymm (le_of_not_gt fun h => hr (mem_filter.mpr ⟨mem_univ _,h⟩)) (hZ r)
    rw [hh, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have h := sq_sum_le_card_mul_sum_sq (s := F) (f := Z)
  rw [hA,hB] at h
  exact h

theorem deterministic_many_positive_roots (Z : R → ℝ) (hZ : ∀ r, 0 ≤ Z r)
    (N a b : ℝ) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hA : a*N ≤ ∑ r, Z r) (hB : (∑ r, (Z r)^2) ≤ b*N) :
    a^2 / b * N ≤ ((univ.filter fun r => 0 < Z r).card : ℝ) := by
  classical
  have h := many_positive_roots Z hZ
  have hA2 : (a*N)^2 ≤ (∑ r,Z r)^2 := pow_le_pow_left₀ (mul_nonneg ha.le hN.le) hA 2
  have hB2 := mul_le_mul_of_nonneg_left hB
    (Nat.cast_nonneg ((univ.filter fun r => 0 < Z r).card))
  have hAB := (hA2.trans h).trans hB2
  have hh : (a^2/b*N)*(b*N) = (a*N)^2 := by field_simp
  apply le_of_mul_le_mul_right _ (mul_pos hb hN)
  rw [hh]
  exact hAB


/-- With sufficiently concentrated aggregates A=∑Z and B=∑Z², a positive
    fraction of all roots has a witnessed path.  This is a finite
    probability inequality, not an asymptotic or independent-edge
    approximation for the witness graph. -/
theorem positive_root_lower_tail
    (u : Set ι) (p : unitInterval) (T : ∀ r, P r → Finset ι)
    (N a b ε : ℝ) (hN : 0 < N) (hε : 0 < ε)
    (ha : ε < a) (hb : 0 < b)
    (hA : a*N ≤ ∫ ω, rootAggregate P T 1 ω ∂(setBernoulli u p))
    (hB : (∫ ω, rootAggregate P T 2 ω ∂(setBernoulli u p)) ≤ b*N) :
    (setBernoulli u p).real {ω |
      ((univ.filter fun r => 0 < rootPathCount P T r ω).card : ℝ) <
        (a-ε)^2/(b+ε)*N} ≤
      Var[rootAggregate P T 1; setBernoulli u p]/(ε*N)^2 +
      Var[rootAggregate P T 2; setBernoulli u p]/(ε*N)^2 := by
  classical
  let μ := setBernoulli u p
  let A := rootAggregate P T 1
  let B := rootAggregate P T 2
  let EA := ∫ ω, A ω ∂μ
  let EB := ∫ ω, B ω ∂μ
  let U : Set (Set ι) := {ω | ε*N ≤ |A ω - EA|}
  let J : Set (Set ι) := {ω | ε*N ≤ |B ω - EB|}
  have hsub : {ω | ((univ.filter fun r => 0 < rootPathCount P T r ω).card : ℝ) <
      (a-ε)^2/(b+ε)*N} ⊆ U ∪ J := by
    intro ω hω
    by_contra hn
    have hnA : ¬ ε*N ≤ |A ω - EA| := fun h => hn (Or.inl h)
    have hnB : ¬ ε*N ≤ |B ω - EB| := fun h => hn (Or.inr h)
    have hAl : (a-ε)*N ≤ A ω := by
      have hdev : EA - A ω ≤ |A ω - EA| := by rw [abs_sub_comm]; exact le_abs_self _
      change a*N ≤ EA at hA
      linarith only [hdev, lt_of_not_ge hnA, hA]
    have hBu : B ω ≤ (b+ε)*N := by
      have hdev := le_abs_self (B ω - EB)
      change EB ≤ b*N at hB
      linarith only [hdev,lt_of_not_ge hnB,hB]
    have hdet := deterministic_many_positive_roots (fun r => rootPathCount P T r ω)
      (fun r => pathCount_nonneg (T r) ω) N (a-ε) (b+ε) hN (sub_pos.mpr ha)
      (add_pos hb hε) (by simpa [A,rootAggregate] using hAl)
      (by simpa [B,rootAggregate] using hBu)
    exact (not_lt_of_ge hdet) hω
  have hu : μ.real U ≤ Var[A;μ]/(ε*N)^2 := by
    have hh := meas_ge_le_variance_div_sq (μ := μ) (rootAggregate_memLp P u p T 1) (mul_pos hε hN)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hh
  have hj : μ.real J ≤ Var[B;μ]/(ε*N)^2 := by
    have hh := meas_ge_le_variance_div_sq (μ := μ) (rootAggregate_memLp P u p T 2) (mul_pos hε hN)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hh
  calc
    _ ≤ μ.real (U ∪ J) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real U + μ.real J := measureReal_union_le _ _
    _ ≤ _ := add_le_add hu hj

end Roots

end RandomThresholds.UpperPathMoments

module

public import TopComb.LengthStructures.Overview
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Chapter 2, Section 1: spaces that are not homeomorphic to length spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.1.2, p. 29.

Length spaces are locally path connected (Exercise 2.1.9). The three spaces of the exercises have a
point `p` and a neighbourhood `U` of `p` that contains no connected neighbourhood of `p`. The length
spaces may have infinite distances.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology

namespace MetricGeometry

/-- Suppose that `U` is a neighbourhood of `p` that contains no connected neighbourhood of `p`. Then
the space is not homeomorphic to a length space. -/
theorem isEmpty_homeomorph_of_forall_not_isPreconnected {X : Type*} [TopologicalSpace X] {p : X}
    {U : Set X} (hU : U ∈ 𝓝 p) (h : ∀ V ⊆ U, V ∈ 𝓝 p → ¬IsPreconnected V)
    (Y : Type*) [EMetricSpace Y] [IsLengthSpace Y] : IsEmpty (X ≃ₜ Y) := by
  refine ⟨fun e => ?_⟩
  have := TopComb.LengthStructures.locallyPathConnectedSpace_of_isLengthSpace (X := Y)
  have := e.symm.locallyPathConnectedSpace
  obtain ⟨V, ⟨hV, hVc⟩, hVU⟩ := (path_connected_basis p).mem_iff.1 hU
  exact h V hVU hV hVc.isConnected.isPreconnected

/-- An interval with more than one point is not countable. -/
theorem not_countable_Icc {a b : ℝ} (h : a < b) : ¬(Icc a b).Countable := fun hc => by
  have := hc.measure_zero MeasureTheory.volume
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at this
  linarith

/-- A connected set has only one value under a continuous function that takes countably many values
on it. -/
theorem eq_of_isPreconnected_of_countable {X : Type*} [TopologicalSpace X] {V : Set X}
    (hV : IsPreconnected V) {f : X → ℝ} (hf : ContinuousOn f V) (hc : (f '' V).Countable) {x y : X}
    (hx : x ∈ V) (hy : y ∈ V) : f x = f y := by
  have key {x y : X} (hx : x ∈ V) (hy : y ∈ V) : ¬f x < f y := fun hlt =>
    not_countable_Icc hlt (hc.mono ((hV.image f hf).Icc_subset (mem_image_of_mem f hx)
      (mem_image_of_mem f hy)))
  exact le_antisymm (not_lt.1 (key hy hx)) (not_lt.1 (key hx hy))

/-- **Exercise 2.1.7** 1. (p. 29): the set of the rational numbers is not homeomorphic to a length
space. -/
theorem exercise_2_1_7_1 (Y : Type*) [EMetricSpace Y] [IsLengthSpace Y] : IsEmpty (ℚ ≃ₜ Y) := by
  refine isEmpty_homeomorph_of_forall_not_isPreconnected (p := 0) univ_mem (fun V _ hV hVc => ?_) Y
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hε
  have hqV : q ∈ V := hball (by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]
    exact hq)
  have h := eq_of_isPreconnected_of_countable hVc Rat.continuous_coe_real.continuousOn
    (V.to_countable.image _) (mem_of_mem_nhds hV) hqV
  rw [Rat.cast_zero] at h
  exact hq0.ne h

/-- **Exercise 2.1.7** 2. (p. 29): the union of the graph of `sin (1 / x)`, `x > 0`, and the
`y`-axis is not homeomorphic to a length space. -/
theorem exercise_2_1_7_2 (Y : Type*) [EMetricSpace Y] [IsLengthSpace Y] :
    IsEmpty ({p : EuclideanSpace ℝ (Fin 2) | (0 < p 0 ∧ p 1 = Real.sin (1 / p 0)) ∨ p 0 = 0} ≃ₜ
      Y) := by
  set S := {p : EuclideanSpace ℝ (Fin 2) | (0 < p 0 ∧ p 1 = Real.sin (1 / p 0)) ∨ p 0 = 0}
  have h0 : Continuous fun p : S => (p : EuclideanSpace ℝ (Fin 2)) 0 := by fun_prop
  have h1 : Continuous fun p : S => (p : EuclideanSpace ℝ (Fin 2)) 1 := by fun_prop
  let p : S := ⟨0, .inr rfl⟩
  refine isEmpty_homeomorph_of_forall_not_isPreconnected (p := p)
    (U := {q | (q : EuclideanSpace ℝ (Fin 2)) 1 < 1})
    ((isOpen_lt h1 continuous_const).mem_nhds (by simp [p])) (fun V hVU hV hVc => ?_) Y
  -- the points `(1 / (n π), 0)` tend to `p`
  have hpos (n : ℕ) : 0 < 1 / ((n + 1 : ℕ) * Real.pi) := by positivity
  let q (n : ℕ) : S := ⟨!₂[1 / ((n + 1 : ℕ) * Real.pi), 0], .inl ⟨hpos n, by
    simp [-Nat.cast_add, Real.sin_nat_mul_pi]⟩⟩
  have hq : Tendsto q atTop (𝓝 p) := by
    refine tendsto_subtype_rng.2 ?_
    have hlim : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) * Real.pi)) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const Real.pi
      rw [zero_div] at h2
      refine h2.congr fun n => ?_
      rw [div_div]
      push_cast
      rfl
    have h3 : Continuous fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    have h4 := (h3.tendsto 0).comp hlim
    have h5 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i <;> rfl
    rw [h5] at h4
    exact h4
  obtain ⟨n, hn⟩ := (hq.eventually hV).exists
  -- the connected set contains a point with `sin (1 / x) = 1`
  obtain ⟨m, hm⟩ := exists_nat_ge (n + 1 : ℝ)
  let x : ℝ := 1 / (Real.pi / 2 + m * (2 * Real.pi))
  have hx0 : 0 < x := by positivity
  have hx : x ∈ Icc (0 : ℝ) (1 / ((n + 1 : ℕ) * Real.pi)) := by
    refine ⟨hx0.le, one_div_le_one_div_of_le (by positivity) ?_⟩
    push_cast
    nlinarith [Real.pi_pos]
  obtain ⟨r, hrV, hr⟩ := (hVc.image _ h0.continuousOn).Icc_subset
    (mem_image_of_mem _ (mem_of_mem_nhds hV)) (mem_image_of_mem _ hn) (by simpa [p, q] using hx)
  have hr : (r : EuclideanSpace ℝ (Fin 2)) 0 = x := hr
  have hr1 : (r : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
    rcases r.2 with h | h
    · rw [h.2, hr, one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    · exact absurd (hr.symm.trans h) hx0.ne'
  exact (hVU hrV).ne hr1

/-- **Exercise 2.1.8** (p. 29): the fan of the segments from the origin to the points
`(cos (1 / i), sin (1 / i))`, `i ≥ 1`, and `(1, 0)` is not homeomorphic to a length space. -/
theorem exercise_2_1_8 (Y : Type*) [EMetricSpace Y] [IsLengthSpace Y] :
    IsEmpty (((⋃ i : ℕ, segment ℝ (0 : EuclideanSpace ℝ (Fin 2))
      !₂[Real.cos (1 / (i + 1)), Real.sin (1 / (i + 1))]) ∪ segment ℝ 0 !₂[1, 0] :
        Set (EuclideanSpace ℝ (Fin 2))) ≃ₜ Y) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := (⋃ i : ℕ, segment ℝ 0
      !₂[Real.cos (1 / (i + 1)), Real.sin (1 / (i + 1))]) ∪ segment ℝ 0 !₂[1, 0]
  have h0 : Continuous fun p : S => (p : EuclideanSpace ℝ (Fin 2)) 0 := by fun_prop
  have h1 : Continuous fun p : S => (p : EuclideanSpace ℝ (Fin 2)) 1 := by fun_prop
  let p : S := ⟨!₂[1, 0], .inr (right_mem_segment ℝ _ _)⟩
  refine isEmpty_homeomorph_of_forall_not_isPreconnected (p := p)
    (U := {q | 0 < (q : EuclideanSpace ℝ (Fin 2)) 0})
    ((isOpen_lt continuous_const h0).mem_nhds (by simp [p])) (fun V hVU hV hVc => ?_) Y
  -- the end points of the segments tend to `p`
  let q (n : ℕ) : S := ⟨!₂[Real.cos (1 / (n + 1)), Real.sin (1 / (n + 1))],
    .inl (mem_iUnion.2 ⟨n, right_mem_segment ℝ _ _⟩)⟩
  have hq : Tendsto q atTop (𝓝 p) := by
    refine tendsto_subtype_rng.2 ?_
    have h3 : Continuous fun x : ℝ => (!₂[Real.cos x, Real.sin x] : EuclideanSpace ℝ (Fin 2)) := by
      fun_prop
    have h4 := (h3.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.cos_zero, Real.sin_zero] at h4
    exact h4
  obtain ⟨n, hn⟩ := (hq.eventually hV).exists
  -- the quotient of the coordinates takes countably many values
  let f : S → ℝ := fun r => (r : EuclideanSpace ℝ (Fin 2)) 1 / (r : EuclideanSpace ℝ (Fin 2)) 0
  have hf : ContinuousOn f V := h1.continuousOn.div h0.continuousOn fun r hr => (hVU hr).ne'
  have hc : (f '' V).Countable := by
    refine ((countable_range fun i : ℕ => Real.sin (1 / (i + 1)) / Real.cos (1 / (i + 1))).insert
      0).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 < (r : EuclideanSpace ℝ (Fin 2)) 0 := hVU hr
    rcases r.2 with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [segment_eq_image'] at hi
      obtain ⟨t, -, ht⟩ := hi
      refine .inr ⟨i, ?_⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [← ht] at hr0
        simp at hr0
      simp only [f, ← ht]
      simp [mul_div_mul_left _ _ ht0]
    · rw [segment_eq_image'] at h
      obtain ⟨t, -, ht⟩ := h
      refine .inl ?_
      simp only [f, ← ht]
      simp
  have h := eq_of_isPreconnected_of_countable hVc hf hc (mem_of_mem_nhds hV) hn
  have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hn1 : (1 : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs : 0 < Real.sin (1 / (n + 1)) := Real.sin_pos_of_pos_of_le_one hn0 hn1
  have hcos : 0 < Real.cos (1 / (n + 1)) := Real.cos_pos_of_le_one (by rwa [abs_of_pos hn0])
  have h5 : 0 / 1 = Real.sin (1 / (n + 1)) / Real.cos (1 / (n + 1)) := h
  rw [zero_div] at h5
  exact (div_pos hs hcos).ne h5

end MetricGeometry

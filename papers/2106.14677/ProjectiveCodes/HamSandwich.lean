module

public import TopComb.OddMaps.Balanced
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Spherical ham sandwich bounds

Theorem 12 of arXiv:2106.14677. The closed half-space formulation works for all
finite measures, including measures that charge a hyperplane.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open TopComb TopComb.Rips TopComb.OddMaps MeasureTheory Set

namespace ProjectiveCodes

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- The closed half-space with inward unit normal `a`. -/
def posHalf {d : ℕ} (a : S d) : Set (E d) := {y | 0 ≤ ⟪y, a.val⟫_ℝ}

/-- The opposite closed half-space. -/
def negHalf {d : ℕ} (a : S d) : Set (E d) := {y | ⟪y, a.val⟫_ℝ ≤ 0}

@[simp] theorem posHalf_neg {d : ℕ} (a : S d) : posHalf (-a) = negHalf a := by
  ext y
  simp [posHalf, negHalf]

@[simp] theorem negHalf_neg {d : ℕ} (a : S d) : negHalf (-a) = posHalf a := by
  ext y
  simp [posHalf, negHalf]

theorem halfspaces_union {d : ℕ} (a : S d) : posHalf a ∪ negHalf a = univ := by
  ext y
  simp only [mem_union, mem_ofPred_eq, posHalf, negHalf, mem_univ, iff_true]
  exact le_total 0 _

theorem isClosed_posHalf {d : ℕ} (a : S d) : IsClosed (posHalf a) := by
  exact isClosed_le continuous_const (by fun_prop)

theorem isClosed_negHalf {d : ℕ} (a : S d) : IsClosed (negHalf a) := by
  exact isClosed_le (by fun_prop) continuous_const

/-- The closed positive hemisphere on the unit sphere. -/
def posHemisphere {d : ℕ} (a : S d) : Set (S d) := Subtype.val ⁻¹' posHalf a

/-- The closed negative hemisphere on the unit sphere. -/
def negHemisphere {d : ℕ} (a : S d) : Set (S d) := Subtype.val ⁻¹' negHalf a

/-- A positive weighted average of zero has terms of both weak signs. -/
theorem signs_of_weighted_sum_zero {X : Type*} (A : Finset X) (w f : X → ℝ)
    (hA : A.Nonempty) (hw : ∀ a ∈ A, 0 < w a) (hs : ∑ a ∈ A, w a * f a = 0) :
    (∃ a ∈ A, f a ≤ 0) ∧ ∃ a ∈ A, 0 ≤ f a := by
  constructor
  · by_contra h
    push Not at h
    have hp := Finset.sum_pos (fun a ha => mul_pos (hw a ha) (h a ha)) hA
    linarith
  · by_contra h
    push Not at h
    have hp := Finset.sum_neg (fun a ha => mul_neg_of_pos_of_neg (hw a ha) (h a ha)) hA
    linarith

/-- The spherical ham sandwich conclusion of Theorem 12 of arXiv:2106.14677 from a given
projective code. -/
theorem ham_sandwich_of_code {d n : ℕ} {α : ℝ} (hα : α ≤ Real.pi / 2)
    (x : Fin (n + 1) → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j))
    (μ : Fin n → Measure (E d)) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ A : Finset (S d), A.Nonempty ∧ A.card ≤ n + 1 ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - α) ∧
      ∀ i, (∃ a ∈ A, μ i univ ≤ 2 * μ i (negHalf a)) ∧
        (∃ b ∈ A, μ i univ ≤ 2 * μ i (posHalf b)) := by
  let F : S d → Fin n → ℝ := fun a i => (μ i (posHalf a)).toReal - (μ i (negHalf a)).toReal
  have hodd : ∀ a, F (-a) = -F a := by
    intro a
    funext i
    simp [F]
  obtain ⟨A, w, hA, hc, hw, _, hd, hs⟩ := exists_balanced_of_code hα x hx
    (by simp) F hodd
  refine ⟨A, hA, hc, hd, fun i => ?_⟩
  have hi : ∑ a ∈ A, w a * F a i = 0 := by
    simpa using congrArg (fun v : Fin n → ℝ => v i) hs
  obtain ⟨⟨a, ha, hfa⟩, b, hb, hfb⟩ := signs_of_weighted_sum_zero A w (fun y => F y i) hA hw hi
  constructor
  · refine ⟨a, ha, ?_⟩
    have hh : μ i (posHalf a) ≤ μ i (negHalf a) := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      exact sub_nonpos.mp hfa
    calc
      μ i univ = μ i (posHalf a ∪ negHalf a) := by rw [halfspaces_union]
      _ ≤ μ i (posHalf a) + μ i (negHalf a) := measure_union_le _ _
      _ ≤ 2 * μ i (negHalf a) := by rw [two_mul]; exact add_le_add hh le_rfl
  · refine ⟨b, hb, ?_⟩
    have hh : μ i (negHalf b) ≤ μ i (posHalf b) := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      exact sub_nonneg.mp hfb
    calc
      μ i univ = μ i (posHalf b ∪ negHalf b) := by rw [halfspaces_union]
      _ ≤ μ i (posHalf b) + μ i (negHalf b) := measure_union_le _ _
      _ ≤ 2 * μ i (posHalf b) := by rw [two_mul]; exact add_le_add le_rfl hh

/-- Theorem 12 of arXiv:2106.14677 for finite measures on `ℝ^{d+1}`: finitely many nearby
oriented hyperplanes give both weak half-mass inequalities for each of the `n` measures. -/
theorem theorem_12 {d n : ℕ} (hn : 1 ≤ n) (μ : Fin n → Measure (E d))
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ A : Finset (S d), A.Nonempty ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n + 1)) ∧
      ∀ i, (∃ a ∈ A, μ i univ ≤ 2 * μ i (negHalf a)) ∧
        (∃ b ∈ A, μ i univ ≤ 2 * μ i (posHalf b)) := by
  obtain ⟨x, hx⟩ := exists_lifted_code d (show 2 ≤ n + 1 by omega)
  obtain ⟨A, hA, _, hd, hm⟩ := ham_sandwich_of_code
    (projCode_le_pi_div_two d (by omega)) x hx μ
  exact ⟨A, hA, hd, hm⟩

/-- Theorem 12 of arXiv:2106.14677, for finite measures on the sphere. It follows from
`theorem_12` by pushing the measures forward along the inclusion of the sphere. -/
theorem theorem_12_sphere {d n : ℕ} (hn : 1 ≤ n) (μ : Fin n → Measure (S d))
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ A : Finset (S d), A.Nonempty ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n + 1)) ∧
      ∀ i, (∃ a ∈ A, μ i univ ≤ 2 * μ i (negHemisphere a)) ∧
        (∃ b ∈ A, μ i univ ≤ 2 * μ i (posHemisphere b)) := by
  let ν : Fin n → Measure (E d) := fun i => (μ i).map Subtype.val
  have hm : Measurable (Subtype.val : S d → E d) := measurable_subtype_coe
  obtain ⟨A, hA, hd, hν⟩ := theorem_12 hn ν
  refine ⟨A, hA, hd, fun i => ?_⟩
  obtain ⟨⟨a, ha, hna⟩, b, hb, hpb⟩ := hν i
  constructor
  · refine ⟨a, ha, ?_⟩
    simpa only [ν, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      Measure.map_apply hm (isClosed_negHalf a).measurableSet, negHemisphere] using hna
  · refine ⟨b, hb, ?_⟩
    simpa only [ν, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      Measure.map_apply hm (isClosed_posHalf b).measurableSet, posHemisphere] using hpb

end ProjectiveCodes

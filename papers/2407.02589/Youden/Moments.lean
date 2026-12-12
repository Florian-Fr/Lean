module

public import Youden.Events
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Finset.Prod

@[expose] public section

noncomputable section
namespace Youden
open MeasureTheory Set Finset
open scoped ENNReal

/-- The probability that an ordered pair of observations both exceed the mean. -/
def bothAbove {n : ℕ} (i j : Fin n) : Set (Fin n → ℝ) := {z | i ∈ above z ∧ j ∈ above z}

private theorem measurableSet_mem_above {n : ℕ} (i : Fin n) :
    MeasurableSet {z : Fin n → ℝ | i ∈ above z} := by
  have h : Measurable (fun z : Fin n → ℝ => (∑ j, z j) / n) :=
    (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j).div_const _
  simpa [above] using measurableSet_lt h (measurable_pi_apply i)

theorem measurableSet_bothAbove {n : ℕ} (i j : Fin n) : MeasurableSet (bothAbove i j) :=
  (measurableSet_mem_above i).inter (measurableSet_mem_above j)

private theorem expect_count {n : ℕ} (f : ℕ → ℝ) :
    (∫ z, f (above z).card ∂gaussSamples n) =
      ∑ k ∈ range (n+1), (youden n k).toReal * f k := by
  classical
  let μ := gaussSamples n
  have : IsProbabilityMeasure μ := by unfold μ gaussSamples; infer_instance
  let g (k : ℕ) := ({z : Fin n → ℝ | (above z).card = k} : Set _).indicator (fun _ => f k)
  have hg (k) : Integrable (g k) μ :=
    (integrable_const _).indicator (measurableSet_card_above n k)
  have calcAt (z : Fin n → ℝ) : f (above z).card = ∑ k ∈ range (n+1), g k z := by
    have hc := (above z).card_le_univ
    simp only [Fintype.card_fin] at hc
    simp [g, Set.indicator_apply, Finset.mem_range, Nat.lt_succ_of_le hc]
  change (∫ z, f (above z).card ∂μ) = _
  simp_rw [calcAt]
  rw [integral_finsetSum _ fun i _ => hg i]
  apply Finset.sum_congr rfl
  intro k _
  rw [show g k = _ from rfl, integral_indicator_const (f k) (measurableSet_card_above n k)]
  rfl

theorem count_mass (n : ℕ) : ∑ k ∈ range (n+1), (youden n k).toReal = 1 := by
  have : IsProbabilityMeasure (gaussSamples n) := by unfold gaussSamples; infer_instance
  simpa using (expect_count (n := n) (fun _ => 1)).symm

/-- Counting ordered pairs in two ways gives the second factorial moment of
the number of observations above their mean. -/
theorem pair_moment (n : ℕ) {q : ℝ}
    (hq : ∀ i j : Fin n, i ≠ j → (gaussSamples n).real (bothAbove i j) = q) :
    ∑ k ∈ range (n+1), (youden n k).toReal * (k*(k-1) : ℕ) = (n*(n-1) : ℕ) * q := by
  classical
  let μ := gaussSamples n
  have : IsProbabilityMeasure μ := by unfold μ gaussSamples; infer_instance
  let pairs := (univ : Finset (Fin n)).offDiag
  let g (p : Fin n × Fin n) := (bothAbove p.1 p.2).indicator (fun _ => (1:ℝ))
  have hg (p) : Integrable (g p) μ :=
    (integrable_const _).indicator (measurableSet_bothAbove _ _)
  have calcAt (z : Fin n → ℝ) :
      (((above z).card * ((above z).card - 1) : ℕ) : ℝ) = ∑ p ∈ pairs, g p z := by
    have eq : pairs.filter (fun p => p.1 ∈ above z ∧ p.2 ∈ above z) = (above z).offDiag := by
      ext p
      simp [pairs, and_comm, and_left_comm]
    rw [Nat.mul_sub_one, ← Finset.offDiag_card, ← eq]
    simp [g, bothAbove, Set.indicator_apply, Finset.sum_boole]
  rw [← expect_count (fun k => ((k*(k-1) : ℕ) : ℝ))]
  change (∫ z, _ ∂μ) = _
  simp_rw [calcAt]
  rw [integral_finsetSum _ fun p _ => hg p]
  calc
    _ = ∑ _p ∈ pairs, q := by
      apply Finset.sum_congr rfl
      intro p hp
      change (∫ z, (bothAbove p.1 p.2).indicator (fun _ => (1:ℝ)) z ∂μ) = q
      rw [integral_indicator_const _ (measurableSet_bothAbove _ _)]
      simpa [μ] using hq p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    _ = _ := by simp [pairs, Finset.offDiag_card, Nat.mul_sub_one]

/-- For five observations the first two factorial moments, sign symmetry,
and the probability of a fixed positive pair determine the central count. -/
theorem five_from_pair {q : ℝ}
    (hq : ∀ i j : Fin 5, i ≠ j → (gaussSamples 5).real (bothAbove i j) = q)
    (hz : youden 5 0 = 0)
    (symm : ∀ k ≤ 5, youden 5 (5-k) = youden 5 k) :
    (youden 5 2).toReal = 3/2 - 5*q := by
  have mass := count_mass 5
  have moment := pair_moment 5 hq
  have h5 := symm 0 (by decide)
  have h4 := symm 1 (by decide)
  have h3 := symm 2 (by decide)
  norm_num at h5 h4 h3
  norm_num [Finset.sum_range_succ, h5, h4, h3, hz] at mass moment
  linarith

/-- The analogous identity for four observations. -/
theorem four_from_pair {q : ℝ}
    (hq : ∀ i j : Fin 4, i ≠ j → (gaussSamples 4).real (bothAbove i j) = q)
    (hz : youden 4 0 = 0)
    (symm : ∀ k ≤ 4, youden 4 (4-k) = youden 4 k) :
    (youden 4 2).toReal = 3 - 12*q := by
  have mass := count_mass 4
  have moment := pair_moment 4 hq
  have h4 := symm 0 (by decide)
  have h3 := symm 1 (by decide)
  norm_num at h4 h3
  norm_num [Finset.sum_range_succ, h4, h3, hz] at mass moment
  linarith

end Youden

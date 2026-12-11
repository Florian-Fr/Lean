module

public import NonlinearLL.LowerBound
public import NonlinearLL.Spaces
public import NonlinearLL.Angle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# A family forcing large variation

The family used here consists of indicators of the initial intervals
`[0,(j+1)/n]`. Orthogonality to these functions is equivalent to zero average on
each of the `n` adjacent equal subintervals. This is equivalent to the disjoint
indicator family in Section 6, by triangular row operations.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NonlinearLL

/-- The equally spaced partition points. -/
def partitionPoint (n k : ℕ) : ℝ := (k : ℝ) / n

theorem partitionPoint_mem {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    partitionPoint n k ∈ Icc (0 : ℝ) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hn'.le
  · exact (div_le_one hn').mpr (by exact_mod_cast hk)

theorem partitionPoint_lt_succ {n k : ℕ} (hn : 0 < n) :
    partitionPoint n k < partitionPoint n (k + 1) := by
  unfold partitionPoint
  apply (div_lt_div_iff_of_pos_right (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  exact_mod_cast Nat.lt_succ_self k

@[simp] theorem partitionPoint_zero (n : ℕ) : partitionPoint n 0 = 0 := by
  simp [partitionPoint]

theorem partitionPoint_self {n : ℕ} (hn : 0 < n) : partitionPoint n n = 1 := by
  simp [partitionPoint, Nat.ne_of_gt hn]

/-- A concrete real-valued integrable forcing family. -/
def forcingFamily (n : ℕ) (j : Fin n) : ℝ → ℝ :=
  (Iic (partitionPoint n (j.val + 1))).indicator (fun _ => 1)

theorem forcingFamily_intervalIntegrable (n : ℕ) (j : Fin n) :
    IntervalIntegrable (forcingFamily n j) volume 0 1 := by
  have h : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  exact ⟨h.1.indicator measurableSet_Iic, h.2.indicator measurableSet_Iic⟩

theorem integral_forcingFamily_mul (n : ℕ) (j : Fin n) (h : ℝ → ℂ) :
    (∫ x in (0 : ℝ)..1, (forcingFamily n j x : ℂ) * h x) =
      ∫ x in (0 : ℝ)..partitionPoint n (j.val + 1), h x := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have heq : (fun x => (forcingFamily n j x : ℂ) * h x) =
      (Iic (partitionPoint n (j.val + 1))).indicator h := by
    funext x
    by_cases hx : x ≤ partitionPoint n (j.val + 1)
    · simp [forcingFamily, Set.indicator, hx]
    · simp [forcingFamily, Set.indicator, hx]
  rw [heq]
  exact intervalIntegral.integral_indicator
    (partitionPoint_mem hn (Nat.succ_le_of_lt j.isLt))

/-- Orthogonality to the cumulative indicators gives zero average on every bin. -/
theorem bin_integral_eq_zero {n : ℕ} (hn : 0 < n) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Icc 0 1))
    (hz : ∀ j : Fin n, (∫ x in (0 : ℝ)..1, (forcingFamily n j x : ℂ) * h x) = 0)
    {k : ℕ} (hk : k < n) :
    (∫ x in partitionPoint n k..partitionPoint n (k + 1), h x) = 0 := by
  have hcum : ∀ l ≤ n, (∫ x in (0 : ℝ)..partitionPoint n l, h x) = 0 := by
    intro l hl
    cases l with
    | zero => simp
    | succ l =>
      have hln : l < n := by omega
      simpa only [integral_forcingFamily_mul, Fin.val_mk] using hz ⟨l, hln⟩
  have hu := partitionPoint_mem hn (Nat.le_of_lt hk)
  have hv := partitionPoint_mem hn (Nat.succ_le_of_lt hk)
  have hiu : IntervalIntegrable h volume 0 (partitionPoint n k) :=
    (hh.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  have hiv : IntervalIntegrable h volume 0 (partitionPoint n (k + 1)) :=
    (hh.mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1
  rw [← intervalIntegral.integral_interval_sub_left hiv hiu,
    hcum (k + 1) (Nat.succ_le_of_lt hk), hcum k (Nat.le_of_lt hk), sub_self]

/-- Adding the strict local phase-variation bounds over the equal partition. -/
theorem pi_mul_lt_integral_of_bin_zeros {n : ℕ} (hn : 0 < n)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 1))
    (hzero : ∀ k < n, (∫ x in partitionPoint n k..partitionPoint n (k + 1),
      Complex.exp ((g x : ℂ) * Complex.I)) = 0) :
    Real.pi * n < ∫ x in (0 : ℝ)..1, |g' x| := by
  have hsub (k : ℕ) (hk : k < n) :
      Icc (partitionPoint n k) (partitionPoint n (k + 1)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (partitionPoint_mem hn (Nat.le_of_lt hk)).1
      (partitionPoint_mem hn (Nat.succ_le_of_lt hk)).2
  have hlocal (k : ℕ) (hk : k < n) :
      Real.pi < ∫ x in partitionPoint n k..partitionPoint n (k + 1), |g' x| := by
    apply pi_lt_integral_abs_of_zero_average (partitionPoint_lt_succ hn)
      (hg.mono (hsub k hk)) ?_
      ((hg'.mono (hsub k hk)).intervalIntegrable_of_Icc (partitionPoint_lt_succ hn).le)
      (hzero k hk)
    intro t ht
    exact hderiv t ⟨lt_of_le_of_lt (partitionPoint_mem hn (Nat.le_of_lt hk)).1 ht.1,
      lt_of_lt_of_le ht.2 (partitionPoint_mem hn (Nat.succ_le_of_lt hk)).2⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
    (fun k hk => hlocal k (Finset.mem_range.mp hk))
  have htel := intervalIntegral.sum_integral_adjacent_intervals
    (a := partitionPoint n) (n := n) (f := fun x => |g' x|) (μ := volume)
    (fun k hk => ((hg'.norm).mono (hsub k hk)).intervalIntegrable_of_Icc
      (partitionPoint_lt_succ hn).le)
  simpa [htel, partitionPoint_self hn, mul_comm] using hsum

/-- Transfer the partition estimate along a differentiable angle lift. -/
theorem pi_mul_lt_integral_norm_of_angle {n : ℕ} (hn : 0 < n)
    {h h' : ℝ → ℂ} {g g' : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 1)) (hh' : ContinuousOn h' (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 1))
    (hlift : ∀ x ∈ Icc (0 : ℝ) 1, Complex.exp ((g x : ℂ) * Complex.I) = h x)
    (hspeed : ∀ x ∈ Icc (0 : ℝ) 1, |g' x| ≤ ‖h' x‖)
    (hz : ∀ j : Fin n, (∫ x in (0 : ℝ)..1, (forcingFamily n j x : ℂ) * h x) = 0) :
    Real.pi * n < ∫ x in (0 : ℝ)..1, ‖h' x‖ := by
  have hphase : Real.pi * n < ∫ x in (0 : ℝ)..1, |g' x| := by
    apply pi_mul_lt_integral_of_bin_zeros hn hg hderiv hg'
    intro k hk
    rw [← bin_integral_eq_zero hn hh hz hk]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (partitionPoint n k) (partitionPoint n (k + 1)) := by
      simpa [uIcc_of_le (partitionPoint_lt_succ hn).le] using hx
    exact hlift x ⟨(partitionPoint_mem hn (Nat.le_of_lt hk)).1.trans hx'.1,
      hx'.2.trans (partitionPoint_mem hn (Nat.succ_le_of_lt hk)).2⟩
  apply hphase.trans_le
  exact intervalIntegral.integral_mono_on (by norm_num)
    (hg'.norm.intervalIntegrable_of_Icc (by norm_num))
    (hh'.norm.intervalIntegrable_of_Icc (by norm_num)) hspeed

/-- Theorem 6.1 for the explicit cumulative-indicator family. -/
theorem forcingFamily_w11_gt {n : ℕ} (hn : 1 ≤ n) (h : ℝ → ℂ)
    (hc : ContDiffOn ℝ 1 h (Icc 0 1))
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, ‖h x‖ = 1)
    (hz : ∀ j : Fin n, (∫ x in (0 : ℝ)..1, (forcingFamily n j x : ℂ) * h x) = 0) :
    1 + Real.pi * n < w11 h := by
  have hdc : ContinuousOn (derivWithin h (Icc 0 1)) (Icc 0 1) :=
    hc.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt h (derivWithin h (Icc 0 1) x) x := by
    intro x hx
    exact (hc.differentiableOn (by norm_num) x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨g, g', hgc, hgd, hg'c, hlift, hspeed⟩ :=
    exists_angle_lift (by norm_num : (0 : ℝ) < 1) h (derivWithin h (Icc 0 1))
      hc.continuousOn hderiv hdc hu
  have hvar := pi_mul_lt_integral_norm_of_angle hn hc.continuousOn hdc
    hgc hgd hg'c hlift hspeed hz
  have hnorm : (∫ x in (0 : ℝ)..1, ‖h x‖) = 1 := by
    calc
      (∫ x in (0 : ℝ)..1, ‖h x‖) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hu x (by simpa using hx)
      _ = 1 := by simp
  unfold w11
  rw [hnorm]
  simpa only [add_comm] using add_lt_add_left hvar 1

/-- **Theorem 6.1.** For every positive `n` there are `n` real integrable
functions such that annihilating all of them by a `C¹` unit-circle-valued map
requires `W^{1,1}` norm strictly larger than `1 + πn`. -/
theorem exists_forcing_family (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : Fin n → ℝ → ℝ, (∀ j, IntervalIntegrable (f j) volume 0 1) ∧
      ∀ h : ℝ → ℂ, ContDiffOn ℝ 1 h (Icc 0 1) →
        (∀ x ∈ Icc (0 : ℝ) 1, ‖h x‖ = 1) →
        (∀ j, (∫ x in (0 : ℝ)..1, (f j x : ℂ) * h x) = 0) →
        1 + Real.pi * n < w11 h :=
  ⟨forcingFamily n, forcingFamily_intervalIntegrable n, fun h hc hu hz =>
    forcingFamily_w11_gt hn h hc hu hz⟩

end NonlinearLL

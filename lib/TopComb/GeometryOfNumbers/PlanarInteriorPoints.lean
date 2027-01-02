module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TopComb.GeometryOfNumbers.FullyShiftedBodies

/-!
# Integer points in the interior of a planar fully shifted body

Let `A` be a fully shifted body in the plane with the intercepts `p ≥ q` and let `q = h + δ` for a
natural number `h` and `0 < δ ≤ 1`.

* `levelWidth A t`: the largest `x` with `(x, t) ∈ A`;
* `IsAntiBlocking.sum_ceil_le_ncard_interior`: the integer points in the interior, counted by rows;
* `IsFullyShifted.volume_le_sum_levelWidth`: the area, bounded by the widths of the rows;
* `IsFullyShifted.volume_sub_le_ncard_interior`: **the first bound**: the interior of `A` has at
  least `vol A - p - q / 2 + δ (3 - δ) / 2` integer points.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), proof of Theorem 1.4.
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped ENNReal

namespace TopComb.GeometryOfNumbers

variable {A : Set (Fin 2 → ℝ)}

/-- The largest `x` such that the point `(x, t)` belongs to `A`. -/
noncomputable def levelWidth (A : Set (Fin 2 → ℝ)) (t : ℝ) : ℝ := sSup {x | ![x, t] ∈ A}

theorem IsAntiBlocking.isGreatest_levelWidth (hA : IsAntiBlocking A) {t : ℝ} (ht : 0 ≤ t)
    (htq : t ≤ intercept A 1) : IsGreatest {x | ![x, t] ∈ A} (levelWidth A t) := by
  have h1 : IsCompact {x | ![x, t] ∈ A} := by
    have h2 : IsClosed {x | ![x, t] ∈ A} := hA.isCompact.isClosed.preimage
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    refine (isCompact_Icc (a := (0 : ℝ)) (b := intercept A 0)).of_isClosed_subset h2 fun x hx =>
      ⟨hA.nonneg _ hx 0, hA.le_intercept hx 0⟩
  refine h1.isGreatest_sSup ⟨0, ?_⟩
  have h3 := (hA.single_mem_iff ht).2 htq
  change ![0, t] ∈ A
  convert h3 using 1
  ext i; fin_cases i <;> simp

theorem IsAntiBlocking.levelWidth_zero (hA : IsAntiBlocking A) :
    levelWidth A 0 = intercept A 0 := by
  have h1 := hA.isGreatest_levelWidth le_rfl (hA.intercept_nonneg 1)
  refine le_antisymm (hA.le_intercept h1.1 0) (h1.2 ?_)
  have h2 := (hA.isGreatest_intercept 0).1.2
  change ![intercept A 0, 0] ∈ A
  convert h2 using 1
  ext i; fin_cases i <;> simp

/-- The transfer property in terms of the widths of the rows. -/
theorem IsFullyShifted.add_sub_le_levelWidth (hA : IsFullyShifted A) {x s t : ℝ}
    (h : ![x, t] ∈ A) (hs : 0 ≤ s) (hst : s ≤ t) : x + (t - s) ≤ levelWidth A s := by
  have h1 := hA.transfer_mem _ h 0 1 (by decide) (t - s) (sub_nonneg.2 hst) (by simpa using hs)
  refine (hA.isGreatest_levelWidth hs (hst.trans (hA.le_intercept h 1))).2 ?_
  change ![x + (t - s), s] ∈ A
  convert h1 using 1
  ext i; fin_cases i <;> simp

/-! ### The count by rows -/

/-- **The integer points in the interior, counted by rows.** If `(w j, j + 1) ∈ A` for the rows
`j + 1 < q`, then the interior of `A` has at least `∑ j, (⌈w j⌉ - 1)` integer points. -/
theorem IsAntiBlocking.sum_ceil_le_ncard_interior (hA : IsAntiBlocking A) {h : ℕ}
    (hq : (h : ℝ) < intercept A 1) {w : ℕ → ℝ} (hw0 : ∀ j < h, 0 < w j)
    (hw : ∀ j < h, ![w j, j + 1] ∈ A) :
    ∑ j ∈ range h, ((⌈w j⌉ : ℝ) - 1) ≤ (integerPoints (interior A)).ncard := by
  have hfin := finite_integerPoints (hA.isCompact.isBounded.subset (interior_subset (s := A)))
  have hceil (j : ℕ) (hj : j < h) : 1 ≤ ⌈w j⌉ := Int.ceil_pos.2 (hw0 j hj)
  have h1 : ∑ j ∈ range h, ((⌈w j⌉ : ℝ) - 1) =
      (((range h).sigma fun j => range (⌈w j⌉ - 1).toNat).card : ℝ) := by
    rw [card_sigma, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have h2 := Int.toNat_of_nonneg (sub_nonneg.2 (hceil j (mem_range.1 hj)))
    rw [card_range]
    have h3 : (((⌈w j⌉ - 1).toNat : ℤ) : ℝ) = ((⌈w j⌉ - 1 : ℤ) : ℝ) := by rw [h2]
    push_cast at h3
    exact h3.symm
  rw [h1, Set.ncard_eq_toFinset_card _ hfin]
  refine Nat.cast_le.2 (card_le_card_of_injOn
    (fun x => ![(x.2 : ℤ) + 1, (x.1 : ℤ) + 1]) (fun x hx => ?_) fun x _ y _ hxy => ?_)
  · obtain ⟨j, k⟩ := x
    obtain ⟨hj, hk⟩ := mem_sigma.1 hx
    have hj' := mem_range.1 hj
    have hk' : (k : ℤ) + 1 < ⌈w j⌉ := by
      have := mem_range.1 hk
      simp only at this
      omega
    have hk2 : (k : ℝ) + 1 < w j := by simpa using Int.lt_ceil.1 hk'
    have hjq : (j : ℝ) + 1 < intercept A 1 := by
      refine lt_of_le_of_lt ?_ hq
      exact_mod_cast hj'
    refine mem_coe.2 (hfin.mem_toFinset.2 (hA.mem_interior_iff.2 ⟨fun i => ?_, ?_⟩))
    · fin_cases i <;> simp <;> positivity
    · -- a point between `(w j, j + 1)` and `(0, q)`
      set q := intercept A 1
      have hwj := hw0 j hj'
      have h2 := (hA.isGreatest_intercept 1).1.2
      obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (k : ℝ) + 1 < (1 - s) * w j := by
        refine ⟨(w j - (k + 1)) / (2 * w j), by apply div_pos <;> linarith, ?_, ?_⟩
        · rw [div_lt_one (by positivity)]
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        · have h3 : (1 - (w j - (k + 1)) / (2 * w j)) * w j = (w j + (k + 1)) / 2 := by
            field_simp; ring
          rw [h3]; linarith
      have h3 := hA.convex (hw j hj') h2 (a := 1 - s) (b := s) (by linarith) hs0.le (by ring)
      refine ⟨min ((1 - s) * w j - (k + 1)) (s * (q - (j + 1))),
        lt_min (by linarith) (mul_pos hs0 (by linarith)), hA.mem_of_le _ h3 _ (fun i => ?_)
          fun i => ?_⟩
      · have h4 : 0 < min ((1 - s) * w j - (k + 1)) (s * (q - (j + 1))) :=
          lt_min (by linarith) (mul_pos hs0 (by linarith))
        fin_cases i <;> simp only [Pi.zero_apply] <;> refine add_nonneg ?_ h4.le <;> simp <;>
          positivity
      · fin_cases i
        · have h4 := min_le_left ((1 - s) * w j - (k + 1)) (s * (q - (j + 1)))
          simp
          linarith
        · have h4 := min_le_right ((1 - s) * w j - (k + 1)) (s * (q - (j + 1)))
          simp
          linarith
  · obtain ⟨j, k⟩ := x
    obtain ⟨j', k'⟩ := y
    have h2 := congrFun hxy 0
    have h3 := congrFun hxy 1
    simp at h2 h3
    rw [h2, h3]

/-! ### The area -/

/-- The area of the trapezoid `c ≤ y ≤ c + w`, `0 ≤ x ≤ a - (y - c)`. -/
theorem volume_trapezoid_le {a c w : ℝ} (hw : 0 ≤ w) (hwa : w ≤ a) :
    volume {v : Fin 2 → ℝ | (c ≤ v 1 ∧ v 1 ≤ c + w) ∧ 0 ≤ v 0 ∧ v 0 ≤ a - (v 1 - c)} ≤
      ENNReal.ofReal (a * w - w ^ 2 / 2) := by
  let T : Set (ℝ × ℝ) := {x | (c ≤ x.2 ∧ x.2 ≤ c + w) ∧ 0 ≤ x.1 ∧ x.1 ≤ a - (x.2 - c)}
  have hT : MeasurableSet T := by
    refine (IsClosed.measurableSet ?_)
    exact ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)).inter
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst (by fun_prop)))
  have h1 : volume {v : Fin 2 → ℝ | (c ≤ v 1 ∧ v 1 ≤ c + w) ∧ 0 ≤ v 0 ∧ v 0 ≤ a - (v 1 - c)} =
      volume T := (volume_preserving_finTwoArrow ℝ).measure_preimage hT.nullMeasurableSet
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm hT]
  have h2 : ∫ y in Set.Icc c (c + w), (a - (y - c)) = a * w - w ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun y => a - y) c,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _)]
    simp
    ring
  rw [← h2, ofReal_integral_eq_lintegral_ofReal]
  · rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Set.Icc c (c + w)
    · rw [Set.indicator_of_mem hy]
      have h3 : (fun x => (x, y)) ⁻¹' T ⊆ Set.Icc 0 (a - (y - c)) := fun x hx => hx.2
      refine (measure_mono h3).trans_eq ?_
      rw [Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hy, nonpos_iff_eq_zero]
      exact measure_mono_null (fun x hx => hy hx.1) measure_empty
  · exact (by fun_prop : Continuous fun y : ℝ => a - (y - c)).continuousOn.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have := hy.2
    change 0 ≤ a - (y - c)
    linarith

/-- **The area, bounded by the widths of the rows.** -/
theorem IsFullyShifted.volume_le_sum_levelWidth (hA : IsFullyShifted A) {h : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hq : intercept A 1 = h + δ) :
    volume.real A ≤ ∑ j ∈ range h, (levelWidth A j - 1 / 2) +
      (levelWidth A h * δ - δ ^ 2 / 2) := by
  let W (c w : ℝ) : Set (Fin 2 → ℝ) :=
    {v | (c ≤ v 1 ∧ v 1 ≤ c + w) ∧ 0 ≤ v 0 ∧ v 0 ≤ levelWidth A c - (v 1 - c)}
  have hq0 : ![0, intercept A 1] ∈ A := by
    convert (hA.isGreatest_intercept 1).1.2 using 1
    ext i; fin_cases i <;> simp
  have hwidth (j : ℕ) (hj : j ≤ h) : (h : ℝ) - j + δ ≤ levelWidth A j := by
    have hj' : (j : ℝ) ≤ h := by exact_mod_cast hj
    have := hA.add_sub_le_levelWidth hq0 (Nat.cast_nonneg j) (by rw [hq]; linarith)
    rw [hq] at this
    linarith
  have hcov : A ⊆ (⋃ j ∈ range h, W j 1) ∪ W h δ := by
    intro v hv
    have hv1 : ![v 0, v 1] ∈ A := by
      convert hv using 1
      ext i; fin_cases i <;> simp
    have h0 : 0 ≤ v 0 := hA.nonneg v hv 0
    have h1 : 0 ≤ v 1 := hA.nonneg v hv 1
    have h2 : v 1 ≤ h + δ := (hA.le_intercept hv 1).trans_eq hq
    have h3 (c : ℝ) (hc : 0 ≤ c) (hcv : c ≤ v 1) : v 0 ≤ levelWidth A c - (v 1 - c) := by
      have := hA.add_sub_le_levelWidth hv1 hc hcv
      linarith
    rcases le_or_gt (h : ℝ) (v 1) with h4 | h4
    · exact Or.inr ⟨⟨h4, h2⟩, h0, h3 h (Nat.cast_nonneg h) h4⟩
    · refine Or.inl (Set.mem_iUnion₂.2 ⟨⌊v 1⌋₊, mem_range.2 ((Nat.floor_lt h1).2 h4), ?_⟩)
      exact ⟨⟨Nat.floor_le h1, (Nat.lt_floor_add_one _).le⟩, h0,
        h3 _ (Nat.cast_nonneg _) (Nat.floor_le h1)⟩
  have h1 (j : ℕ) (hj : j < h) : volume (W j 1) ≤ ENNReal.ofReal (levelWidth A j - 1 / 2) := by
    have h2 := hwidth j hj.le
    have h3 : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj
    refine (volume_trapezoid_le zero_le_one (by linarith)).trans_eq ?_
    congr 1; ring
  have h2 : volume (W h δ) ≤ ENNReal.ofReal (levelWidth A h * δ - δ ^ 2 / 2) :=
    volume_trapezoid_le hδ0.le (by have := hwidth h le_rfl; linarith)
  have h3 (j : ℕ) (hj : j ∈ range h) : 0 ≤ levelWidth A j - 1 / 2 := by
    have h2 := hwidth j (mem_range.1 hj).le
    have h3 : (j : ℝ) + 1 ≤ h := by exact_mod_cast mem_range.1 hj
    linarith
  have h4 : 0 ≤ levelWidth A h * δ - δ ^ 2 / 2 := by
    have h5 := hwidth h le_rfl
    nlinarith
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (sum_nonneg h3) h4) ?_
  rw [ENNReal.ofReal_add (sum_nonneg h3) h4, ENNReal.ofReal_sum_of_nonneg h3]
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add ?_ h2))
  exact (measure_biUnion_finset_le _ _).trans (sum_le_sum fun j hj => h1 j (mem_range.1 hj))

/-- **The first bound for the integer points in the interior** of a planar fully shifted body with
the intercepts `p ≥ q = h + δ`, where `h` is a natural number and `0 < δ ≤ 1`. -/
theorem IsFullyShifted.volume_sub_le_ncard_interior (hA : IsFullyShifted A) {h : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq : intercept A 1 = h + δ) :
    volume.real A - (intercept A 0 + intercept A 1 / 2 - δ * (3 - δ) / 2) ≤
      (integerPoints (interior A)).ncard := by
  have hle (j : ℕ) (hj : j < h) : (j : ℝ) + 1 ≤ intercept A 1 := by
    have : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj
    rw [hq]; linarith
  have hq0 : ![0, intercept A 1] ∈ A := by
    convert (hA.isGreatest_intercept 1).1.2 using 1
    ext i; fin_cases i <;> simp
  have hpos (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ h) : δ ≤ levelWidth A c := by
    have := hA.add_sub_le_levelWidth hq0 hc0 (by rw [hq]; linarith)
    rw [hq] at this
    linarith
  have h1 := hA.sum_ceil_le_ncard_interior (h := h) (by rw [hq]; linarith)
    (w := fun j => levelWidth A (j + 1)) (fun j hj => hδ0.trans_le (hpos _ (by positivity)
      (by exact_mod_cast hj))) fun j hj =>
        (hA.isGreatest_levelWidth (by positivity) (hle j hj)).1
  have h2 : ∑ j ∈ range h, (levelWidth A (j + 1) - 1) ≤
      ∑ j ∈ range h, ((⌈levelWidth A (j + 1)⌉ : ℝ) - 1) :=
    sum_le_sum fun j _ => by linarith [Int.le_ceil (levelWidth A (j + 1))]
  have h3 := hA.volume_le_sum_levelWidth hδ0 hq
  have h4 : ∑ j ∈ range h, levelWidth A j + levelWidth A h =
      ∑ j ∈ range h, levelWidth A (j + 1) + intercept A 0 := by
    have h5 := sum_range_succ (fun j : ℕ => levelWidth A j) h
    rw [sum_range_succ', Nat.cast_zero, hA.levelWidth_zero] at h5
    rw [← h5]
    push_cast
    rfl
  have h5 := hpos h (Nat.cast_nonneg h) le_rfl
  rw [sum_sub_distrib] at h2 h3
  simp only [sum_const, card_range, nsmul_eq_mul] at h2 h3
  rw [hq]
  nlinarith [mul_nonneg (sub_nonneg.2 hδ1) (sub_nonneg.2 h5)]

end TopComb.GeometryOfNumbers

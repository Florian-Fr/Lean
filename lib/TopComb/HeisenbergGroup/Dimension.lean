module

public import TopComb.HeisenbergGroup.ShortestPaths
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.MeasureTheory.Covering.PackingNumber
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Hausdorff dimension of the Heisenberg group

The Lebesgue measure of `ℝ³` is invariant under left translations, and the dilation by `t`
multiplies it by `t⁴`. So the ball of radius `r` has the measure `c r⁴`, and the Hausdorff dimension
of the Heisenberg group is `4`, while the topological dimension is `3`.

* `hausdorffMeasure_closedBall_ne_top_of_measure`, `smul_le_hausdorffMeasure_of_measure`: the
  Hausdorff measure of a metric space with a measure for which the balls of radius `r` have the
  measure `c r^d`.
* `lebesgue_closedBall`: the measure of the balls.
* `hausdorffMeasure_closedBall_ne_zero`, `hausdorffMeasure_closedBall_ne_top`: the `4`-dimensional
  Hausdorff measure of a ball is positive and finite.
* `dimH_eq_four`: a set with an interior point has the dimension `4`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Set MeasureTheory Measure Metric Filter Complex
open scoped Real ENNReal NNReal ComplexConjugate Topology

namespace TopComb.HeisenbergGroup

section General

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {c : ℝ≥0∞}
  {d : ℕ}

/-- If the balls of radius `r` have at most the measure `c r^d`, then `μ` is at most `c` times the
Hausdorff measure of dimension `d`. -/
theorem smul_le_hausdorffMeasure_of_measure (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : ∀ x r, 0 ≤ r → μ (closedBall x r) ≤ c * ENNReal.ofReal r ^ d) :
    c⁻¹ • μ ≤ μH[d] := by
  refine le_hausdorffMeasure _ _ 1 one_pos fun s hs => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hfin : ediam s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
  have h1 : s ⊆ closedBall x (diam s) := fun y hy =>
    dist_le_diam_of_mem' hfin hy hx
  have h2 := (measure_mono h1).trans (h x (diam s) diam_nonneg)
  rw [diam, ENNReal.ofReal_toReal hfin] at h2
  rw [smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
  calc c⁻¹ * μ s ≤ c⁻¹ * (c * ediam s ^ d) := by gcongr
    _ = ediam s ^ d := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]

/-- If the balls of radius `r` have the measure `c r^d` with `0 < c < ∞`, then the Hausdorff measure
of dimension `d` of a ball is finite. -/
theorem hausdorffMeasure_closedBall_ne_top_of_measure (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : ∀ x r, 0 ≤ r → μ (closedBall x r) = c * ENNReal.ofReal r ^ d) (x : X) (R : ℝ) :
    μH[d] (closedBall x R) ≠ ∞ := by
  wlog hR : 0 ≤ R generalizing R
  · refine ne_top_of_le_ne_top (this 0 le_rfl) (measure_mono (closedBall_subset_closedBall ?_))
    linarith
  -- The radii of the coverings.
  set ε : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1) with hε
  have hε0 (n : ℕ) : 0 < (ε n : ℝ) := NNReal.coe_pos.2 (by simp only [hε]; positivity)
  have hε1 (n : ℕ) : (ε n : ℝ) ≤ 1 := by
    rw [← NNReal.coe_one, NNReal.coe_le_coe, hε]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (by positivity))
  have hthick (n : ℕ) : μ (cthickening (ε n / 2) (closedBall x R)) ≤
      c * ENNReal.ofReal (R + 1) ^ d := by
    rw [← h x (R + 1) (by linarith)]
    refine measure_mono fun y hy => ?_
    have h1 := (cthickening_subset_iUnion_closedBall_of_lt (closedBall x R)
      (δ' := 1) one_pos (by linarith [hε1 n]) hy)
    obtain ⟨z, hz, hy'⟩ := mem_iUnion₂.1 h1
    rw [mem_closedBall] at *
    linarith [dist_triangle y z x]
  have hcover (n : ℕ) : ∃ C : Finset X, closedBall x R ⊆ ⋃ y : C, closedBall (y : X) (ε n) ∧
      C.card * (c * ENNReal.ofReal (ε n / 2) ^ d) ≤ c * ENNReal.ofReal (R + 1) ^ d := by
    obtain ⟨C, -, h1, -, h2⟩ := TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
      (μ := μ) (ε := ε n) (A := closedBall x R) (m := c * ENNReal.ofReal (ε n / 2) ^ d)
      (fun y _ => (h y _ (by have := hε0 n; positivity)).ge)
      (mul_ne_zero hc (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by have := hε0 n; positivity)).ne'))
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hc' (by simp)) (hthick n))
    refine ⟨C, ?_, h2.trans (hthick n)⟩
    exact h1.subset_iUnion_closedBall.trans_eq (biUnion_eq_iUnion _ _)
  choose C hC1 hC2 using hcover
  have hlim : Tendsto (fun n => 2 * (ε n : ℝ≥0∞)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (ε n : ℝ≥0∞)) atTop (𝓝 0) :=
      ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    simpa using ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofNat_ne_top)
  have hdiam (n : ℕ) (y : X) : ediam (closedBall y (ε n)) ≤ 2 * (ε n : ℝ≥0∞) := by
    rw [← closedEBall_coe]
    exact ediam_closedEBall_le
  have h3 := hausdorffMeasure_le_liminf_sum (d : ℝ) (closedBall x R) (l := atTop)
    (fun n => 2 * (ε n : ℝ≥0∞)) hlim (fun n (y : C n) => closedBall (y : X) (ε n))
    (.of_forall fun n y => hdiam n y) (.of_forall hC1)
  refine ne_top_of_le_ne_top (b := 4 ^ d * ENNReal.ofReal (R + 1) ^ d) (by finiteness)
    (h3.trans ((liminf_le_liminf (.of_forall fun n => ?_)).trans_eq (liminf_const _)))
  calc ∑ y : C n, ediam (closedBall (y : X) (ε n)) ^ (d : ℝ)
      ≤ ∑ _y : C n, (2 * (ε n : ℝ≥0∞)) ^ d := Finset.sum_le_sum fun y _ => by
        rw [ENNReal.rpow_natCast]
        gcongr
        exact hdiam n y
    _ = (C n).card * (2 * (ε n : ℝ≥0∞)) ^ d := by simp
    _ = 4 ^ d * ((C n).card * ENNReal.ofReal (ε n / 2) ^ d) := by
        have h4 : 2 * (ε n : ℝ≥0∞) = 4 * ENNReal.ofReal (ε n / 2) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [h4, mul_pow]
        ring
    _ ≤ 4 ^ d * ENNReal.ofReal (R + 1) ^ d := by
        gcongr
        refine (ENNReal.mul_le_mul_iff_right hc hc').1 (le_of_eq_of_le ?_ (hC2 n))
        ring

end General

namespace Heis

/-! ### The Lebesgue measure -/

noncomputable instance : MeasurableSpace Heis := borel Heis

instance : BorelSpace Heis := ⟨rfl⟩

local instance isAddHaarMeasure_volume : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure

/-- **The Lebesgue measure** of the group: the Lebesgue measure of `ℂ × ℝ` in the coordinates
`(w, h)`. -/
noncomputable def lebesgue : Measure Heis :=
  (volume : Measure (ℂ × ℝ)).map planarHomeomorph.symm

theorem measurePreserving_planarHomeomorph :
    MeasurePreserving planarHomeomorph lebesgue volume := by
  refine ⟨planarHomeomorph.continuous.measurable, ?_⟩
  rw [lebesgue, Measure.map_map planarHomeomorph.continuous.measurable
    planarHomeomorph.symm.continuous.measurable, planarHomeomorph.self_comp_symm, Measure.map_id]

theorem lebesgue_apply (s : Set Heis) : lebesgue s = volume (planarHomeomorph '' s) := by
  refine (planarHomeomorph.symm.toMeasurableEquiv.map_apply (μ := volume) s).trans ?_
  congr 1
  exact (planarHomeomorph.toEquiv.image_eq_preimage_symm s).symm

/-- Left translations preserve the Lebesgue measure. -/
theorem measurePreserving_mul_left (p : Heis) : MeasurePreserving (p * ·) lebesgue lebesgue := by
  have h1 : MeasurePreserving (fun q : ℂ × ℝ => (planar p + q.1,
      (height p + (conj (planar p) * q.1).im / 2) + q.2)) volume volume := by
    refine (measurePreserving_add_left volume (planar p)).skew_product
      (g := fun w t => (height p + (conj (planar p) * w).im / 2) + t) (by fun_prop) ?_
    exact .of_forall fun w => map_add_left_eq_self volume _
  have h2 : MeasurePreserving planarHomeomorph.symm volume lebesgue :=
    ⟨planarHomeomorph.symm.continuous.measurable, rfl⟩
  have h3 := (h2.comp h1).comp measurePreserving_planarHomeomorph
  convert h3 using 1
  ext q : 1
  ext1
  · simp
  · simp [height_mul]
    ring

/-- The dilation by `t` multiplies the Lebesgue measure by `t⁴`. -/
theorem lebesgue_image_dilation (t : ℝ) (s : Set Heis) :
    lebesgue (dilation t '' s) = ENNReal.ofReal (t ^ 4) * lebesgue s := by
  set f : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ :=
    (t • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).prodMap ((t ^ 2) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) with hf
  have h1 : planarHomeomorph '' (dilation t '' s) = f '' (planarHomeomorph '' s) := by
    rw [image_image, image_image]
    refine image_congr fun p _ => ?_
    simp [hf]
  have h2 : LinearMap.det f = t ^ 4 := by
    rw [hf, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul]
    simp [Complex.finrank_real_complex]
    ring
  rw [lebesgue_apply, h1, addHaar_image_linearMap, h2, lebesgue_apply,
    abs_of_nonneg (by positivity)]

/-- The closed ball about `1` is the image of the unit ball under a dilation. -/
theorem image_dilation_closedBall {t : ℝ} (ht : 0 < t) (r : ℝ) :
    dilation t '' closedBall 1 r = closedBall 1 (t * r) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_closedBall, dist_comm] at *
    rw [dist_one_dilation, abs_of_pos ht]
    gcongr
  · intro hp
    refine ⟨dilation t⁻¹ p, ?_, by rw [dilation_dilation, mul_inv_cancel₀ ht.ne', dilation_one]⟩
    rw [mem_closedBall, dist_comm] at *
    rw [dist_one_dilation, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]
    exact hp

/-- **The measure of a ball** of radius `r` is `r⁴` times the measure of the unit ball. -/
theorem lebesgue_closedBall (p : Heis) {r : ℝ} (hr : 0 ≤ r) :
    lebesgue (closedBall p r) = lebesgue (closedBall 1 1) * ENNReal.ofReal r ^ 4 := by
  have h1 : lebesgue (closedBall p r) = lebesgue (closedBall 1 r) := by
    rw [← (measurePreserving_mul_left p).measure_preimage
      isClosed_closedBall.measurableSet.nullMeasurableSet]
    congr 1
    ext q
    rw [mem_preimage, mem_closedBall, mem_closedBall]
    nth_rw 2 [← mul_one p]
    rw [dist_mul_left]
  rw [h1]
  rcases hr.eq_or_lt with rfl | hr
  · rw [closedBall_zero, lebesgue_apply, image_singleton, measure_singleton]
    simp
  · rw [← mul_one r, ← image_dilation_closedBall hr, lebesgue_image_dilation, mul_one,
      ENNReal.ofReal_pow hr.le, mul_comm]

theorem lebesgue_closedBall_ne_zero : lebesgue (closedBall 1 1) ≠ 0 := by
  have h : (planarHomeomorph.symm ⁻¹' ball (1 : Heis) 1).Nonempty := ⟨planarHomeomorph 1, by
    rw [mem_preimage, planarHomeomorph.symm_apply_apply]
    exact mem_ball_self one_pos⟩
  have h1 := (isOpen_ball.preimage planarHomeomorph.symm.continuous).measure_pos volume h
  refine (h1.trans_le ?_).ne'
  rw [lebesgue_apply]
  refine measure_mono fun x hx => ?_
  exact ⟨planarHomeomorph.symm x, ball_subset_closedBall hx, planarHomeomorph.apply_symm_apply x⟩

theorem lebesgue_closedBall_ne_top : lebesgue (closedBall 1 1) ≠ ∞ := by
  rw [lebesgue_apply]
  exact ((isCompact_closedBall _ _).image planarHomeomorph.continuous).measure_lt_top.ne

/-! ### The Hausdorff measure and the dimension -/

/-- **The `4`-dimensional Hausdorff measure of a ball is finite.** -/
theorem hausdorffMeasure_closedBall_ne_top (p : Heis) (r : ℝ) : μH[4] (closedBall p r) ≠ ∞ :=
  hausdorffMeasure_closedBall_ne_top_of_measure (d := 4) lebesgue_closedBall_ne_zero
    lebesgue_closedBall_ne_top (fun p _ hr => lebesgue_closedBall p hr) p r

/-- **The `4`-dimensional Hausdorff measure of a ball is positive.** -/
theorem hausdorffMeasure_closedBall_ne_zero (p : Heis) {r : ℝ} (hr : 0 < r) :
    μH[4] (closedBall p r) ≠ 0 := by
  have h1 : (lebesgue (closedBall 1 1))⁻¹ • lebesgue ≤ μH[(4 : ℕ)] :=
    smul_le_hausdorffMeasure_of_measure lebesgue_closedBall_ne_zero lebesgue_closedBall_ne_top
      fun p _ hr => (lebesgue_closedBall p hr).le
  have h2 := h1 (closedBall p r)
  intro h3
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, h3, smul_apply, smul_eq_mul,
    lebesgue_closedBall p hr.le, ← mul_assoc,
    ENNReal.inv_mul_cancel lebesgue_closedBall_ne_zero lebesgue_closedBall_ne_top, one_mul] at h2
  exact (pow_ne_zero 4 (ENNReal.ofReal_pos.2 hr).ne') (le_zero_iff.1 h2)

/-- The dimension of a ball is `4`. -/
theorem dimH_closedBall (p : Heis) {r : ℝ} (hr : 0 < r) : dimH (closedBall p r) = 4 := by
  have h := dimH_of_hausdorffMeasure_ne_zero_ne_top (d := 4) (s := closedBall p r)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
  exact h (hausdorffMeasure_closedBall_ne_zero p hr) (hausdorffMeasure_closedBall_ne_top p r)

/-- **The Hausdorff dimension of the Heisenberg group is `4`.** -/
theorem dimH_univ : dimH (univ : Set Heis) = 4 := by
  refine le_antisymm ?_ ((dimH_closedBall 1 one_pos).symm.le.trans (dimH_mono (subset_univ _)))
  rw [← iUnion_closedBall_nat (1 : Heis), dimH_iUnion]
  refine iSup_le fun n => ?_
  exact (dimH_mono (closedBall_subset_closedBall (by linarith : (n : ℝ) ≤ n + 1))).trans
    (dimH_closedBall 1 (by positivity)).le

/-- **A set with an interior point has the Hausdorff dimension `4`**; in particular a nonempty open
set has. -/
theorem dimH_eq_four {s : Set Heis} (hs : (interior s).Nonempty) : dimH s = 4 := by
  refine le_antisymm ((dimH_mono (subset_univ s)).trans dimH_univ.le) ?_
  obtain ⟨p, hp⟩ := hs
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  exact (dimH_closedBall p hr).symm.le.trans (dimH_mono h)

end Heis

end TopComb.HeisenbergGroup

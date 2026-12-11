module

public import TopComb.SphericalCodes.ConeVolume

@[expose] public section
noncomputable section
open MeasureTheory Set Metric TopComb.Examples NormedSpace
namespace TopologicalFLM.Rips
open TopComb TopComb.Rips

open scoped RealInnerProductSpace ENNReal
variable {d : ℕ} {t : ℝ}
theorem inner_gt (x y : S d) (ht : t ≤ Real.pi) (he : sep x y < t) : Real.cos t < |⟪x.val,y.val⟫| := by
  have key (z : S d) (h : θ x z < t) := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ x z)
    (InnerProductGeometry.angle_nonneg _ _) ht h
  rcases min_lt_iff.mp he with h|h
  · exact (cosθ x y ▸ key y h).trans_le (le_abs_self _)
  have hh := key (-y) h
  rw [cosθ] at hh
  change Real.cos t < ⟪x.val,-y.val⟫ at hh
  rw [inner_neg_right] at hh
  exact hh.trans_le (neg_le_abs _)

theorem in_cone (x : S d) (v : E d) (h : ‖v‖ ≤ 1) (ht : 0 < t) (ht' : t ≤ Real.pi/2)
    (he : Real.cos t * ‖v‖ < |⟪x.val,v⟫|) : chart x v ∈ doubleCone d (Real.cos t / Real.sin t) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
  let z := chart x v
  have hn : ‖z.1‖^2 + z.2^2 = ‖v‖^2 := chart_sq x v
  refine ⟨show ‖z.1‖^2+z.2^2 ≤ 1 by nlinarith [norm_nonneg v],?_⟩
  rw [← chart_axis] at he
  change Real.cos t*‖v‖ < |z.2| at he
  change Real.cos t / Real.sin t * ‖z.1‖ < |z.2|
  rw [div_mul_eq_mul_div,div_lt_iff₀ hs]
  have hsq := (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mpr he
  rw [mul_pow,← hn,sq_abs] at hsq
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_abs,Real.sin_sq]
  linarith

/-- The projective covering estimate from the final paragraph, at any
open angular radius at most π/2. -/
theorem covering_sine (d : ℕ) (ht : 0 < t) (ht' : t ≤ Real.pi/2) :
    (Real.sin t)⁻¹^d ≤ (covering d t : ℝ) := by
  classical
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  let a := Real.cos t / Real.sin t
  let b := (Real.sin t)⁻¹
  have ha : 0 ≤ a := div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith,ht'⟩) hs.le
  have hb : 0 < b := inv_pos.mpr hs
  have he : b^2 = 1+a^2 := by unfold b a; field_simp; nlinarith [Real.sin_sq_add_cos_sq t]
  obtain ⟨T,hT,ct⟩ := covering_attained d ht
  let B := closedBall (0 : E d) 1
  let D (z : ↥T) := chart (rep z.val) ⁻¹' doubleCone d a
  have cov : B ⊆ {0} ∪ ⋃ z, D z := by
    intro v hv
    by_cases hz : v = 0
    · exact .inl hz
    let y : S d := ⟨normalize v,by simpa using norm_normalize hz⟩
    obtain ⟨z,hz',h⟩ := hT (projection d y)
    let x := rep z
    have hh : sep y x < t := by simpa only [← pdist_proj,rep_proj,x] using h
    have hl := inner_gt y x (by linarith [Real.pi_pos]) hh
    rw [real_inner_comm] at hl
    change Real.cos t < |⟪x.val,‖v‖⁻¹ • v⟫| at hl
    rw [real_inner_smul_right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹)] at hl
    have hp := norm_pos_iff.mpr hz
    right; exact mem_iUnion.mpr ⟨⟨z,hz'⟩,in_cone x v (mem_closedBall_zero_iff.mp hv) ht ht'
      ((lt_div_iff₀ hp).mp (by simpa [div_eq_inv_mul] using hl))⟩
  have bound (z : ↥T) : volume (D z) ≤ ENNReal.ofReal (b^d)⁻¹ * volume B := by
    let x := rep z.val
    have eq : volume B = volume (round d) := by
      rw [← (chart_mp x).measure_preimage measurable_round.nullMeasurableSet,chart_round]
    change volume (chart x ⁻¹' _) ≤ _
    rw [(chart_mp x).measure_preimage (measurable_cone _).nullMeasurableSet,eq]
    exact cone_volume a b ha hb he
  have hh : volume B ≤ (T.card : ℝ≥0∞) * (ENNReal.ofReal (b^d)⁻¹ * volume B) := by
    calc
      _ ≤ volume ({0} ∪ ⋃ z, D z) := measure_mono cov
      _ ≤ volume (⋃ z, D z) := by simpa using (measure_union_le (μ := volume) {0} (⋃ z, D z))
      _ ≤ ∑ z, volume (D z) := measure_iUnion_fintype_le _ _
      _ ≤ _ := by simpa using Finset.sum_le_sum (s := Finset.univ) (fun z _ => bound z)
  have hp : 0 < volume B := measure_closedBall_pos _ _ zero_lt_one
  have hf : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hu : (1 : ℝ≥0∞) ≤ T.card * ENNReal.ofReal (b^d)⁻¹ := by
    apply (ENNReal.mul_le_mul_iff_left hp.ne' hf).mp
    simpa [mul_assoc] using hh
  have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hu
  simp only [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (b^d)⁻¹ by positivity),← div_eq_mul_inv,ct] at hh'
  exact (one_le_div (by positivity)).mp hh'

theorem covering_exponential (d : ℕ) {r : ℝ} (hr : Real.pi/2 ≤ r) (hr' : r < Real.pi) :
    (2 : ℝ)^((d : ℝ)/2) ≤ (covering d ((Real.pi-r)/2) : ℝ) := by
  let t := (Real.pi-r)/2
  have ht : 0 < t := by unfold t; linarith
  have ht' : t ≤ Real.pi/4 := by unfold t; linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hh := Real.sin_le_sin_of_le_of_le_pi_div_two (x := t) (y := Real.pi/4) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) ht'
  rw [Real.sin_pi_div_four] at hh
  have hp : Real.sqrt 2 ≤ (Real.sin t)⁻¹ := by
    rw [← one_div,le_div_iff₀ hs]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg 2)]
  rw [show (d : ℝ)/2 = (1/2 : ℝ)*d by ring,Real.rpow_mul_natCast (by norm_num),← Real.sqrt_eq_rpow]
  exact (pow_le_pow_left₀ (by positivity) hp d).trans (covering_sine d ht (by linarith [Real.pi_pos]))
end TopologicalFLM.Rips

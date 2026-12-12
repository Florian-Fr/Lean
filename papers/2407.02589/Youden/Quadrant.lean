module

public import Youden.Defs
public import TopComb.Gaussian.Quadrant

@[expose] public section

/-! # The probability that two specified samples exceed the mean -/

noncomputable section

namespace Youden

open MeasureTheory ProbabilityTheory Set WithLp
open TopComb.Gaussian

private def contrast {n : ℕ} (i : Fin n) : Pt n :=
  EuclideanSpace.single i 1 - (n : ℝ)⁻¹ • (toLp 2 fun _ => (1 : ℝ))

private theorem contrast_coord {n : ℕ} (i j : Fin n) :
    contrast i j = (if j = i then 1 else 0) - (n : ℝ)⁻¹ := by
  simp [contrast, EuclideanSpace.single, PiLp.single_apply]

private theorem inner_contrast {n : ℕ} (i : Fin n) (y : Pt n) :
    inner ℝ (contrast i) y = y i - (∑ l, y l)/(n : ℝ) := by
  rw [contrast, inner_sub_left, EuclideanSpace.inner_single_left, real_inner_smul_left]
  simp [PiLp.inner_apply, div_eq_inv_mul]

private theorem gram_contrast {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    inner ℝ (contrast i) (contrast j) = (if i = j then 1 else 0) - (n : ℝ)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ l, contrast j l = 0 := by
    simp [contrast_coord, Finset.sum_sub_distrib, hn']
  rw [inner_contrast, hsum, zero_div, sub_zero, contrast_coord]

/-- Two centered observations have correlation `-1 / (n-1)`. Sheppard's formula
therefore gives their joint probability of being strictly above the mean. -/
theorem above_pair_probability {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    (gaussSamples n).real {z | i ∈ above z ∧ j ∈ above z} =
      1/4 - Real.arcsin (1 / ((n : ℝ)-1)) / (2*Real.pi) := by
  have npos : 0 < n := by omega
  have nbig : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have nreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr npos.ne'
  let r := ‖contrast i‖
  have normSq (l : Fin n) : ‖contrast l‖^2 = ((n : ℝ)-1)/n := by
    calc
      _ = inner ℝ (contrast l) (contrast l) := (real_inner_self_eq_norm_sq _).symm
      _ = 1 - (n : ℝ)⁻¹ := by simpa using gram_contrast npos l l
      _ = _ := by field_simp
  have rsq : r*r = ((n : ℝ)-1)/n := by simpa only [←sq] using normSq i
  have rp : 0 < r := by
    have h : 0 < ((n : ℝ)-1)/n := div_pos (sub_pos.mpr nbig) (by positivity)
    nlinarith [norm_nonneg (contrast i)]
  have rj : ‖contrast j‖ = r := by
    nlinarith [normSq j, normSq i, norm_nonneg (contrast i), norm_nonneg (contrast j)]
  let u := r⁻¹ • contrast i
  let v := r⁻¹ • contrast j
  have unit (l : Fin n) (hl : ‖contrast l‖ = r) : ‖r⁻¹ • contrast l‖=1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rp), hl, inv_mul_cancel₀ rp.ne']
  have angle : inner ℝ u v = -(1 / ((n : ℝ)-1)) := by
    change inner ℝ (r⁻¹ • contrast i) (r⁻¹ • contrast j) = _
    rw [real_inner_smul_left, real_inner_smul_right, gram_contrast npos, ite_eq_right hij]
    calc
      _ = (r*r)⁻¹ * (-(n : ℝ)⁻¹) := by simp [mul_assoc]
      _ = _ := by rw [rsq]; field_simp [(sub_pos.mpr nbig).ne']
  let Q := {y : Pt n | 0 < inner ℝ u y ∧ 0 < inner ℝ v y}
  have me : MeasurableSet Q := by
    unfold Q
    rw [Set.ofPred_and]
    exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet.inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have src : {z : Fin n → ℝ | i ∈ above z ∧ j ∈ above z} = (toLp 2) ⁻¹' Q := by
    ext z
    change (i ∈ above z ∧ j ∈ above z) ↔ 0 < inner ℝ (r⁻¹ • contrast i) (toLp 2 z) ∧ 0 < inner ℝ (r⁻¹ • contrast j) (toLp 2 z)
    simp only [above, Finset.mem_filter, Finset.mem_univ, true_and, real_inner_smul_left,
      mul_pos_iff_of_pos_left (inv_pos.mpr rp), inner_contrast, sub_pos]
  have law : (gaussSamples n).map (toLp 2) = stdGaussian (Pt n) := map_pi_eq_stdGaussian
  rw [src, ← map_measureReal_apply (PiLp.continuous_toLp 2 _).measurable me, law]
  change (stdGaussian (Pt n)).real {y | 0 < inner ℝ u y ∧ 0 < inner ℝ v y} = _
  rw [measureReal_stdGaussian_quadrant (unit i rfl) (unit j rj), angle, Real.arcsin_neg]
  ring

end Youden

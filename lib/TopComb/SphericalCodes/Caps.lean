module

public import TopComb.SphericalCodes.FixedAngle
public import TopComb.Rips.Angular
public import TopComb.SphericalCodes.ConeVolume
public import TopComb.SphericalCodes.Covering

@[expose] public section

/-!
# Spherical caps and codes

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SphericalCapCode.lean`.
-/

noncomputable section
namespace TopComb.Rips
open MeasureTheory Set Metric Finset Real
open scoped RealInnerProductSpace ENNReal
variable {d : ℕ}

/-- A spherical code in a cap above height `h` has bounded cardinality when its off-diagonal
inner products are bounded by a number strictly below `h²`. -/
theorem cap_card (T : Finset (S d)) {c h : ℝ} (hc : c ≤ 1) (hh : 0 < h) (hsep : c < h^2)
    (hs : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ⟪x.val,y.val⟫ ≤ c)
    (v : E d) (hv : ‖v‖ ≤ 1) (ht : ∀ x ∈ T, h ≤ ⟪x.val,v⟫) :
    (T.card : ℝ) ≤ (1-c)/(h^2-c) := by
  classical
  let u := ∑ x ∈ T, x.val
  let m := (T.card : ℝ)
  have hl : m*h ≤ ‖u‖ := calc
    _ = ∑ _x ∈ T, h := by simp [m]
    _ ≤ ∑ x ∈ T, ⟪x.val,v⟫ := Finset.sum_le_sum ht
    _ = ⟪u,v⟫ := (sum_inner ..).symm
    _ ≤ ‖u‖*‖v‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ := by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg u)
  have row (x : S d) (hx : x ∈ T) : ∑ y ∈ T, ⟪x.val,y.val⟫ ≤ m*c + (1-c) := calc
    _ ≤ ∑ y ∈ T, (c + if x=y then 1-c else 0) := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases he : x=y
      · subst y; simp
      · simpa [he] using hs x hx y hy he
    _ = _ := by simp [Finset.sum_add_distrib,hx,m]
  have hu : ‖u‖^2 ≤ m*(m*c+(1-c)) := calc
    _ = ∑ x ∈ T, ∑ y ∈ T, ⟪x.val,y.val⟫ := by
      rw [← real_inner_self_eq_norm_sq u]; simp only [u,sum_inner,inner_sum]; exact Finset.sum_comm
    _ ≤ ∑ _x ∈ T, (m*c+(1-c)) := Finset.sum_le_sum row
    _ = _ := by simp [m]; ring
  by_cases hm : m = 0
  · change m ≤ _
    rw [hm]; exact div_nonneg (sub_nonneg.mpr hc) (sub_pos.mpr hsep).le
  have hpos : 0 < m := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hm)
  apply (le_div_iff₀ (sub_pos.mpr hsep)).mpr
  change m*(h^2-c) ≤ _
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith only [hu, pow_le_pow_left₀ (mul_nonneg hpos.le hh.le) hl 2]

/-- The part of the closed unit ball above height `h` in direction `x`. -/
def solidCap (x : S d) (h : ℝ) : Set (E d) := closedBall 0 1 ∩ {v | h ≤ ⟪x.val,v⟫}

theorem measurable_solidCap (x : S d) (h : ℝ) : MeasurableSet (solidCap x h) :=
  measurableSet_closedBall.inter (measurableSet_le measurable_const (by fun_prop))

private theorem sum_cap_measure (T : Finset (S d)) {c h : ℝ} (hc : c ≤ 1) (hh : 0 < h) (hsep : c < h^2)
    (hs : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ⟪x.val,y.val⟫ ≤ c) :
    ∑ x ∈ T, volume (solidCap x h) ≤ ENNReal.ofReal ((1-c)/(h^2-c)) * volume (closedBall (0 : E d) 1) := by
  classical
  let B := closedBall (0 : E d) 1
  let C := (1-c)/(h^2-c)
  let f (x : S d) := (solidCap x h).indicator (1 : E d → ℝ≥0∞)
  have hf (x : S d) : Measurable (f x) := measurable_const.indicator (measurable_solidCap x h)
  have hcount (v : E d) : ∑ x ∈ T, f x v ≤ B.indicator (fun _ => ENNReal.ofReal C) v := by
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv]
      let A := T.filter fun x => h ≤ ⟪x.val,v⟫
      have hA := cap_card A hc hh hsep (fun x hx y hy => hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        v (mem_closedBall_zero_iff.mp hv) (fun x hx => (mem_filter.mp hx).2)
      have eq : ∑ x ∈ T, f x v = (A.card : ℝ≥0∞) := by
        simp [A,f,solidCap,show v ∈ closedBall 0 1 from hv,Set.indicator_apply,Finset.sum_boole]
      rw [eq]
      exact_mod_cast (ENNReal.ofReal_le_ofReal hA)
    · simp [f,solidCap,show v ∉ closedBall 0 1 from hv,hv]
  calc
    _ = ∑ x ∈ T, ∫⁻ v, f x v := Finset.sum_congr rfl fun x _ => (lintegral_indicator_one (measurable_solidCap x h)).symm
    _ = ∫⁻ v, ∑ x ∈ T, f x v := (lintegral_finsetSum T fun x _ => hf x).symm
    _ ≤ ∫⁻ v, B.indicator (fun _ => ENNReal.ofReal C) v := lintegral_mono hcount
    _ = _ := lintegral_indicator_const measurableSet_closedBall _

/-- The volume of a cylinder contained in a solid cap, relative to a cylinder enclosing the
unit ball. Their transverse sections scale in dimension `d`. -/
theorem cylinder_ratio (x : S d) {a h k : ℝ} (ha : 0 < a) (hh : 0 < h) (hhk : h < k)
    (hr : a^2+k^2 ≤ 1) :
    (k-h)*a^d*volume.real (closedBall (0 : E d) 1) ≤ 2*volume.real (solidCap x h) := by
  let U (r : ℝ) := closedBall (0 : Y d) r
  let C := U a ×ˢ Icc h k
  let D := U 1 ×ˢ Icc (-1 : ℝ) 1
  have hC : MeasurableSet C := measurableSet_closedBall.prod measurableSet_Icc
  have hD : MeasurableSet D := measurableSet_closedBall.prod measurableSet_Icc
  have subC : chart x ⁻¹' C ⊆ solidCap x h := by
    intro v hv
    obtain ⟨hw,ht,hk⟩ := hv
    have hn := mem_closedBall_zero_iff.mp hw
    refine ⟨mem_closedBall_zero_iff.mpr ?_,by change h ≤ ⟪x.val,v⟫; rwa [← chart_axis]⟩
    nlinarith [chart_sq x v, sq_le_sq₀ (norm_nonneg _) ha.le |>.mpr hn,
      sq_le_sq₀ (hh.le.trans ht) (hh.le.trans hhk.le) |>.mpr hk, norm_nonneg v]
  have subD : closedBall (0 : E d) 1 ⊆ chart x ⁻¹' D := by
    intro v hv
    have hn := mem_closedBall_zero_iff.mp hv
    have hs := chart_sq x v
    have h := sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr hn
    exact ⟨mem_closedBall_zero_iff.mpr (by nlinarith [sq_nonneg (chart x v).2,norm_nonneg (chart x v).1]),
      by nlinarith [sq_nonneg ‖(chart x v).1‖],by nlinarith [sq_nonneg ‖(chart x v).1‖]⟩
  have hmeas (r l u : ℝ) (hr : 0 ≤ r) (hl : l ≤ u) :
      volume.real (U r ×ˢ Icc l u) = r^d * volume.real (U 1) * (u-l) := by
    simp only [Measure.real,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hl)]
    rw [show volume (U r) = ENNReal.ofReal (r^d) * volume (U 1) by
      simpa [U] using
        (Measure.addHaar_closedBall' (volume : Measure (Y d)) (0 : Y d) hr)]
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)]
  have volC := measure_mono subC (μ := volume)
  have volD := measure_mono subD (μ := volume)
  rw [(chart_mp x).measure_preimage hC.nullMeasurableSet] at volC
  rw [(chart_mp x).measure_preimage hD.nullMeasurableSet] at volD
  have hc := ENNReal.toReal_mono (measure_ne_top_of_subset (show solidCap x h ⊆ closedBall 0 1 from inter_subset_left) measure_closedBall_lt_top.ne) volC
  have hd := ENNReal.toReal_mono ((isCompact_closedBall (0 : Y d) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).measure_lt_top.ne volD
  change volume.real C ≤ _ at hc
  change _ ≤ volume.real D at hd
  rw [show volume.real C = _ from hmeas a h k ha.le hhk.le] at hc
  rw [show volume.real D = _ from hmeas 1 (-1) 1 zero_le_one (by norm_num)] at hd
  norm_num at hd
  calc _ ≤ (k-h)*a^d*(volume.real (U 1)*2) := mul_le_mul_of_nonneg_left hd (by positivity)
       _ = 2*(a^d*volume.real (U 1)*(k-h)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

/-- Finite-dimensional spherical cap bound with no asymptotic input. -/
theorem cap_code_bound (T : Finset (S d)) {c h k a : ℝ} (hc : c ≤ 1) (hh : 0 < h) (hs : c < h^2)
    (hhk : h < k) (ha : 0 < a) (hr : a^2+k^2 ≤ 1)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ⟪x.val,y.val⟫ ≤ c) :
    (T.card : ℝ) * a^d ≤ 2*((1-c)/(h^2-c))/(k-h) := by
  let B := closedBall (0 : E d) 1
  have H := sum_cap_measure T hc hh hs hT
  have hf (x : S d) : volume (solidCap x h) ≠ ⊤ := measure_ne_top_of_subset
    (show solidCap x h ⊆ closedBall 0 1 from inter_subset_left) measure_closedBall_lt_top.ne
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) H
  rw [ENNReal.toReal_sum (fun x _ => hf x),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hc) (sub_pos.mpr hs).le)] at hu
  have hv : 0 < volume.real B := ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  apply (le_div_iff₀ (sub_pos.mpr hhk)).mpr
  apply (mul_le_mul_iff_left₀ hv).mp
  calc
    _ = ∑ _x ∈ T, (k-h)*a^d*volume.real B := by simp; ring
    _ ≤ ∑ x ∈ T, 2*volume.real (solidCap x h) := Finset.sum_le_sum fun x _ => cylinder_ratio x ha hh hhk hr
    _ = 2 * ∑ x ∈ T, volume.real (solidCap x h) := (Finset.mul_sum ..).symm
    _ ≤ _ := by change ∑ x ∈ T, volume.real (solidCap x h) ≤ _ * volume.real B at hu; linarith

end TopComb.Rips

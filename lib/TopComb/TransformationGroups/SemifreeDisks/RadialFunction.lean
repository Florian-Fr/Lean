module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Functions on a disk that increase radially

Let `f` be a smooth function near the closed unit ball of a Euclidean space with `f < 1` on the open
ball and `f = 1` on the sphere, whose radial derivative is positive on the sphere. There is a smooth
function `h` with positive radial derivative away from the centre that is `‖y‖²` near the centre and
`1 + c (f - 1)` near the sphere for a constant `c > 0` (`exists_radial_function`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

namespace TopComb.SemifreeDisks

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The radial derivative as a derivative along a ray. -/
theorem hasDerivAt_ray {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : U → F} {y : U}
    (hf : DifferentiableAt ℝ f y) : HasDerivAt (fun s : ℝ ↦ f (s • y)) (fderiv ℝ f y y) 1 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have h2 : HasFDerivAt f (fderiv ℝ f y) ((1 : ℝ) • y) := by
    rw [one_smul]
    exact hf.hasFDerivAt
  exact h2.comp_hasDerivAt (1 : ℝ) h1

/-- A function with positive radial derivative increases along the rays. -/
theorem lt_of_radial_pos {f : U → ℝ} (hf : ∀ y ∈ closedBall (0 : U) 1, DifferentiableAt ℝ f y)
    (hpos : ∀ y ∈ closedBall (0 : U) 1, y ≠ 0 → 0 < fderiv ℝ f y y) {y : U}
    (hy : y ∈ closedBall (0 : U) 1) (hy0 : y ≠ 0) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    f (s • y) < f y := by
  have hmem {t : ℝ} (ht : t ∈ Icc s 1) : t • y ∈ closedBall (0 : U) 1 := by
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (hs.le.trans ht.1)]
    exact (mul_le_mul ht.2 hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hd {t : ℝ} (ht : t ∈ Icc s 1) :
      HasDerivAt (fun t : ℝ ↦ f (t • y)) (fderiv ℝ f (t • y) y) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    exact (hf _ (hmem ht)).hasFDerivAt.comp_hasDerivAt t h1
  have hmono : StrictMonoOn (fun t : ℝ ↦ f (t • y)) (Icc s 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s 1)
      (fun t ht ↦ (hd ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc s 1 := ⟨ht.1.le, ht.2.le⟩
    have ht0 : 0 < t := hs.trans ht.1
    rw [(hd ht').deriv]
    have h1 := hpos _ (hmem ht') (smul_ne_zero ht0.ne' hy0)
    rw [map_smul, smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_left ht0).1 h1
  simpa using hmono (left_mem_Icc.2 hs1.le) (right_mem_Icc.2 hs1.le) hs1

/-- If a function on the closed unit ball attains its maximum at a point of the sphere where its
derivative is not zero, the radial derivative at this point is positive. -/
theorem radial_pos_of_max {f : U → ℝ} {y : U} (hf : DifferentiableAt ℝ f y) (hy1 : ‖y‖ = 1)
    (hmax : ∀ z ∈ closedBall (0 : U) 1, f z ≤ f y) (hw : ∃ w, 0 < fderiv ℝ f y w) :
    0 < fderiv ℝ f y y := by
  obtain ⟨w₀, hw₀⟩ := hw
  let A := fderiv ℝ f y
  have hA : HasFDerivAt f A y := hf.hasFDerivAt
  -- The derivative is not positive in the directions that point into the ball.
  have hin (w : U) (hw : ⟪y, w⟫_ℝ < 0) : A w ≤ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ f (y + t • w)) (A w) 0 := by
      have h2 : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
      have h3 : HasFDerivAt (f) A (y + (0 : ℝ) • w) := by
        rwa [zero_smul, add_zero]
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    have h2 := (hasDerivAt_iff_tendsto_slope_left_right.1 h1).2
    refine le_of_tendsto h2 ?_
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * ⟪y, w⟫_ℝ + t * ‖w‖ ^ 2 < 0 := by
      have h4 : ContinuousAt (fun t : ℝ ↦ 2 * ⟪y, w⟫_ℝ + t * ‖w‖ ^ 2) 0 := by fun_prop
      exact nhdsWithin_le_nhds (h4.eventually (gt_mem_nhds (by
        change 2 * ⟪y, w⟫_ℝ + 0 * ‖w‖ ^ 2 < 0
        linarith)))
    filter_upwards [h3, self_mem_nhdsWithin] with t h4 (h5 : 0 < t)
    have h6 : y + t • w ∈ closedBall (0 : U) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_add_sq_real, hy1,
        inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [slope_def_field, zero_smul, add_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmax _ h6)) h5.le
  let c : ℝ := |⟪y, w₀⟫_ℝ| + 1
  have hc : 0 < c := by positivity
  have h1 := hin (w₀ - c • y) (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hy1]
    have := le_abs_self ⟪y, w₀⟫_ℝ
    simp only [c]
    linarith)
  rw [map_sub, map_smul, smul_eq_mul] at h1
  have h2 : 0 < c * A y := lt_of_lt_of_le hw₀ (by linarith)
  exact (mul_pos_iff_of_pos_left hc).1 h2

variable [FiniteDimensional ℝ U]

/-- **A radial function on the disk** that agrees with `‖y‖²` near the centre and is an affine
function of the given function `f` near the sphere. -/
theorem exists_radial_function {Ω : Set U} (hΩ : IsOpen Ω) (hBΩ : closedBall 0 1 ⊆ Ω) {f : U → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hlt : ∀ y, ‖y‖ < 1 → f y < 1) (hone : ∀ y, ‖y‖ = 1 → f y = 1)
    (hrad : ∀ y, ‖y‖ = 1 → 0 < fderiv ℝ f y y) :
    ∃ (c δ : ℝ) (h : U → ℝ), 0 < c ∧ 0 < δ ∧ ContDiffOn ℝ ∞ h Ω ∧
      (∀ y, ‖y‖ ≤ 1 / 2 → h y = ‖y‖ ^ 2) ∧
      (∀ y ∈ closedBall (0 : U) 1, 1 - δ ≤ f y → h y = 1 + c * (f y - 1)) ∧
      ∀ y ∈ closedBall (0 : U) 1, y ≠ 0 → 0 < fderiv ℝ h y y := by
  have hfd {y : U} (hy : y ∈ closedBall (0 : U) 1) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hΩ.mem_nhds (hBΩ hy))).differentiableAt (by simp)
  have hle {y : U} (hy : y ∈ closedBall (0 : U) 1) : f y ≤ 1 := by
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h | h
    · exact (hlt y h).le
    · exact (hone y h).le
  -- The radial derivative is positive near the sphere.
  obtain ⟨r₁, hr₁, hr₁1, hr₁pos⟩ : ∃ r₁ : ℝ, 1 / 2 ≤ r₁ ∧ r₁ < 1 ∧
      ∀ y ∈ closedBall (0 : U) 1, r₁ ≤ ‖y‖ → 0 < fderiv ℝ f y y := by
    have hc : ContinuousOn (fun y ↦ fderiv ℝ f y y) (closedBall (0 : U) 1) :=
      ((hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hBΩ).clm_apply continuousOn_id
    let S : Set U := closedBall (0 : U) 1 ∩ (fun y ↦ fderiv ℝ f y y) ⁻¹' Iic 0
    have hS : IsCompact S := (isCompact_closedBall (0 : U) 1).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, le_rfl, by norm_num, fun y hy _ ↦ ?_⟩
      by_contra hn
      exact (h ▸ (⟨hy, not_lt.1 hn⟩ : y ∈ S) : y ∈ (∅ : Set U))
    · obtain ⟨y₁, hy₁, hmax⟩ := hS.exists_isMaxOn h continuous_norm.continuousOn
      have h1 : ‖y₁‖ < 1 := by
        refine (mem_closedBall_zero_iff.1 hy₁.1).lt_of_ne fun h2 ↦ ?_
        exact absurd (hrad y₁ h2) (not_lt.2 hy₁.2)
      refine ⟨max (1 / 2) ((‖y₁‖ + 1) / 2), le_max_left _ _,
        max_lt (by norm_num) (by linarith), fun y hy hry ↦ ?_⟩
      by_contra hn
      have h2 : ‖y‖ ≤ ‖y₁‖ := hmax ⟨hy, not_lt.1 hn⟩
      linarith [(le_max_right _ _).trans hry]
  obtain ⟨r₂, hr₂, hr₂1⟩ := exists_between hr₁1
  have hr₁0 : 0 < r₁ := by linarith
  -- The bound of `1 - f` by a multiple of `1 - ‖y‖²`.
  obtain ⟨C, hC⟩ := (hf.of_le (m := 1) (by simp)).mono hBΩ |>.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : U) 1) (isCompact_closedBall (0 : U) 1)
  let c : ℝ := ((C : ℝ) + 1)⁻¹
  have hC1 : 0 < (C : ℝ) + 1 := by positivity
  have hc : 0 < c := inv_pos.2 hC1
  have hbound {y : U} (hy : y ∈ closedBall (0 : U) 1) (hy0 : y ≠ 0) :
      ‖y‖ ^ 2 ≤ 1 + c * (f y - 1) := by
    have hn := norm_pos_iff.2 hy0
    have hn1 := mem_closedBall_zero_iff.1 hy
    let z := ‖y‖⁻¹ • y
    have hz : ‖z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hC.dist_le_mul z (mem_closedBall_zero_iff.2 hz.le) y hy
    have h2 : dist z y = 1 - ‖y‖ := by
      have : z - y = (‖y‖⁻¹ - 1) • y := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, this, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 ((one_le_inv₀ hn).2 hn1)),
        sub_mul, inv_mul_cancel₀ hn.ne', one_mul]
    rw [h2, hone z hz, Real.dist_eq] at h1
    have h3 : 1 - f y ≤ ((C : ℝ) + 1) * (1 - ‖y‖) := by
      nlinarith [le_abs_self (1 - f y), h1]
    have h4 : c * (1 - f y) ≤ 1 - ‖y‖ := by
      rw [inv_mul_le_iff₀ hC1]
      exact h3
    nlinarith
  -- The function.
  have hd : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  let l : ℝ → ℝ := fun s ↦ Real.smoothTransition ((r₂ ^ 2 - s) / (r₂ ^ 2 - r₁ ^ 2))
  have hl : ContDiff ℝ ∞ l :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hlanti : Antitone l := fun s t hst ↦
    Real.smoothTransition.monotone (by gcongr)
  have hl1 {s : ℝ} (hs : s ≤ r₁ ^ 2) : l s = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  have hl0 {s : ℝ} (hs : r₂ ^ 2 ≤ s) : l s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hl01 (s : ℝ) : 0 ≤ l s ∧ l s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let h : U → ℝ := fun y ↦ l (‖y‖ ^ 2) * ‖y‖ ^ 2 + (1 - l (‖y‖ ^ 2)) * (1 + c * (f y - 1))
  have hlU : ContDiff ℝ ∞ fun y : U ↦ l (‖y‖ ^ 2) := hl.comp (contDiff_norm_sq ℝ)
  have hh : ContDiffOn ℝ ∞ h Ω :=
    (hlU.mul (contDiff_norm_sq ℝ)).contDiffOn.add
      ((contDiff_const.sub hlU).contDiffOn.mul
        (contDiffOn_const.add (contDiffOn_const.mul (hf.sub contDiffOn_const))))
  -- The values of `f` near the sphere.
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y : U, ‖y‖ ≤ r₂ → f y < 1 - δ := by
    have hsub : closedBall (0 : U) r₂ ⊆ closedBall 0 1 := closedBall_subset_closedBall hr₂1.le
    obtain ⟨y₁, hy₁, hmax⟩ := (isCompact_closedBall (0 : U) r₂).exists_isMaxOn
      ⟨0, by simp; linarith⟩ (hf.continuousOn.mono (hsub.trans hBΩ))
    have h1 := hlt y₁ ((mem_closedBall_zero_iff.1 hy₁).trans_lt hr₂1)
    refine ⟨(1 - f y₁) / 2, by linarith, fun y hy ↦ ?_⟩
    have h2 : f y ≤ f y₁ := hmax (mem_closedBall_zero_iff.2 hy)
    linarith
  refine ⟨c, δ, h, hc, hδ, hh, fun y hy ↦ ?_, fun y hy hfy ↦ ?_, fun y hy hy0 ↦ ?_⟩
  · have h1 : l (‖y‖ ^ 2) = 1 := hl1 (pow_le_pow_left₀ (norm_nonneg _) (hy.trans hr₁) 2)
    simp [h, h1]
  · have h1 : r₂ ≤ ‖y‖ := by
      by_contra hn
      exact absurd (hδf y (not_le.1 hn).le) (not_lt.2 hfy)
    have h2 : l (‖y‖ ^ 2) = 0 := hl0 (pow_le_pow_left₀ (by linarith) h1 2)
    simp [h, h2]
  · -- The radial derivative.
    let n : ℝ := ‖y‖ ^ 2
    have hn : 0 < n := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ ‖s • y‖ ^ 2) (2 * n) 1 := by
      have := ((hasDerivAt_pow 2 (1 : ℝ))).mul_const n
      refine (this.congr_deriv (by norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)
      change ‖s • y‖ ^ 2 = s ^ 2 * ‖y‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1' : (fun s : ℝ ↦ ‖s • y‖ ^ 2) 1 = n := by simp [n]
    have h2 : HasDerivAt (fun s : ℝ ↦ l (‖s • y‖ ^ 2)) (deriv l n * (2 * n)) 1 := by
      have h3 : HasDerivAt l (deriv l n) ((fun s : ℝ ↦ ‖s • y‖ ^ 2) 1) := by
        rw [h1']
        exact (hl.differentiable (by simp) n).hasDerivAt
      exact h3.comp 1 h1
    have h3 := hasDerivAt_ray (hfd hy)
    have h4 := (h2.mul h1).add ((h2.const_sub 1).mul (((h3.sub_const 1).const_mul c).const_add 1))
    have h5 := (hasDerivAt_ray ((hh.contDiffAt (hΩ.mem_nhds (hBΩ hy))).differentiableAt
      (by simp))).unique h4
    rw [h5]
    simp only [one_smul]
    have h6 : deriv l n ≤ 0 := hlanti.deriv_nonpos
    have h7 := hbound hy hy0
    have h8 : 0 ≤ deriv l n * (2 * n) * (n - (1 + c * (f y - 1))) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h6 (by positivity))
        (sub_nonpos.2 h7)
    have h9 := hl01 n
    have h10 : 0 < l n * (2 * n) + (1 - l n) * (c * fderiv ℝ f y y) := by
      by_cases hry : r₁ ≤ ‖y‖
      · have h11 := mul_pos hc (hr₁pos y hy hry)
        rcases h9.1.eq_or_lt with h12 | h12
        · rw [← h12]
          linarith
        · have := mul_pos h12 (by positivity : 0 < 2 * n)
          nlinarith [mul_nonneg (sub_nonneg.2 h9.2) h11.le]
      · have h11 : l n = 1 := hl1 (pow_le_pow_left₀ (norm_nonneg _) (not_le.1 hry).le 2)
        rw [h11]
        linarith
    change 0 < deriv l n * (2 * n) * n + l n * (2 * n) + (-(deriv l n * (2 * n)) *
      (1 + c * (f y - 1)) + (1 - l n) * (c * fderiv ℝ f y y))
    linarith

end TopComb.SemifreeDisks

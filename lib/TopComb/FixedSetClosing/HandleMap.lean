module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Coordinates on a one-handle

Let `F` be a Euclidean space, `(x, y) ∈ ℝ × F` and `r = √(x² + ‖y‖²)`. The functions

`h(x, y) = ‖y‖² - x²`, `v(x, y) = e^{-x (2 / r + 1)} (r - x)⁻¹ y`

are smooth outside of the ray `{y = 0, x ≥ 0}`, and `v(-x, y) = v(x, y) / ‖v(x, y)‖²`. Along the
levels of `h` the function `log ‖v‖` has the derivative `-1 - h² / (r³ ‖y‖²)` with respect to `x`.
So `(h, v)` is a coordinate system on the half space `{x < 0}` and on the set `{h > 0}`. In these
coordinates the space `ℝ × F` is the handle that connects the cylinders `(-∞, 0) × S₁` and
`(-∞, 0) × S₂` over two manifolds to a cylinder `(0, ∞) × (S₁ # S₂)` over their connected sum.

* `TopComb.FixedSetClosing.handleMap`: the map `(h, v)`;
* `TopComb.FixedSetClosing.snd_handleMap_neg`: the inversion;
* `TopComb.FixedSetClosing.injOn_handleMap`, `TopComb.FixedSetClosing.injective_fderiv_handleMap`:
  it is a diffeomorphism of `{x < 0} ∪ {h > 0}` onto its image;
* `TopComb.FixedSetClosing.exists_handleMap_of_pos`,
  `TopComb.FixedSetClosing.exists_handleMap_of_neg`: the image;
* `TopComb.FixedSetClosing.norm_snd_handleMap_le`: the values near the origin.
-/

noncomputable section

open Set Filter Topology Real

open scoped ContDiff

namespace TopComb.FixedSetClosing

/-! ### The functions of one variable -/

section Level

/-- The function `log ‖v‖` on the level `‖y‖² - x² = h`, as a function of `x`. -/
def levelLog (h x : ℝ) : ℝ :=
  log (√(h + x ^ 2)) - x * (2 / √(h + 2 * x ^ 2) + 1) - log (√(h + 2 * x ^ 2) - x)

variable {h x : ℝ}

theorem lt_sqrt_level (hx : 0 < h + x ^ 2) : |x| < √(h + 2 * x ^ 2) := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg x) (by linarith)

theorem sub_level_pos (hx : 0 < h + x ^ 2) : 0 < √(h + 2 * x ^ 2) - x :=
  sub_pos.2 ((le_abs_self x).trans_lt (lt_sqrt_level hx))

theorem add_level_pos (hx : 0 < h + x ^ 2) : 0 < √(h + 2 * x ^ 2) + x := by
  have := neg_abs_le x
  linarith [lt_sqrt_level hx]

/-- **The derivative of `log ‖v‖` along a level of `h`.** -/
theorem hasDerivAt_levelLog (hx : 0 < h + x ^ 2) : HasDerivAt (levelLog h)
    (-1 - h ^ 2 / (√(h + 2 * x ^ 2) ^ 3 * (h + x ^ 2))) x := by
  have h2 : 0 < h + 2 * x ^ 2 := by nlinarith [sq_nonneg x]
  set r := √(h + 2 * x ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 h2
  have hr2 : r ^ 2 = h + 2 * x ^ 2 := sq_sqrt h2.le
  have h3 := sub_level_pos hx
  have h4 := add_level_pos hx
  rw [← hr] at h3 h4
  have d1 : HasDerivAt (fun x : ℝ => h + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add h
  have d2 : HasDerivAt (fun x : ℝ => h + 2 * x ^ 2) (4 * x) x := by
    have := ((hasDerivAt_pow 2 x).const_mul 2).const_add h
    refine this.congr_deriv ?_
    norm_num
    ring
  have d3 : HasDerivAt (fun x : ℝ => √(h + 2 * x ^ 2)) (4 * x / (2 * r)) x := d2.sqrt h2.ne'
  have d4 : HasDerivAt (fun x : ℝ => log (√(h + x ^ 2))) (x / (h + x ^ 2)) x := by
    refine ((d1.sqrt hx.ne').log (sqrt_pos.2 hx).ne').congr_deriv ?_
    have h6 := (sqrt_pos.2 hx).ne'
    have h7 := sq_sqrt hx.le
    rw [div_div, mul_assoc, ← sq, h7]
    field_simp
  have d5 := (d4.sub ((hasDerivAt_id x).mul (((hasDerivAt_const x (2 : ℝ)).div d3 hr0.ne').add_const
    1))).sub ((d3.sub (hasDerivAt_id x)).log h3.ne')
  refine d5.congr_deriv ?_
  have h5 : h + x ^ 2 = (r - x) * (r + x) := by nlinarith
  have h6 : h = r ^ 2 - 2 * x ^ 2 := by linarith
  simp only [Pi.sub_apply, Pi.div_apply, id]
  rw [← hr, h5]
  clear_value r
  subst h6
  field_simp
  ring

theorem deriv_levelLog_neg (hx : 0 < h + x ^ 2) :
    -1 - h ^ 2 / (√(h + 2 * x ^ 2) ^ 3 * (h + x ^ 2)) < 0 := by
  have : 0 ≤ h ^ 2 / (√(h + 2 * x ^ 2) ^ 3 * (h + x ^ 2)) := by positivity
  linarith

/-- `log ‖v‖` is strictly decreasing along each connected part of a level. -/
theorem strictAntiOn_levelLog {D : Set ℝ} (hD : Convex ℝ D) (h' : ∀ x ∈ D, 0 < h + x ^ 2) :
    StrictAntiOn (levelLog h) D := by
  refine strictAntiOn_of_deriv_neg hD
    (fun x hx => (hasDerivAt_levelLog (h' x hx)).continuousAt.continuousWithinAt) fun x hx => ?_
  have := h' x (interior_subset hx)
  rw [(hasDerivAt_levelLog this).deriv]
  exact deriv_levelLog_neg this

theorem levelLog_neg (hx : 0 < h + x ^ 2) : levelLog h (-x) = -levelLog h x := by
  have h3 := sub_level_pos hx
  have h4 := add_level_pos hx
  have h2 : 0 ≤ h + 2 * x ^ 2 := by nlinarith [sq_nonneg x]
  have h5 : log (√(h + 2 * x ^ 2) - x) + log (√(h + 2 * x ^ 2) + x) = 2 * log (√(h + x ^ 2)) := by
    have h6 := log_pow (√(h + x ^ 2)) 2
    rw [sq_sqrt hx.le, Nat.cast_ofNat] at h6
    rw [← log_mul h3.ne' h4.ne', ← h6]
    congr 1
    nlinarith [sq_sqrt h2]
  simp only [levelLog, neg_sq, sub_neg_eq_add]
  linear_combination -h5

theorem levelLog_zero : levelLog h 0 = 0 := by simp [levelLog]

theorem continuous_levelLog (hh : 0 < h) : Continuous (levelLog h) :=
  continuous_iff_continuousAt.2 fun _ => (hasDerivAt_levelLog (by positivity)).continuousAt

/-- `log ‖v‖` is not bounded on the levels `h > 0`. -/
theorem le_levelLog (hh : 0 < h) (hx : x ≤ 0) : -x - 2 ≤ levelLog h x := by
  have h1 : 0 < h + x ^ 2 := by positivity
  have h2 : 0 < h + 2 * x ^ 2 := by positivity
  set s := √(h + x ^ 2) with hs
  set r := √(h + 2 * x ^ 2) with hr
  have hs0 : 0 < s := sqrt_pos.2 h1
  have hs2 : s ^ 2 = h + x ^ 2 := sq_sqrt h1.le
  have hr2 : r ^ 2 = h + 2 * x ^ 2 := sq_sqrt h2.le
  have hr0 : 0 < r := sqrt_pos.2 h2
  have h3 : -x ≤ s := by
    have := (abs_le_of_sq_le_sq' (a := x) (b := s) (by nlinarith) hs0.le).1
    linarith
  have h4 : r ≤ 2 * s := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  have h5 : log (r - x) ≤ log s + 2 := by
    have h6 : r - x ≤ s * exp 2 := by
      have := add_one_le_exp (2 : ℝ)
      nlinarith
    calc log (r - x) ≤ log (s * exp 2) := log_le_log (sub_level_pos h1) h6
      _ = _ := by rw [log_mul hs0.ne' (exp_pos _).ne', log_exp]
  have h7 : 0 ≤ -x * (2 / r) := mul_nonneg (by linarith) (by positivity)
  change _ ≤ log s - x * (2 / r + 1) - log (r - x)
  linarith

/-- **Values on the levels `h > 0`.** -/
theorem exists_levelLog_eq (hh : 0 < h) (c : ℝ) : ∃ x, levelLog h x = c := by
  have h1 : c ≤ levelLog h (-(|c| + 2)) := by
    refine (le_abs_self c).trans (le_trans ?_ (le_levelLog hh (by linarith [abs_nonneg c])))
    linarith
  have h2 : levelLog h (|c| + 2) ≤ c := by
    have h3 : levelLog h (-(|c| + 2)) = _ := levelLog_neg (by positivity)
    have h4 := le_levelLog hh (x := -(|c| + 2)) (by linarith [abs_nonneg c])
    linarith [neg_abs_le c]
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := |c| + 2) (b := -(|c| + 2))
    (continuous_levelLog hh).continuousOn (mem_uIcc.2 (.inl ⟨h2, h1⟩))
  exact ⟨x, hx⟩

end Level

/-! ### The handle map -/

section Handle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The euclidean norm `r = √(x² + ‖y‖²)`. -/
def handleRadius (p : ℝ × F) : ℝ := √(p.1 ^ 2 + ‖p.2‖ ^ 2)

/-- The factor `e^{-x (2 / r + 1)} (r - x)⁻¹`. -/
def handleFactor (p : ℝ × F) : ℝ :=
  exp (-p.1 * (2 / handleRadius p + 1)) * (handleRadius p - p.1)⁻¹

/-- **The coordinates `(h, v)` of the handle**, `h = ‖y‖² - x²` and
`v = e^{-x (2 / r + 1)} (r - x)⁻¹ y`. -/
def handleMap (p : ℝ × F) : ℝ × F := (‖p.2‖ ^ 2 - p.1 ^ 2, handleFactor p • p.2)

/-- The complement of the ray `{y = 0, x ≥ 0}`. -/
def handleDomain (F : Type*) [NormedAddCommGroup F] : Set (ℝ × F) := {p | p.1 < 0 ∨ p.2 ≠ 0}

omit [InnerProductSpace ℝ F] in
theorem isOpen_handleDomain : IsOpen (handleDomain F) :=
  (isOpen_lt continuous_fst continuous_const).union
    (isOpen_compl_singleton.preimage continuous_snd)

omit [InnerProductSpace ℝ F] in
theorem handleRadius_sq (p : ℝ × F) : handleRadius p ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 :=
  sq_sqrt (by positivity)

omit [InnerProductSpace ℝ F] in
theorem radicand_pos {p : ℝ × F} (hp : p ∈ handleDomain F) : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rcases hp with hp | hp
  · have := sq_pos_of_neg hp
    positivity
  · have := norm_pos_iff.2 hp
    positivity

omit [InnerProductSpace ℝ F] in
theorem handleRadius_pos {p : ℝ × F} (hp : p ∈ handleDomain F) : 0 < handleRadius p :=
  sqrt_pos.2 (radicand_pos hp)

omit [InnerProductSpace ℝ F] in
theorem handleRadius_sub_pos {p : ℝ × F} (hp : p ∈ handleDomain F) :
    0 < handleRadius p - p.1 := by
  have h1 := handleRadius_pos hp
  rcases hp with hp | hp
  · linarith
  · have h2 := handleRadius_sq p
    have := norm_pos_iff.2 hp
    by_contra h
    nlinarith [sq_pos_of_pos this]

omit [InnerProductSpace ℝ F] in
theorem handleFactor_pos {p : ℝ × F} (hp : p ∈ handleDomain F) : 0 < handleFactor p :=
  mul_pos (exp_pos _) (inv_pos.2 (handleRadius_sub_pos hp))

theorem contDiffAt_handleFactor {p : ℝ × F} (hp : p ∈ handleDomain F) :
    ContDiffAt ℝ ∞ (handleFactor (F := F)) p := by
  have h2 : ContDiffAt ℝ ∞ (handleRadius (F := F)) p :=
    ((contDiffAt_fst.pow 2).add ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_snd)).sqrt
      (radicand_pos hp).ne'
  exact ((contDiffAt_fst.neg.mul ((contDiffAt_const.div h2 (handleRadius_pos hp).ne').add
    contDiffAt_const)).exp).mul ((h2.sub contDiffAt_fst).inv (handleRadius_sub_pos hp).ne')

theorem contDiffOn_handleMap : ContDiffOn ℝ ∞ (handleMap (F := F)) (handleDomain F) := fun p hp =>
  ((((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_snd).sub (contDiffAt_fst.pow 2)).prodMk
    ((contDiffAt_handleFactor hp).smul contDiffAt_snd)).contDiffWithinAt

theorem contDiffAt_handleMap {p : ℝ × F} (hp : p ∈ handleDomain F) :
    ContDiffAt ℝ ∞ (handleMap (F := F)) p :=
  contDiffOn_handleMap.contDiffAt (isOpen_handleDomain.mem_nhds hp)

/-- The norm of `v` in terms of `h` and `x`. -/
theorem norm_snd_handleMap {p : ℝ × F} (hp : p.2 ≠ 0) :
    ‖(handleMap p).2‖ = exp (levelLog (‖p.2‖ ^ 2 - p.1 ^ 2) p.1) := by
  have h1 : 0 < ‖p.2‖ := norm_pos_iff.2 hp
  have h2 := handleRadius_sub_pos (.inr hp : p ∈ handleDomain F)
  have h3 : √(‖p.2‖ ^ 2 - p.1 ^ 2 + p.1 ^ 2) = ‖p.2‖ := by
    rw [sub_add_cancel, sqrt_sq h1.le]
  have h4 : √(‖p.2‖ ^ 2 - p.1 ^ 2 + 2 * p.1 ^ 2) = handleRadius p := congrArg sqrt (by ring)
  rw [levelLog, h3, h4, exp_sub, exp_log h2, exp_sub, exp_log h1]
  change ‖handleFactor p • p.2‖ = _
  rw [norm_smul, norm_of_nonneg (handleFactor_pos (.inr hp)).le, handleFactor, neg_mul, exp_neg]
  field_simp

omit [InnerProductSpace ℝ F] in
theorem handleRadius_neg (x : ℝ) (y : F) : handleRadius (-x, y) = handleRadius (x, y) := by
  simp [handleRadius]

theorem fst_handleMap_neg (x : ℝ) (y : F) : (handleMap (-x, y)).1 = (handleMap (x, y)).1 := by
  simp [handleMap]

/-- **The inversion**: `v(-x, y) = v(x, y) / ‖v(x, y)‖²`. -/
theorem snd_handleMap_neg {x : ℝ} {y : F} (hy : y ≠ 0) :
    (handleMap (-x, y)).2 = (‖(handleMap (x, y)).2‖ ^ 2)⁻¹ • (handleMap (x, y)).2 := by
  have h1 := handleRadius_sub_pos (.inr hy : (x, y) ∈ handleDomain F)
  have h2 := handleRadius_sub_pos (.inr hy : (-x, y) ∈ handleDomain F)
  have h3 := handleRadius_sq (x, y)
  have h4 : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [handleRadius_neg] at h2
  set r := handleRadius (x, y) with hr
  change handleFactor (-x, y) • y = (‖handleFactor (x, y) • y‖ ^ 2)⁻¹ • handleFactor (x, y) • y
  have h5 : handleFactor (-x, y) * handleFactor (x, y) * ‖y‖ ^ 2 = 1 := by
    simp only [handleFactor, handleRadius_neg, ← hr]
    have h6 : exp (- -x * (2 / r + 1)) * exp (-x * (2 / r + 1)) = 1 := by
      rw [← exp_add]
      simp
    have h7 : (r - -x)⁻¹ * (r - x)⁻¹ * ‖y‖ ^ 2 = 1 := by
      have h8 : ‖y‖ ^ 2 = (r - x) * (r - -x) := by
        simp only at h3
        linarith
      simp only at h1 h2
      rw [h8]
      field_simp
    linear_combination (norm := ring_nf) h7 + (r - -x)⁻¹ * (r - x)⁻¹ * ‖y‖ ^ 2 * h6
  rw [norm_smul, norm_of_nonneg (handleFactor_pos (.inr hy)).le, smul_smul]
  congr 1
  have h6 := handleFactor_pos (.inr hy : (x, y) ∈ handleDomain F)
  field_simp
  linarith

theorem snd_handleMap_ne_zero {p : ℝ × F} (hp : p.2 ≠ 0) : (handleMap p).2 ≠ 0 :=
  smul_ne_zero (handleFactor_pos (.inr hp)).ne' hp

theorem snd_handleMap_eq_zero_iff {p : ℝ × F} (hp : p ∈ handleDomain F) :
    (handleMap p).2 = 0 ↔ p.2 = 0 :=
  smul_eq_zero_iff_right (handleFactor_pos hp).ne'

/-- The part of the handle on which `(h, v)` are coordinates. -/
def handlePart (F : Type*) [NormedAddCommGroup F] : Set (ℝ × F) :=
  {p | p.1 < 0 ∨ p.1 ^ 2 < ‖p.2‖ ^ 2}

omit [InnerProductSpace ℝ F] in
theorem isOpen_handlePart : IsOpen (handlePart F) :=
  (isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt (continuous_fst.pow 2) (continuous_snd.norm.pow 2))

omit [InnerProductSpace ℝ F] in
theorem handlePart_subset : handlePart F ⊆ handleDomain F := fun p hp =>
  hp.imp_right fun h h0 => by
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    exact h.not_ge (sq_nonneg _)

/-- **Injectivity of the coordinates.** -/
theorem injOn_handleMap : InjOn (handleMap (F := F)) (handlePart F) := by
  intro p hp q hq hpq
  have h1 : ‖p.2‖ ^ 2 - p.1 ^ 2 = ‖q.2‖ ^ 2 - q.1 ^ 2 := congrArg Prod.fst hpq
  have h2 : (handleMap p).2 = (handleMap q).2 := congrArg Prod.snd hpq
  have hp' := handlePart_subset hp
  have hq' := handlePart_subset hq
  have h3 : p.1 = q.1 := by
    by_cases h0 : p.2 = 0
    · have h0' : q.2 = 0 := (snd_handleMap_eq_zero_iff hq').1
        (h2 ▸ (snd_handleMap_eq_zero_iff hp').2 h0)
      have h4 := hp'.resolve_right (not_not.2 h0)
      have h5 := hq'.resolve_right (not_not.2 h0')
      rw [h0, h0'] at h1
      nlinarith
    · have h0' : q.2 ≠ 0 := fun h => h0 ((snd_handleMap_eq_zero_iff hp').1
        (h2 ▸ (snd_handleMap_eq_zero_iff hq').2 h))
      have h4 := congrArg norm h2
      rw [norm_snd_handleMap h0, norm_snd_handleMap h0', ← h1, exp_eq_exp] at h4
      set h := ‖p.2‖ ^ 2 - p.1 ^ 2 with hh
      have a1 : 0 < h + p.1 ^ 2 := by
        rw [hh, sub_add_cancel]
        exact pow_pos (norm_pos_iff.2 h0) 2
      have a2 : 0 < h + q.1 ^ 2 := by
        rw [h1, sub_add_cancel]
        exact pow_pos (norm_pos_iff.2 h0') 2
      rcases le_or_gt h 0 with hh0 | hh0
      · have b1 : p.1 < 0 := hp.resolve_right fun h => by linarith
        have b2 : q.1 < 0 := hq.resolve_right fun h => by linarith
        refine (strictAntiOn_levelLog (h := h) (D := Iio (-√(-h))) (convex_Iio _)
          fun x hx => ?_).injOn ?_ ?_ h4
        · have h5 : √(-h) < -x := lt_neg.2 hx
          nlinarith [sq_sqrt (neg_nonneg.2 hh0), sqrt_nonneg (-h)]
        · refine lt_neg.2 ((sqrt_lt' (by linarith)).2 ?_)
          linarith [neg_sq p.1]
        · refine lt_neg.2 ((sqrt_lt' (by linarith)).2 ?_)
          linarith [neg_sq q.1]
      · exact (strictAntiOn_levelLog (h := h) convex_univ fun x _ => by positivity).injOn
          (mem_univ _) (mem_univ _) h4
  have h4 : ‖p.2‖ = ‖q.2‖ := by
    rw [h3] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have h5 : handleFactor p = handleFactor q := by simp only [handleFactor, handleRadius, h3, h4]
  refine Prod.ext h3 ?_
  have h6 : handleFactor p • p.2 = handleFactor q • q.2 := h2
  rw [h5] at h6
  exact smul_right_injective F (handleFactor_pos hq').ne' h6

/-- **The derivative of the coordinates is injective.** -/
theorem injective_fderiv_handleMap {p : ℝ × F} (hp : p ∈ handlePart F) :
    Function.Injective (fderiv ℝ (handleMap (F := F)) p) := by
  have hp' := handlePart_subset hp
  have hd : HasFDerivAt handleMap (fderiv ℝ (handleMap (F := F)) p) p :=
    ((contDiffAt_handleMap hp').differentiableAt (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (fun q : ℝ × F => ‖q.2‖ ^ 2 - q.1 ^ 2)
      ((ContinuousLinearMap.fst ℝ ℝ F).comp (fderiv ℝ (handleMap (F := F)) p)) p :=
    HasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt hd
  have hsnd : HasFDerivAt (fun q : ℝ × F => handleFactor q • q.2)
      ((ContinuousLinearMap.snd ℝ ℝ F).comp (fderiv ℝ (handleMap (F := F)) p)) p :=
    HasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ F).hasFDerivAt hd
  have hG : DifferentiableAt ℝ (handleFactor (F := F)) p :=
    (contDiffAt_handleFactor hp').differentiableAt (by simp)
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have e1 : 2 * inner ℝ p.2 w.2 - 2 * p.1 * w.1 = 0 := by
    have h1 : HasFDerivAt (fun q : ℝ × F => ‖q.2‖ ^ 2 - q.1 ^ 2) _ p :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq).sub ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2)
    have h2 := congrArg (fun T : ℝ × F →L[ℝ] ℝ => T w) (h1.unique hfst)
    have h3 : ((ContinuousLinearMap.fst ℝ ℝ F).comp (fderiv ℝ (handleMap (F := F)) p)) w = 0 := by
      rw [ContinuousLinearMap.comp_apply, hw]
      rfl
    rw [h3] at h2
    simpa using h2
  have e2 : handleFactor p • w.2 + (fderiv ℝ (handleFactor (F := F)) p w) • p.2 = 0 := by
    have h1 : HasFDerivAt (fun q : ℝ × F => handleFactor q • q.2) _ p :=
      hG.hasFDerivAt.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have h2 := congrArg (fun T : ℝ × F →L[ℝ] F => T w) (h1.unique hsnd)
    have h3 : ((ContinuousLinearMap.snd ℝ ℝ F).comp (fderiv ℝ (handleMap (F := F)) p)) w = 0 := by
      rw [ContinuousLinearMap.comp_apply, hw]
      rfl
    rw [h3] at h2
    simpa using h2
  have hG0 := (handleFactor_pos hp').ne'
  by_cases h0 : p.2 = 0
  · have hx := hp'.resolve_right (not_not.2 h0)
    rw [h0, smul_zero, add_zero, smul_eq_zero_iff_right hG0] at e2
    rw [e2, inner_zero_right] at e1
    refine Prod.ext ?_ e2
    have : p.1 * w.1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hx.ne
  -- the vector `w` is tangent to a level curve
  have hs : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, w.2 = c • p.2 := by
    refine ⟨-((handleFactor p)⁻¹ * fderiv ℝ (handleFactor (F := F)) p w), ?_⟩
    have h1 := congrArg (fun z => (handleFactor p)⁻¹ • z) (eq_neg_of_add_eq_zero_left e2)
    simpa only [inv_smul_smul₀ hG0, smul_neg, smul_smul, neg_smul] using h1
  have hc' : c * ‖p.2‖ ^ 2 = p.1 * w.1 := by
    rw [hc, inner_smul_right, real_inner_self_eq_norm_sq] at e1
    linarith
  set h := ‖p.2‖ ^ 2 - p.1 ^ 2 with hh
  have a1 : h + p.1 ^ 2 = ‖p.2‖ ^ 2 := sub_add_cancel _ _
  have a0 : 0 < h + p.1 ^ 2 := by rw [a1]; positivity
  let γ : ℝ → ℝ × F := fun x => (x, (√(h + x ^ 2) * ‖p.2‖⁻¹) • p.2)
  have hγp : γ p.1 = p := Prod.ext rfl (by
    change (√(h + p.1 ^ 2) * ‖p.2‖⁻¹) • p.2 = p.2
    rw [a1, sqrt_sq hs.le, mul_inv_cancel₀ hs.ne', one_smul])
  have hγ : HasDerivAt γ ((1 : ℝ), (p.1 * (‖p.2‖ ^ 2)⁻¹) • p.2) p.1 := by
    refine (hasDerivAt_id p.1).prodMk (HasDerivAt.smul_const ?_ _)
    have d1 : HasDerivAt (fun x : ℝ => h + x ^ 2) (2 * p.1) p.1 := by
      simpa using (hasDerivAt_pow 2 p.1).const_add h
    refine ((d1.sqrt a0.ne').mul_const _).congr_deriv ?_
    rw [a1, sqrt_sq hs.le]
    field_simp
  have hw' : w = w.1 • ((1 : ℝ), (p.1 * (‖p.2‖ ^ 2)⁻¹) • p.2) := by
    refine Prod.ext (by simp) ?_
    rw [hc, Prod.smul_snd, smul_smul]
    congr 1
    field_simp
    linarith
  -- the derivative of `log ‖v‖` along the curve
  have hlog : HasDerivAt (fun x => ‖(handleMap (γ x)).2‖ ^ 2)
      (2 * inner ℝ (handleMap p).2 (fderiv ℝ (handleMap (F := F)) p
        ((1 : ℝ), (p.1 * (‖p.2‖ ^ 2)⁻¹) • p.2)).2) p.1 := by
    have h1 : HasDerivAt (fun x => (handleMap (γ x)).2) (fderiv ℝ (handleMap (F := F)) p
        ((1 : ℝ), (p.1 * (‖p.2‖ ^ 2)⁻¹) • p.2)).2 p.1 := by
      have h2 := HasFDerivAt.comp_hasDerivAt p.1 (hγp.symm ▸ hsnd :
        HasFDerivAt (fun q : ℝ × F => handleFactor q • q.2) _ (γ p.1)) hγ
      rw [hγp] at h2
      exact h2
    have h2 := h1.norm_sq
    rwa [hγp] at h2
  have hlog' : HasDerivAt (fun x => ‖(handleMap (γ x)).2‖ ^ 2)
      (2 * exp (levelLog h p.1) * (exp (levelLog h p.1) *
        (-1 - h ^ 2 / (√(h + 2 * p.1 ^ 2) ^ 3 * (h + p.1 ^ 2))))) p.1 := by
    have h1 := ((hasDerivAt_levelLog a0).exp.pow 2)
    refine (h1.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ x in 𝓝 p.1, 0 < h + x ^ 2 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds a0
    filter_upwards [h2] with x hx
    have h3 : (γ x).2 ≠ 0 := smul_ne_zero (by positivity) h0
    have h4 : ‖(γ x).2‖ ^ 2 - (γ x).1 ^ 2 = h := by
      change ‖(√(h + x ^ 2) * ‖p.2‖⁻¹) • p.2‖ ^ 2 - x ^ 2 = h
      rw [norm_smul, norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hs.ne', mul_one,
        sq_sqrt hx.le]
      ring
    rw [norm_snd_handleMap h3, h4]
    rfl
  have h9 := hlog.unique hlog'
  have h10 : w.1 = 0 := by
    by_contra h11
    have h12 : fderiv ℝ (handleMap (F := F)) p ((1 : ℝ), (p.1 * (‖p.2‖ ^ 2)⁻¹) • p.2) = 0 := by
      rw [hw', map_smul] at hw
      exact (smul_eq_zero.1 hw).resolve_left h11
    rw [h12, Prod.snd_zero, inner_zero_right, mul_zero] at h9
    have h13 := deriv_levelLog_neg a0
    have h14 := exp_pos (levelLog h p.1)
    have : 2 * exp (levelLog h p.1) * (exp (levelLog h p.1) *
        (-1 - h ^ 2 / (√(h + 2 * p.1 ^ 2) ^ 3 * (h + p.1 ^ 2)))) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg h14 h13)
    linarith
  rw [hw', h10, zero_smul]

/-! ### The image -/

/-- **The coordinates on the set `{h > 0}`** take all values `(h, v)` with `v ≠ 0`. -/
theorem exists_handleMap_of_pos {h : ℝ} (hh : 0 < h) {v : F} (hv : v ≠ 0) :
    ∃ p : ℝ × F, p.1 ^ 2 < ‖p.2‖ ^ 2 ∧ handleMap p = (h, v) := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨x, hx⟩ := exists_levelLog_eq hh (log ‖v‖)
  let p : ℝ × F := (x, (√(h + x ^ 2) * ‖v‖⁻¹) • v)
  have h1 : 0 < h + x ^ 2 := by positivity
  have h2 : p.2 ≠ 0 := smul_ne_zero (by positivity) hv
  have h3 : ‖p.2‖ ^ 2 = h + x ^ 2 := by
    change ‖(√(h + x ^ 2) * ‖v‖⁻¹) • v‖ ^ 2 = _
    rw [norm_smul, norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv0.ne', mul_one,
      sq_sqrt h1.le]
  have h4 : ‖p.2‖ ^ 2 - p.1 ^ 2 = h := by rw [h3]; exact add_sub_cancel_right _ _
  refine ⟨p, by rw [h3]; exact lt_add_of_pos_left _ hh, Prod.ext h4 ?_⟩
  have h5 := norm_snd_handleMap h2
  rw [h4, show p.1 = x from rfl, hx, exp_log hv0] at h5
  have h6 : (handleMap p).2 = (handleFactor p * (√(h + x ^ 2) * ‖v‖⁻¹)) • v := smul_smul _ _ _
  have h7 := handleFactor_pos (.inr h2 : p ∈ handleDomain F)
  rw [h6, norm_smul, norm_of_nonneg (by positivity)] at h5
  rw [h6, mul_right_cancel₀ hv0.ne' (h5.trans (one_mul _).symm), one_smul]

/-- **The coordinates on the set `{h < 0, x < 0}`** take all values. -/
theorem exists_handleMap_of_neg {h : ℝ} (hh : h < 0) (v : F) :
    ∃ p : ℝ × F, p.1 < 0 ∧ handleMap p = (h, v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine ⟨(-√(-h), 0), neg_lt_zero.2 (sqrt_pos.2 (neg_pos.2 hh)), Prod.ext ?_ (smul_zero _)⟩
    change ‖(0 : F)‖ ^ 2 - (-√(-h)) ^ 2 = h
    rw [neg_sq, sq_sqrt (by linarith), norm_zero]
    ring
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  let p : ℝ → ℝ × F := fun s => (-√(s ^ 2 - h), (s * ‖v‖⁻¹) • v)
  have hx : ∀ s, 0 < √(s ^ 2 - h) := fun s => sqrt_pos.2 (by nlinarith [sq_nonneg s])
  have hp : ∀ s, p s ∈ handleDomain F := fun s => .inl (neg_lt_zero.2 (hx s))
  have hcont : Continuous fun s => ‖(handleMap (p s)).2‖ :=
    (continuous_snd.comp (contDiffOn_handleMap.continuousOn.comp_continuous
      (by fun_prop : Continuous p) hp)).norm
  have h0 : ‖(handleMap (p 0)).2‖ = 0 := by simp [p, handleMap]
  -- a large value
  have hbig : ∀ s, √(-h) ≤ s → 0 < s → s / 5 ≤ ‖(handleMap (p s)).2‖ := fun s hs hs0 => by
    set x := √(s ^ 2 - h) with hxs
    have hx0 : 0 < x := hx s
    have hx2 : x ^ 2 = s ^ 2 - h := sq_sqrt (by nlinarith [sq_nonneg s])
    have hsx : s ≤ x := abs_le_of_sq_le_sq' (by nlinarith) hx0.le |>.2
    have hh' : -h ≤ s ^ 2 := by
      calc -h = √(-h) ^ 2 := (sq_sqrt (by linarith)).symm
        _ ≤ s ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hs 2
    have hx3 : x ≤ 2 * s := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
    have hy : ‖(p s).2‖ = s := by
      change ‖(s * ‖v‖⁻¹) • v‖ = s
      rw [norm_smul, norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv0.ne', mul_one]
    have hr := handleRadius_sq (p s)
    rw [hy, show (p s).1 = -x from rfl] at hr
    have hr0 := handleRadius_pos (hp s)
    set r := handleRadius (p s) with hrs
    have hr1 : r ≤ 3 * s := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
    have h1 : ‖(handleMap (p s)).2‖ = exp (x * (2 / r + 1)) * (r + x)⁻¹ * s := by
      change ‖handleFactor (p s) • (p s).2‖ = _
      rw [norm_smul, norm_of_nonneg (handleFactor_pos (hp s)).le, hy, handleFactor, ← hrs,
        show (p s).1 = -x from rfl, neg_neg, sub_neg_eq_add]
    rw [h1]
    have h2 : 1 + x ≤ exp (x * (2 / r + 1)) := by
      refine le_trans ?_ (add_one_le_exp _)
      have : 0 ≤ x * (2 / r) := by positivity
      linarith
    have h3 : (5 * s)⁻¹ ≤ (r + x)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h4 : (1 + x) * (5 * s)⁻¹ * s ≤ exp (x * (2 / r + 1)) * (r + x)⁻¹ * s := by gcongr
    refine le_trans ?_ h4
    rw [mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]
    linarith
  let s := max (√(-h)) (5 * ‖v‖)
  have hs1 : ‖v‖ ≤ ‖(handleMap (p s)).2‖ := by
    have h1 := hbig s (le_max_left _ _) (lt_max_of_lt_right (by positivity))
    have h2 : 5 * ‖v‖ ≤ s := le_max_right _ _
    linarith
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (a := 0) (b := s)
    (le_max_of_le_left (sqrt_nonneg _)) hcont.continuousOn (show ‖v‖ ∈ Icc _ _ from
      ⟨h0.trans_le hv0.le, hs1⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne fun h1 => by
    rw [← h1] at ht'
    exact hv0.ne' (ht'.symm.trans h0)
  refine ⟨p t, neg_lt_zero.2 (hx t), Prod.ext ?_ ?_⟩
  · change ‖(t * ‖v‖⁻¹) • v‖ ^ 2 - (-√(t ^ 2 - h)) ^ 2 = h
    rw [norm_smul, norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv0.ne', mul_one,
      neg_sq, sq_sqrt (by nlinarith)]
    ring
  · have h6 : (handleMap (p t)).2 = (handleFactor (p t) * (t * ‖v‖⁻¹)) • v := smul_smul _ _ _
    have h7 := handleFactor_pos (hp t)
    have h5 : ‖(handleMap (p t)).2‖ = ‖v‖ := ht'
    rw [h6, norm_smul, norm_of_nonneg (by positivity)] at h5
    rw [h6, mul_right_cancel₀ hv0.ne' (h5.trans (one_mul _).symm), one_smul]

theorem norm_snd_handleMap_eq {p : ℝ × F} (hp : p ∈ handleDomain F) : ‖(handleMap p).2‖ =
    exp (-p.1 * (2 / handleRadius p + 1)) * (‖p.2‖ / (handleRadius p - p.1)) := by
  change ‖handleFactor p • p.2‖ = _
  rw [norm_smul, norm_of_nonneg (handleFactor_pos hp).le, handleFactor]
  ring

/-- **The values near the wall** `{x = 0}`: `‖v‖ ≤ e^{2 + |x|}`. -/
theorem norm_snd_handleMap_le {p : ℝ × F} (hp : p.1 < 0) :
    ‖(handleMap p).2‖ ≤ exp (2 - p.1) := by
  have hp' : p ∈ handleDomain F := .inl hp
  have h1 := handleRadius_pos hp'
  have h2 := handleRadius_sq p
  have h3 : ‖p.2‖ ≤ handleRadius p := abs_le_of_sq_le_sq' (by nlinarith) h1.le |>.2
  have h4 : -p.1 ≤ handleRadius p := abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg p.2]) h1.le |>.2
  rw [norm_snd_handleMap_eq hp', ← mul_one (exp (2 - p.1))]
  refine mul_le_mul (exp_le_exp.2 ?_) ((div_le_one (handleRadius_sub_pos hp')).2 (by linarith))
    (div_nonneg (norm_nonneg _) (handleRadius_sub_pos hp').le) (exp_pos _).le
  have h5 : -p.1 * (2 / handleRadius p) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ h1]
    linarith
  linarith

/-- **The values far from the wall**: `|x| ≤ 4 ‖v‖` for `x ≤ -2` and `h ≥ -1`. -/
theorem neg_fst_le {p : ℝ × F} (hp : p.1 ≤ -2) (hh : -1 ≤ (handleMap p).1) :
    -p.1 ≤ 4 * ‖(handleMap p).2‖ := by
  have hp' : p ∈ handleDomain F := .inl (by linarith)
  have h1 := handleRadius_pos hp'
  have h2 := handleRadius_sq p
  have h3 := handleRadius_sub_pos hp'
  have hh' : -1 ≤ ‖p.2‖ ^ 2 - p.1 ^ 2 := hh
  have h4 : -p.1 ≤ 4 / 3 * ‖p.2‖ :=
    abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  have h5 : handleRadius p ≤ 5 / 3 * ‖p.2‖ :=
    abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  rw [norm_snd_handleMap_eq hp']
  have h6 : 1 - p.1 ≤ exp (-p.1 * (2 / handleRadius p + 1)) := by
    refine le_trans ?_ (add_one_le_exp _)
    have : 0 ≤ -p.1 * (2 / handleRadius p) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h7 : 1 / 3 ≤ ‖p.2‖ / (handleRadius p - p.1) := by
    rw [div_le_div_iff₀ (by norm_num) h3]
    linarith
  have h8 : (1 - p.1) * (1 / 3) ≤ _ := mul_le_mul h6 h7 (by norm_num) (exp_pos _).le
  linarith

/-- **The coordinates on the set `{h = 0, x < 0}`.** -/
theorem exists_handleMap_of_zero {v : F} (hv : 8 < ‖v‖) :
    ∃ p : ℝ × F, p.1 < 0 ∧ handleMap p = (0, v) := by
  have h2 : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2' : √2 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hv0 : 0 < ‖v‖ := by linarith
  let a := log (‖v‖ * (1 + √2)) - √2
  have ha : 0 < a := by
    rw [sub_pos, lt_log_iff_exp_lt (by positivity)]
    have h3 : exp √2 < 9 := by
      refine (exp_lt_exp.2 h2').trans ?_
      have h4 := exp_one_lt_d9
      have h5 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos 1]
    nlinarith
  let p : ℝ × F := (-a, (a * ‖v‖⁻¹) • v)
  have hy : ‖p.2‖ = a := by
    change ‖(a * ‖v‖⁻¹) • v‖ = a
    rw [norm_smul, norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv0.ne', mul_one]
  have hp : p ∈ handleDomain F := .inl (neg_lt_zero.2 ha)
  have hr : handleRadius p = √2 * a := by
    rw [handleRadius, hy, show p.1 = -a from rfl, ← sqrt_sq (by positivity : 0 ≤ √2 * a)]
    congr 1
    rw [mul_pow, sq_sqrt (by norm_num)]
    ring
  refine ⟨p, neg_lt_zero.2 ha, Prod.ext ?_ ?_⟩
  · change ‖p.2‖ ^ 2 - (-a) ^ 2 = 0
    rw [hy]
    ring
  · have h5 := norm_snd_handleMap_eq hp
    have h6 : -p.1 * (2 / handleRadius p + 1) = log (‖v‖ * (1 + √2)) := by
      rw [hr, show p.1 = -a from rfl]
      have h7 : 2 / (√2 * a) = √2 / a := by
        rw [div_eq_div_iff (by positivity) ha.ne', ← mul_assoc, mul_self_sqrt (by norm_num)]
      rw [h7]
      change - -a * _ = _
      field_simp
      simp only [a]
      ring
    rw [h6, exp_log (by positivity), hy, hr, show p.1 = -a from rfl] at h5
    have h7 : ‖(handleMap p).2‖ = ‖v‖ := by
      rw [h5, show √2 * a - -a = (1 + √2) * a by ring]
      field_simp
    have h8 : (handleMap p).2 = (handleFactor p * (a * ‖v‖⁻¹)) • v := smul_smul _ _ _
    have h9 := handleFactor_pos hp
    rw [h8, norm_smul, norm_of_nonneg (by positivity)] at h7
    rw [h8, mul_right_cancel₀ hv0.ne' (h7.trans (one_mul _).symm), one_smul]

/-! ### The gauge -/

/-- The convex function `max (-h) (‖v‖ - 8 (1 + h))`. The set `{G > 0}` is glued to a cylinder over
a manifold. -/
def gauge (q : ℝ × F) : ℝ := max (-q.1) (‖q.2‖ - 8 * (1 + q.1))

omit [InnerProductSpace ℝ F] in
theorem continuous_gauge : Continuous (gauge (F := F)) := by
  unfold gauge
  fun_prop

/-- **The set `{G > 0}` is contained in the image** of the half space `{x < 0}`. -/
theorem exists_handleMap_of_gauge {q : ℝ × F} (hq : 0 < gauge q) :
    ∃ p : ℝ × F, p.1 < 0 ∧ handleMap p = q := by
  obtain ⟨h, v⟩ := q
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · exact exists_handleMap_of_neg hh v
  · refine exists_handleMap_of_zero ?_
    rcases lt_max_iff.1 hq with h1 | h1
    · simp at h1
    · simp only [add_zero, mul_one] at h1
      linarith
  · have h1 : 8 * (1 + h) < ‖v‖ := by
      rcases lt_max_iff.1 hq with h1 | h1
      · simp only at h1
        linarith
      · linarith
    obtain ⟨p, hp, hpq⟩ := exists_handleMap_of_pos hh (v := v) (norm_pos_iff.1 (by linarith))
    refine ⟨p, not_le.1 fun hx ↦ ?_, hpq⟩
    have hy : p.2 ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hp
      exact hp.not_ge (sq_nonneg _)
    have h2 := norm_snd_handleMap hy
    have h3 : ‖p.2‖ ^ 2 - p.1 ^ 2 = h := congrArg Prod.fst hpq
    rw [h3, hpq] at h2
    have h4 : levelLog h p.1 ≤ 0 := by
      rw [← levelLog_zero (h := h)]
      exact (strictAntiOn_levelLog (h := h) convex_univ fun x _ => by positivity).antitoneOn
        (mem_univ _) (mem_univ _) hx
    have h5 : ‖v‖ ≤ 1 := h2.trans_le (exp_le_one_iff.2 h4)
    linarith

/-- **The wall is not in the closure**: if a sequence in `{x < 0}` converges to a point with
`x = 0`, then the limit of its images is not in `{G > 0}`. -/
theorem gauge_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → ℝ × F} {p₀ q : ℝ × F}
    (hp : ∀ i, (p i).1 < 0) (h₀ : p₀.1 = 0) (h₁ : Tendsto p l (𝓝 p₀))
    (h₂ : Tendsto (fun i ↦ handleMap (p i)) l (𝓝 q)) : gauge q ≤ 0 := by
  have h3 : Tendsto (fun i ↦ (handleMap (p i)).1) l (𝓝 (‖p₀.2‖ ^ 2 - p₀.1 ^ 2)) :=
    (((continuous_snd.norm.pow 2).sub (continuous_fst.pow 2)).tendsto p₀).comp h₁
  have h4 : q.1 = ‖p₀.2‖ ^ 2 := by
    have := tendsto_nhds_unique ((continuous_fst.tendsto q).comp h₂) h3
    rw [this, h₀]
    ring
  have h5 : ‖q.2‖ ≤ exp (2 - p₀.1) := by
    refine le_of_tendsto_of_tendsto ((continuous_snd.norm.tendsto q).comp h₂)
      (((continuous_const.sub continuous_fst).rexp.tendsto p₀).comp h₁)
      (.of_forall fun i ↦ norm_snd_handleMap_le (hp i))
  have h6 : exp (2 - p₀.1) < 8 := by
    rw [h₀, sub_zero]
    have h4 := exp_one_lt_d9
    have h5 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos 1]
  have h7 : 0 ≤ q.1 := h4 ▸ sq_nonneg _
  exact max_le (by linarith) (by linarith)

end Handle

end TopComb.FixedSetClosing

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Whitney's kink

The model immersion with exactly one transverse double point. On a real inner product space `V`,
for a unit vector `e`, write `v = s e + y` with `s = ⟪e, v⟫` and `y ⟂ e`, and let
`β v = G (2 - ‖v‖²)` with `G = expNegInvGlue` (positive and strictly increasing on `(0, ∞)`, zero
on `(-∞, 0]`). The kink is

  `model e v = (v - c s β(v) e, β(v) e + s β(v) y) ∈ V × V`,  `c = 1 / G 1`.

* `model_of_two_le`: it is the inclusion `v ↦ (v, 0)` for `‖v‖² ≥ 2`;
* `model_eq_model_iff`: its only double point is `model e (-e) = model e e`;
* `injective_fderiv_model`: it is an immersion;
* `injective_coprod_fderiv_model`: the two branches at the double point are transverse: the map
  `(w, w') ↦ D model(-e) w + D model(e) w'` is injective (hence bijective in finite dimensions);
* `norm_model_le`: a bound on the ball of radius `2`.

Its rescaled copies `kinkAt e m l z = (m, 0) + l • model e (l⁻¹ • (z - m))` (`l > 0`) have the
double point `m ∓ l e`, agree with the inclusion off the ball of radius `2 l` about `m`, and have
the same derivatives as the model at the corresponding points.
-/

noncomputable section

open Set Function Real Metric
open scoped ContDiff RealInnerProductSpace

namespace TopComb.StrongWhitney.Kink

/-! ### The profile -/

theorem glue_strictMonoOn : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hy0 : 0 < y := lt_of_le_of_lt hx hxy
  rcases hx.eq_or_lt with rfl | hx0
  · rw [expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos hy0
  · simp only [expNegInvGlue, not_le.2 hx0, not_le.2 hy0, ↓reduceIte]
    exact exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ hy0 hx0).2 hxy))

theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]; exact zero_le_one
  · simp only [expNegInvGlue, not_le.2 hx, ↓reduceIte]
    exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 hx.le))

theorem glue_eq_iff {x y : ℝ} (hx : 0 < expNegInvGlue x) :
    expNegInvGlue x = expNegInvGlue y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hx0 : 0 < x := not_le.1 fun h' => hx.ne' (expNegInvGlue.zero_of_nonpos h')
  have hy0 : 0 < y := not_le.1 fun h' => by
    rw [expNegInvGlue.zero_of_nonpos h'] at h; exact hx.ne' h
  exact glue_strictMonoOn.injOn (mem_Ici.2 hx0.le) (mem_Ici.2 hy0.le) h

theorem hasDerivAt_glue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h : HasDerivAt (fun x : ℝ => exp (-x⁻¹)) (exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have := ((hasDerivAt_inv hx.ne').neg).exp
    simpa [neg_neg] using this
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.2 hy]

theorem deriv_glue_pos {x : ℝ} (hx : 0 < x) : 0 < deriv expNegInvGlue x := by
  rw [(hasDerivAt_glue hx).deriv]
  exact mul_pos (exp_pos _) (inv_pos.2 (pow_pos hx 2))

/-! ### The model -/

section Bump

variable {V : Type*} [NormedAddCommGroup V]

/-- The bump `β v = G (2 - ‖v‖²)`. -/
def bump (v : V) : ℝ := expNegInvGlue (2 - ‖v‖ ^ 2)

/-- The constant `c = 1 / G 1`. -/
def coeff : ℝ := (expNegInvGlue 1)⁻¹

theorem glue_one_pos : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos

theorem coeff_pos : 0 < coeff := inv_pos.2 glue_one_pos

theorem coeff_mul_glue_one : coeff * expNegInvGlue 1 = 1 := inv_mul_cancel₀ glue_one_pos.ne'

theorem bump_nonneg (v : V) : 0 ≤ bump v := expNegInvGlue.nonneg _

theorem bump_le_one (v : V) : bump v ≤ 1 := glue_le_one _

theorem bump_eq_zero_iff {v : V} : bump v = 0 ↔ 2 ≤ ‖v‖ ^ 2 := by
  simp [bump]

theorem bump_pos_iff {v : V} : 0 < bump v ↔ ‖v‖ ^ 2 < 2 := by
  rw [lt_iff_le_and_ne, ← not_le, ← bump_eq_zero_iff]
  exact ⟨fun h => fun h' => h.2 h'.symm, fun h => ⟨bump_nonneg v, fun h' => h h'.symm⟩⟩

end Bump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Its derivative: `Dβ(v) w = G'(2 - ‖v‖²) (-2 ⟪v, w⟫)`. -/
def bumpD (v w : V) : ℝ := deriv expNegInvGlue (2 - ‖v‖ ^ 2) * -(2 * ⟪v, w⟫)

/-- **Whitney's kink** in the direction of the unit vector `e`. -/
def model (e v : V) : V × V :=
  (v - (coeff * (⟪e, v⟫ * bump v)) • e, bump v • e + (⟪e, v⟫ * bump v) • (v - ⟪e, v⟫ • e))

theorem contDiff_bump : ContDiff ℝ ∞ (bump (V := V)) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem fderiv_bump_apply (v w : V) : fderiv ℝ (bump (V := V)) v w = bumpD v w := by
  have h1 := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_sub (2 : ℝ)
  have h2 : HasDerivAt expNegInvGlue (deriv expNegInvGlue (2 - ‖v‖ ^ 2)) (2 - ‖v‖ ^ 2) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h := h2.comp_hasFDerivAt v h1
  rw [show (bump (V := V)) = expNegInvGlue ∘ fun x => 2 - ‖x‖ ^ 2 from rfl, h.fderiv]
  simp [bumpD]

theorem contDiff_model (e : V) : ContDiff ℝ ∞ (model e) := by
  have hs : ContDiff ℝ ∞ (fun v : V => ⟪e, v⟫) := (innerSL ℝ e).contDiff
  unfold model
  refine ContDiff.prodMk ?_ ?_
  · exact contDiff_id.sub ((contDiff_const.mul (hs.mul contDiff_bump)).smul contDiff_const)
  · exact (contDiff_bump.smul contDiff_const).add ((hs.mul contDiff_bump).smul
      (contDiff_id.sub (hs.smul contDiff_const)))

theorem hasFDerivAt_model (e v : V) : HasFDerivAt (model e)
    ((ContinuousLinearMap.id ℝ V - ((coeff • ((⟪e, v⟫ • fderiv ℝ bump v) +
        (bump v • innerSL ℝ e))).smulRight e)).prod
      ((fderiv ℝ bump v).smulRight e +
        ((⟪e, v⟫ * bump v) • (ContinuousLinearMap.id ℝ V - (innerSL ℝ e).smulRight e) +
        ((⟪e, v⟫ • fderiv ℝ bump v) + (bump v • innerSL ℝ e)).smulRight (v - ⟪e, v⟫ • e)))) v := by
  have hb : HasFDerivAt (bump (V := V)) (fderiv ℝ bump v) v :=
    (contDiff_bump.differentiable (by simp) v).hasFDerivAt
  have hs : HasFDerivAt (fun x : V => ⟪e, x⟫) (innerSL ℝ e) v := (innerSL ℝ e).hasFDerivAt
  have hsb : HasFDerivAt (fun x : V => ⟪e, x⟫ * bump x)
      ((⟪e, v⟫ • fderiv ℝ bump v) + (bump v • innerSL ℝ e)) v := hs.mul hb
  have hy : HasFDerivAt (fun x : V => x - ⟪e, x⟫ • e)
      (ContinuousLinearMap.id ℝ V - (innerSL ℝ e).smulRight e) v :=
    (hasFDerivAt_id v).sub (hs.smul_const e)
  refine HasFDerivAt.prodMk ?_ ?_
  · exact (hasFDerivAt_id v).sub ((hsb.const_mul coeff).smul_const e)
  · exact (hb.smul_const e).add (hsb.smul hy)

theorem fderiv_model_apply (e v w : V) : fderiv ℝ (model e) v w =
    (w - (coeff * (⟪e, w⟫ * bump v + ⟪e, v⟫ * bumpD v w)) • e,
      bumpD v w • e + (⟪e, w⟫ * bump v + ⟪e, v⟫ * bumpD v w) • (v - ⟪e, v⟫ • e) +
        (⟪e, v⟫ * bump v) • (w - ⟪e, w⟫ • e)) := by
  rw [(hasFDerivAt_model e v).fderiv]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    innerSL_apply_apply, fderiv_bump_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only <;> module

/-! ### Values -/

variable {e : V}

theorem model_of_two_le {v : V} (hv : 2 ≤ ‖v‖ ^ 2) : model e v = (v, 0) := by
  simp [model, bump_eq_zero_iff.2 hv]

theorem inner_sub_smul (he : ‖e‖ = 1) (v : V) : ⟪e, v - ⟪e, v⟫ • e⟫ = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem norm_sq_eq (he : ‖e‖ = 1) (v : V) : ‖v‖ ^ 2 = ⟪e, v⟫ ^ 2 + ‖v - ⟪e, v⟫ • e‖ ^ 2 := by
  have h : v = ⟪e, v⟫ • e + (v - ⟪e, v⟫ • e) := by abel
  conv_lhs => rw [h]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, he, real_inner_comm e, inner_sub_smul he]
  simp only [conj_trivial]
  ring

theorem inner_self_unit (he : ‖e‖ = 1) : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he]; norm_num

omit [InnerProductSpace ℝ V] in
theorem bump_unit (he : ‖e‖ = 1) : bump e = expNegInvGlue 1 := by
  simp [bump, he]; norm_num

omit [InnerProductSpace ℝ V] in
theorem bump_neg_unit (he : ‖e‖ = 1) : bump (-e) = expNegInvGlue 1 := by
  simp [bump, he]; norm_num

theorem model_neg (he : ‖e‖ = 1) : model e (-e) = model e e := by
  have h1 : coeff * (1 * expNegInvGlue 1) = 1 := by rw [one_mul, coeff_mul_glue_one]
  have h2 : coeff * (-1 * expNegInvGlue 1) = -1 := by
    rw [neg_one_mul, mul_neg, coeff_mul_glue_one]
  simp only [model, bump_unit he, bump_neg_unit he, inner_neg_right, inner_self_unit he, h1, h2]
  refine Prod.ext ?_ ?_ <;> simp only <;> module

theorem inner_fst (he : ‖e‖ = 1) (v : V) :
    ⟪e, (model e v).1⟫ = ⟪e, v⟫ - coeff * (⟪e, v⟫ * bump v) := by
  simp [model, inner_sub_right, inner_smul_right, he]

theorem inner_snd (he : ‖e‖ = 1) (v : V) : ⟪e, (model e v).2⟫ = bump v := by
  simp only [model, inner_add_right, inner_smul_right, inner_self_unit he, inner_sub_smul he]
  ring

theorem perp_fst (he : ‖e‖ = 1) (v : V) :
    (model e v).1 - ⟪e, (model e v).1⟫ • e = v - ⟪e, v⟫ • e := by
  rw [inner_fst he]; simp only [model]; module

theorem perp_snd (he : ‖e‖ = 1) (v : V) :
    (model e v).2 - ⟪e, (model e v).2⟫ • e = (⟪e, v⟫ * bump v) • (v - ⟪e, v⟫ • e) := by
  rw [inner_snd he]; simp only [model]; module

/-- **The only double point** of the kink is `model e (-e) = model e e`. -/
theorem model_eq_model_iff (he : ‖e‖ = 1) {v w : V} :
    model e v = model e w ↔ v = w ∨ (v = -e ∧ w = e) ∨ (v = e ∧ w = -e) := by
  refine ⟨fun h => ?_, ?_⟩
  · have i1 := congrArg (fun x => ⟪e, x.1⟫) h
    have i2 := congrArg (fun x => ⟪e, x.2⟫) h
    have hy := congrArg (fun x => x.1 - ⟪e, x.1⟫ • e) h
    have h4 := congrArg (fun x => x.2 - ⟪e, x.2⟫ • e) h
    simp only [perp_fst he, perp_snd he] at hy h4
    simp only [inner_fst he, inner_snd he] at i1 i2
    rw [← i2, ← hy] at h4
    have hvw : ⟪e, v⟫ = ⟪e, w⟫ → v = w := fun hst => by
      calc v = ⟪e, v⟫ • e + (v - ⟪e, v⟫ • e) := by abel
        _ = ⟪e, w⟫ • e + (w - ⟪e, w⟫ • e) := by rw [hy, hst]
        _ = w := by abel
    rcases (bump_nonneg v).eq_or_lt with hb0 | hbpos
    · left
      refine hvw ?_
      rw [← i2, ← hb0] at i1
      simpa using i1
    have hn : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
      have := (glue_eq_iff (x := 2 - ‖v‖ ^ 2) hbpos).1 i2
      linarith
    have hsq : ⟪e, v⟫ ^ 2 = ⟪e, w⟫ ^ 2 := by
      have h5 := norm_sq_eq he v
      have h6 := norm_sq_eq he w
      rw [hy] at h5
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hst | hst
    · exact Or.inl (hvw hst)
    rcases eq_or_ne ⟪e, v⟫ 0 with hs0 | hs0
    · exact Or.inl (hvw (by linarith))
    right
    have ht : ⟪e, w⟫ = -⟪e, v⟫ := by linarith
    have hy0 : v - ⟪e, v⟫ • e = 0 := by
      have h5 : ((⟪e, v⟫ - ⟪e, w⟫) * bump v) • (v - ⟪e, v⟫ • e) = 0 := by
        rw [sub_mul, sub_smul, h4, sub_self]
      rcases smul_eq_zero.1 h5 with h | h
      · exfalso
        rcases mul_eq_zero.1 h with h' | h'
        · exact hs0 (by linarith)
        · exact hbpos.ne' h'
      · exact h
    have hcb : coeff * bump v = 1 := by
      rw [← i2, ht] at i1
      have h5 : (2 * ⟪e, v⟫) * (1 - coeff * bump v) = 0 := by linear_combination i1
      rcases mul_eq_zero.1 h5 with h' | h'
      · exact absurd (by linarith : ⟪e, v⟫ = 0) hs0
      · linarith
    have hb1 : bump v = expNegInvGlue 1 :=
      mul_left_cancel₀ coeff_pos.ne' (hcb.trans coeff_mul_glue_one.symm)
    have hv1 : ‖v‖ ^ 2 = 1 := by
      have := (glue_eq_iff (x := 2 - ‖v‖ ^ 2) hbpos).1 hb1
      linarith
    have hs1 : ⟪e, v⟫ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_eq he v, hy0, norm_zero] at hv1
      linarith
    have hw0 : w = -⟪e, v⟫ • e := by
      rw [← ht]; exact sub_eq_zero.1 (hy ▸ hy0)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs1 with h1 | h1
    · right
      refine ⟨?_, ?_⟩
      · calc v = ⟪e, v⟫ • e := sub_eq_zero.1 hy0
          _ = e := by rw [h1, one_smul]
      · rw [hw0, h1, neg_smul, one_smul]
    · left
      refine ⟨?_, ?_⟩
      · calc v = ⟪e, v⟫ • e := sub_eq_zero.1 hy0
          _ = -e := by rw [h1, neg_smul, one_smul]
      · rw [hw0, h1, neg_neg, one_smul]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact model_neg he
    · exact (model_neg he).symm

/-! ### Derivatives -/

/-- **The kink is an immersion.** -/
theorem injective_fderiv_model (he : ‖e‖ = 1) (v : V) : Injective (fderiv ℝ (model e) v) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [fderiv_model_apply] at hw
  have hee := inner_self_unit he
  obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 hw
  simp only [Prod.fst_zero, Prod.snd_zero] at hw1 hw2
  have hw' : w = (coeff * (⟪e, w⟫ * bump v + ⟪e, v⟫ * bumpD v w)) • e := sub_eq_zero.1 hw1
  have hσ : ⟪e, w⟫ = coeff * (⟪e, w⟫ * bump v + ⟪e, v⟫ * bumpD v w) := by
    conv_lhs => rw [hw']
    rw [inner_smul_right, hee, mul_one]
  have hwe : w = ⟪e, w⟫ • e := by rw [hσ]; exact hw'
  have hperp : w - ⟪e, w⟫ • e = 0 := by rw [← hwe, sub_self]
  rw [hperp, smul_zero, add_zero] at hw2
  have hD : bumpD v w = 0 := by
    have := congrArg (fun x => ⟪e, x⟫) hw2
    simpa only [inner_add_right, inner_smul_right, hee, inner_sub_smul he, mul_zero, add_zero,
      mul_one, inner_zero_right] using this
  rw [hD, zero_smul, zero_add, mul_zero, add_zero] at hw2
  rw [hD, mul_zero, add_zero] at hσ
  by_contra hw0
  have hσ0 : ⟪e, w⟫ ≠ 0 := fun h => hw0 (by rw [hwe, h, zero_smul])
  have hcb : coeff * bump v = 1 := by
    have h5 : ⟪e, w⟫ * (1 - coeff * bump v) = 0 := by linear_combination hσ
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h hσ0
    · linarith
  have hb1 : bump v = expNegInvGlue 1 :=
    mul_left_cancel₀ coeff_pos.ne' (hcb.trans coeff_mul_glue_one.symm)
  have hbpos : 0 < bump v := hb1 ▸ glue_one_pos
  have hlt : 0 < 2 - ‖v‖ ^ 2 := by
    have := bump_pos_iff.1 hbpos
    linarith
  have hvw : ⟪v, w⟫ = 0 := by
    unfold bumpD at hD
    rcases mul_eq_zero.1 hD with h | h
    · exact absurd h (deriv_glue_pos hlt).ne'
    · linarith
  have hs0 : ⟪e, v⟫ = 0 := by
    have h5 : ⟪v, w⟫ = ⟪e, w⟫ * ⟪e, v⟫ := by
      conv_lhs => rw [hwe]
      rw [inner_smul_right, real_inner_comm e v]
    rw [h5] at hvw
    rcases mul_eq_zero.1 hvw with h | h
    · exact absurd h hσ0
    · exact h
  have hy0 : v - ⟪e, v⟫ • e = 0 := by
    rcases smul_eq_zero.1 hw2 with h | h
    · exact absurd h (mul_ne_zero hσ0 hbpos.ne')
    · exact h
  have hv0 : v = 0 := by rw [hs0, zero_smul, sub_zero] at hy0; exact hy0
  rw [hv0] at hb1
  have h2 : expNegInvGlue 2 = expNegInvGlue 1 := by simpa [bump] using hb1
  have := (glue_eq_iff (expNegInvGlue.pos_of_pos two_pos)).1 h2
  norm_num at this

theorem bumpD_unit (he : ‖e‖ = 1) (w : V) :
    bumpD e w = -(2 * deriv expNegInvGlue 1 * ⟪e, w⟫) := by
  simp only [bumpD, he]; norm_num; ring

theorem bumpD_neg_unit (he : ‖e‖ = 1) (w : V) :
    bumpD (-e) w = 2 * deriv expNegInvGlue 1 * ⟪e, w⟫ := by
  simp only [bumpD, norm_neg, he, inner_neg_left]; norm_num; ring

theorem fderiv_model_unit_apply (he : ‖e‖ = 1) (w : V) : fderiv ℝ (model e) e w =
    ((w - ⟪e, w⟫ • e) + (2 * coeff * deriv expNegInvGlue 1 * ⟪e, w⟫) • e,
      (-(2 * deriv expNegInvGlue 1 * ⟪e, w⟫)) • e + expNegInvGlue 1 • (w - ⟪e, w⟫ • e)) := by
  have hcg := coeff_mul_glue_one
  rw [fderiv_model_apply, bumpD_unit he, bump_unit he, inner_self_unit he]
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination (norm := module) (-⟪e, w⟫) • hcg • e
  · simp only
    module

theorem fderiv_model_neg_unit_apply (he : ‖e‖ = 1) (w : V) : fderiv ℝ (model e) (-e) w =
    ((w - ⟪e, w⟫ • e) + (2 * coeff * deriv expNegInvGlue 1 * ⟪e, w⟫) • e,
      (2 * deriv expNegInvGlue 1 * ⟪e, w⟫) • e - expNegInvGlue 1 • (w - ⟪e, w⟫ • e)) := by
  have hcg := coeff_mul_glue_one
  rw [fderiv_model_apply, bumpD_neg_unit he, bump_neg_unit he, inner_neg_right,
    inner_self_unit he]
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination (norm := module) (-⟪e, w⟫) • hcg • e
  · simp only
    module

/-- **Transversality at the double point**: `(w, w') ↦ D model(-e) w + D model(e) w'` is
injective. -/
theorem injective_coprod_fderiv_model (he : ‖e‖ = 1) :
    Injective ((fderiv ℝ (model e) (-e)).coprod (fderiv ℝ (model e) e)) := by
  refine (injective_iff_map_eq_zero _).2 fun x h => ?_
  obtain ⟨w, w'⟩ := x
  rw [ContinuousLinearMap.coprod_apply, fderiv_model_neg_unit_apply he,
    fderiv_model_unit_apply he] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hee := inner_self_unit he
  have hg : 0 < deriv expNegInvGlue 1 := deriv_glue_pos one_pos
  have hc := coeff_pos
  have hb := glue_one_pos
  have i1 := congrArg (fun x => ⟪e, x⟫) h1
  have i2 := congrArg (fun x => ⟪e, x⟫) h2
  simp only [inner_add_right, inner_sub_right, inner_smul_right, hee, inner_sub_smul he,
    inner_zero_right, mul_one, mul_zero, sub_zero, add_zero, zero_add] at i1 i2
  have hcg : 0 < 2 * coeff * deriv expNegInvGlue 1 := by positivity
  have hs : ⟪e, w⟫ + ⟪e, w'⟫ = 0 := by
    have : (2 * coeff * deriv expNegInvGlue 1) * (⟪e, w⟫ + ⟪e, w'⟫) = 0 := by
      linear_combination i1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcg.ne'
    · exact h
  have hs' : ⟪e, w⟫ - ⟪e, w'⟫ = 0 := by
    have : (2 * deriv expNegInvGlue 1) * (⟪e, w⟫ - ⟪e, w'⟫) = 0 := by
      linear_combination i2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have hσ : ⟪e, w⟫ = 0 := by linarith
  have hσ' : ⟪e, w'⟫ = 0 := by linarith
  rw [hσ, hσ'] at h1 h2
  simp only [zero_smul, sub_zero, mul_zero, add_zero] at h1 h2
  have h3 : (2 * expNegInvGlue 1) • w = 0 := by
    linear_combination (norm := module) expNegInvGlue 1 • h1 - h2
  rcases smul_eq_zero.1 h3 with h | h
  · exact absurd h (by positivity)
  · have h4 : w' = 0 := by rw [h, zero_add] at h1; exact h1
    rw [h, h4]; rfl

theorem bijective_coprod_fderiv_model [FiniteDimensional ℝ V] (he : ‖e‖ = 1) :
    Bijective ((fderiv ℝ (model e) (-e)).coprod (fderiv ℝ (model e) e)) := by
  have hinj := injective_coprod_fderiv_model he
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((fderiv ℝ (model e) (-e)).coprod
    (fderiv ℝ (model e) e) : V × V →ₗ[ℝ] V × V))).1 hinj⟩

/-! ### A bound -/

theorem norm_model_le (he : ‖e‖ = 1) {v : V} (hv : ‖v‖ ≤ 2) :
    ‖model e v‖ ≤ 11 + 2 * coeff := by
  have hs : |⟪e, v⟫| ≤ 2 := (abs_real_inner_le_norm e v).trans (by rw [he, one_mul]; exact hv)
  have hb0 := bump_nonneg v
  have hb1 := bump_le_one v
  have hc := coeff_pos
  have hsb : |⟪e, v⟫ * bump v| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hb0]
    nlinarith [abs_nonneg ⟪e, v⟫]
  have hy : ‖v - ⟪e, v⟫ • e‖ ≤ 4 := (norm_sub_le _ _).trans (by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]; linarith)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · calc ‖v - (coeff * (⟪e, v⟫ * bump v)) • e‖
          ≤ ‖v‖ + ‖(coeff * (⟪e, v⟫ * bump v)) • e‖ := norm_sub_le _ _
      _ = ‖v‖ + coeff * |⟪e, v⟫ * bump v| := by
          rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
      _ ≤ 11 + 2 * coeff := by nlinarith
  · calc ‖bump v • e + (⟪e, v⟫ * bump v) • (v - ⟪e, v⟫ • e)‖
          ≤ ‖bump v • e‖ + ‖(⟪e, v⟫ * bump v) • (v - ⟪e, v⟫ • e)‖ := norm_add_le _ _
      _ = bump v + |⟪e, v⟫ * bump v| * ‖v - ⟪e, v⟫ • e‖ := by
          rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hb0]
      _ ≤ 11 + 2 * coeff := by
          nlinarith [norm_nonneg (v - ⟪e, v⟫ • e), abs_nonneg (⟪e, v⟫ * bump v)]

/-! ### Rescaled kinks -/

/-- The kink with double point `m ∓ l e`, supported in the ball of radius `2 l` about `m`. -/
def kinkAt (e m : V) (l : ℝ) (z : V) : V × V := (m, 0) + l • model e (l⁻¹ • (z - m))

variable {m : V} {l : ℝ}

theorem kinkAt_of_le (hl : 0 < l) {z : V} (hz : 2 * l ^ 2 ≤ ‖z - m‖ ^ 2) :
    kinkAt e m l z = (z, 0) := by
  have h : 2 ≤ ‖l⁻¹ • (z - m)‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hl.le, inv_pow,
      le_inv_mul_iff₀ (pow_pos hl 2)]
    linarith
  rw [kinkAt, model_of_two_le h]
  refine Prod.ext ?_ ?_
  · simp [smul_smul, mul_inv_cancel₀ hl.ne']
  · simp

theorem contDiff_kinkAt (e m : V) (l : ℝ) : ContDiff ℝ ∞ (kinkAt e m l) :=
  contDiff_const.add (((contDiff_model e).comp
    ((contDiff_id.sub contDiff_const).const_smul l⁻¹)).const_smul l)

theorem fderiv_kinkAt (hl : l ≠ 0) (z : V) :
    fderiv ℝ (kinkAt e m l) z = fderiv ℝ (model e) (l⁻¹ • (z - m)) := by
  have hin : HasFDerivAt (fun z : V => l⁻¹ • (z - m)) (l⁻¹ • ContinuousLinearMap.id ℝ V) z :=
    ((hasFDerivAt_id z).sub_const m).const_smul l⁻¹
  have hm : HasFDerivAt (model e) (fderiv ℝ (model e) (l⁻¹ • (z - m))) (l⁻¹ • (z - m)) :=
    ((contDiff_model e).differentiable (by simp) _).hasFDerivAt
  have h : HasFDerivAt (kinkAt e m l) _ z := ((hm.comp z hin).const_smul l).const_add (m, 0)
  rw [h.fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  simp [smul_smul, mul_inv_cancel₀ hl]

theorem smul_sub_eq_iff (hl : l ≠ 0) {z u : V} : l⁻¹ • (z - m) = u ↔ z = m + l • u := by
  constructor
  · rintro rfl; rw [smul_smul, mul_inv_cancel₀ hl, one_smul]; abel
  · rintro rfl; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- The only double point of `kinkAt e m l` is `m - l e`, `m + l e`. -/
theorem kinkAt_eq_kinkAt_iff (he : ‖e‖ = 1) (hl : l ≠ 0) {z z' : V} :
    kinkAt e m l z = kinkAt e m l z' ↔
      z = z' ∨ (z = m - l • e ∧ z' = m + l • e) ∨ (z = m + l • e ∧ z' = m - l • e) := by
  have hA : ∀ z z' : V, l⁻¹ • (z - m) = l⁻¹ • (z' - m) ↔ z = z' := fun z z' => by
    rw [(smul_right_injective V (inv_ne_zero hl)).eq_iff, sub_left_inj]
  have hneg : ∀ z : V, l⁻¹ • (z - m) = -e ↔ z = m - l • e := fun z => by
    rw [smul_sub_eq_iff hl, smul_neg, sub_eq_add_neg]
  have hpos : ∀ z : V, l⁻¹ • (z - m) = e ↔ z = m + l • e := fun z => smul_sub_eq_iff hl
  rw [kinkAt, kinkAt, add_right_inj, (smul_right_injective (V × V) hl).eq_iff,
    model_eq_model_iff he, hA, hneg, hneg, hpos, hpos]

theorem kinkAt_sub (he : ‖e‖ = 1) (hl : l ≠ 0) :
    kinkAt e m l (m - l • e) = kinkAt e m l (m + l • e) :=
  (kinkAt_eq_kinkAt_iff he hl).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem smul_sub_sub (hl : l ≠ 0) : l⁻¹ • (m - l • e - m) = -e := by
  rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hl, one_smul]

theorem smul_add_sub (hl : l ≠ 0) : l⁻¹ • (m + l • e - m) = e := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- Off the ball of radius `2 l` about `m` the rescaled kink is the inclusion; on it, it stays
within `(11 + 2c) l` of `(m, 0)`. -/
theorem kinkAt_eq_or_norm_le (he : ‖e‖ = 1) (hl : 0 < l) (z : V) :
    kinkAt e m l z = (z, 0) ∨
      (‖z - m‖ < 2 * l ∧ ‖kinkAt e m l z - (m, 0)‖ ≤ (11 + 2 * coeff) * l) := by
  by_cases hz : 2 * l ^ 2 ≤ ‖z - m‖ ^ 2
  · exact Or.inl (kinkAt_of_le hl hz)
  · right
    have hlt : ‖z - m‖ < 2 * l := by
      nlinarith [norm_nonneg (z - m)]
    refine ⟨hlt, ?_⟩
    have hv : ‖l⁻¹ • (z - m)‖ ≤ 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
      linarith
    rw [kinkAt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_model_le he hv) hl.le

end TopComb.StrongWhitney.Kink

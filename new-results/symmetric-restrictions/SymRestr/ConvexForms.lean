module

public import SymRestr.Products
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Forms near a power of the norm

Let `r ≥ 1`. All forms `P` of degree `2r` in a neighborhood of the form `y ↦ |y|²ʳ` on a Euclidean
space `V` are strictly convex functions which are positive outside `0`
(`SymRestr.eventually_strictConvexOn`). So the sublevel set `{P ≤ 1}` is a strictly convex body with
`0` in its interior, and it has a smooth boundary, since `P` is smooth and has no critical points
with value `1` (`SymRestr.eventually_isSmoothConvexBody`).
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace SymRestr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}

/-- A form is a smooth function. -/
theorem Form.contDiff (Q : Form V d) {n : WithTop ℕ∞} : ContDiff ℝ n fun y => Q y := by
  obtain ⟨M, hM⟩ := mem_formSpace_iff.1 Q.2
  rw [show (fun y => Q y) = fun y => M fun _ => y from funext hM]
  exact M.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

/-- The second derivative of the form `P` at `y` in the direction `v`. -/
def hess (P : Form V d) (y v : V) : ℝ := fderiv ℝ (fderiv ℝ fun y => P y) y v v

theorem differentiable_fderiv_form (P : Form V d) : Differentiable ℝ (fderiv ℝ fun y => P y) :=
  (P.contDiff.fderiv_right (m := 1) (n := 2) le_rfl).differentiable one_ne_zero

theorem continuous_hess (P : Form V d) : Continuous fun p : V × V => hess P p.1 p.2 := by
  have h : Continuous (fderiv ℝ (fderiv ℝ fun y => P y)) :=
    ((P.contDiff.fderiv_right (m := 1) (n := 2) le_rfl).fderiv_right (m := 0) le_rfl).continuous
  exact ((h.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd

theorem hess_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (P : ι → Form V d) (y v : V) :
    hess (∑ i ∈ s, c i • P i) y v = ∑ i ∈ s, c i * hess (P i) y v := by
  let L : Form V d →ₗ[ℝ] ℝ :=
    { toFun := fun P => hess P y v
      map_add' := fun P Q => by
        have h1 : (fderiv ℝ fun y => (P + Q) y) =
            fun y => fderiv ℝ (fun y => P y) y + fderiv ℝ (fun y => Q y) y :=
          funext fun y => fderiv_fun_add (P.contDiff.differentiable one_ne_zero y)
            (Q.contDiff.differentiable one_ne_zero y)
        rw [hess, h1, fderiv_fun_add (differentiable_fderiv_form P y)
          (differentiable_fderiv_form Q y)]
        rfl
      map_smul' := fun c P => by
        have h1 : (fderiv ℝ fun y => (c • P) y) = fun y => c • fderiv ℝ (fun y => P y) y :=
          funext fun y => fderiv_const_mul (P.contDiff.differentiable one_ne_zero y) c
        rw [hess, h1, fderiv_fun_const_smul (differentiable_fderiv_form P y)]
        rfl }
  change L _ = ∑ i ∈ s, c i * L (P i)
  rw [map_sum]
  simp

/-- The second derivative depends continuously on the form, the point and the direction. -/
theorem continuous_hess_uncurry [FiniteDimensional ℝ V] :
    Continuous fun p : Form V d × V × V => hess p.1 p.2.1 p.2.2 := by
  let b := finBasis ℝ (Form V d)
  have h (p : Form V d × V × V) :
      hess p.1 p.2.1 p.2.2 = ∑ j, b.equivFun p.1 j * hess (b j) p.2.1 p.2.2 := by
    conv_lhs => rw [← b.sum_equivFun p.1]
    exact hess_sum _ _ _ _ _
  simp only [h]
  refine continuous_finsetSum _ fun j _ => .mul ?_ ((continuous_hess (b j)).comp continuous_snd)
  exact ((continuous_apply j).comp
    (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap)).comp continuous_fst

theorem hasDerivAt_line (y v : V) (t : ℝ) : HasDerivAt (fun t : ℝ => y + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add y

theorem deriv_line (P : Form V d) (y v : V) :
    deriv (fun t : ℝ => P (y + t • v)) = fun t => fderiv ℝ (fun y => P y) (y + t • v) v :=
  funext fun t => ((P.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_line y v t)).deriv

/-- The second derivative of `P` along a line. -/
theorem deriv2_line (P : Form V d) (y v : V) (t : ℝ) :
    deriv^[2] (fun t : ℝ => P (y + t • v)) t = hess P (y + t • v) v := by
  rw [Function.iterate_succ_apply, Function.iterate_one, deriv_line]
  exact (((differentiable_fderiv_form P _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_line y v t)).clm_apply (hasDerivAt_const t v)).deriv.trans (by simp [hess])

theorem hess_smul_right (P : Form V d) (y v : V) (c : ℝ) :
    hess P y (c • v) = c ^ 2 * hess P y v := by
  simp only [hess, map_smul, smul_apply, smul_eq_mul]
  ring

theorem hess_smul (P : Form V d) (y v : V) (c : ℝ) :
    hess P (c • y) (c • v) = c ^ d * hess P y v := by
  have h (y v : V) := deriv2_line P y v 0
  simp only [zero_smul, add_zero] at h
  rw [← h, ← h]
  have : (fun t : ℝ => P (c • y + t • c • v)) = fun t => c ^ d * P (y + t • v) := by
    funext t
    rw [smul_comm t c v, ← smul_add, P.apply_smul]
  rw [this]
  change deriv (deriv _) 0 = _ * deriv (deriv _) 0
  rw [deriv_const_mul_field', deriv_const_mul_field]

/-- If the second derivatives of `P` are positive on unit vectors, they are positive at all nonzero
vectors in all nonzero directions. -/
theorem hess_pos {P : Form V d} (h : ∀ y v : V, ‖y‖ = 1 → ‖v‖ = 1 → 0 < hess P y v) {y v : V}
    (hy : y ≠ 0) (hv : v ≠ 0) : 0 < hess P y v := by
  have hy' := norm_pos_iff.2 hy
  have hv' := norm_pos_iff.2 hv
  have h1 : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hy'.ne', one_smul]
  have h2 : v = ‖y‖ • ((‖y‖⁻¹ * ‖v‖) • (‖v‖⁻¹ • v)) := by
    rw [smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hy'.ne', one_mul,
      mul_inv_cancel₀ hv'.ne', one_smul]
  rw [h1, h2, hess_smul, hess_smul_right]
  have := h (‖y‖⁻¹ • y) (‖v‖⁻¹ • v) (by simp [norm_smul, hy'.ne']) (by simp [norm_smul, hv'.ne'])
  positivity

theorem hess_roundForm_pos [FiniteDimensional ℝ V] {r : ℕ} (hr : r ≠ 0) (y v : V) (hy : ‖y‖ = 1)
    (hv : ‖v‖ = 1) : 0 < hess (roundForm V r) y v := by
  have h := deriv2_line (roundForm V r) y v 0
  simp only [zero_smul, add_zero] at h
  rw [← h]
  set a : ℝ := inner ℝ y v
  have h1 : (fun t : ℝ => roundForm V r (y + t • v)) = fun t => (1 + 2 * a * t + t ^ 2) ^ r := by
    funext t
    rw [roundForm_apply, pow_mul, norm_add_sq_real, inner_smul_right, norm_smul, hy, hv]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, one_pow]
    ring_nf
    rfl
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => 1 + 2 * a * t + t ^ 2) (2 * a + 2 * t) t := by
    have := (((hasDerivAt_id t).const_mul (2 * a)).const_add 1).add (hasDerivAt_pow 2 t)
    convert this using 1
    · rfl
    · simp
  have h3 : deriv (fun t : ℝ => (1 + 2 * a * t + t ^ 2) ^ r) =
      fun t => r * (1 + 2 * a * t + t ^ 2) ^ (r - 1) * (2 * a + 2 * t) :=
    funext fun t => ((h2 t).pow r).deriv
  have h4 : HasDerivAt (fun t : ℝ => 2 * a + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * a)
  have h5 := ((((h2 0).pow (r - 1)).const_mul (r : ℝ)).mul h4).deriv
  rw [h1, Function.iterate_succ_apply, Function.iterate_one, h3]
  refine lt_of_lt_of_eq ?_ h5.symm
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  simp
  nlinarith [mul_nonneg (mul_nonneg hr'.le (Nat.cast_nonneg (α := ℝ) (r - 1))) (sq_nonneg a)]

/-- A form of even degree with positive second derivatives on unit vectors, which is positive on
unit vectors, is a strictly convex function. -/
theorem strictConvexOn_of_hess_pos {P : Form V d} (hd : Even d) (hd0 : d ≠ 0)
    (h : ∀ y v : V, ‖y‖ = 1 → ‖v‖ = 1 → 0 < hess P y v) (hP : ∀ y ≠ 0, 0 < P y) :
    StrictConvexOn ℝ univ fun y => P y := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hv : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  by_cases h0 : ∃ t : ℝ, x + t • (y - x) = 0
  · obtain ⟨t, ht⟩ := h0
    set v := y - x
    have hx : x = (-t) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ht
    have hy : y = (1 - t) • v := by
      rw [sub_smul, one_smul, sub_eq_add_neg, ← neg_smul, ← hx]
      exact (sub_add_cancel y x).symm
    have hs := (hd.strictConvexOn_pow hd0).2 (mem_univ (-t)) (mem_univ (1 - t))
      (by intro h; linarith) ha hb hab
    simp only [smul_eq_mul] at hs ⊢
    rw [hx, hy, smul_smul, smul_smul, ← add_smul, P.apply_smul, P.apply_smul, P.apply_smul]
    nlinarith [mul_lt_mul_of_pos_right hs (hP v hv)]
  · push Not at h0
    have hs := strictConvexOn_univ_of_deriv2_pos (f := fun t : ℝ => P (x + t • (y - x)))
      (P.continuous_coe.comp (by fun_prop)) fun t => by
        rw [deriv2_line]
        exact hess_pos h (h0 t) hv
    have h2 := hs.2 (mem_univ (0 : ℝ)) (mem_univ 1) zero_ne_one ha hb hab
    have h3 : a • x + b • y = x + (a • (0 : ℝ) + b • (1 : ℝ)) • (y - x) := by
      rw [← eq_sub_iff_add_eq] at hab
      rw [hab]
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, smul_sub, sub_smul, one_smul]
      abel
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h2
    exact h3 ▸ h2

variable [FiniteDimensional ℝ V]

/-- The forms of degree `2r` near `|y|²ʳ` are strictly convex and positive outside `0`. -/
theorem eventually_strictConvexOn {r : ℕ} (hr : r ≠ 0) :
    ∀ᶠ P in 𝓝 (roundForm V r), StrictConvexOn ℝ univ (fun y => P y) ∧ ∀ y ≠ 0, 0 < P y := by
  have hc : IsCompact (Metric.sphere (0 : V) 1) :=
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    isCompact_sphere _ _
  have h1 : ∀ᶠ P in 𝓝 (roundForm V r), ∀ p ∈ Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1,
      0 < hess P p.1 p.2 := by
    refine (hc.prod hc).eventually_forall_of_forall_eventually fun p hp => ?_
    refine (continuous_hess_uncurry.tendsto (roundForm V r, p)).eventually (lt_mem_nhds ?_)
    exact hess_roundForm_pos hr _ _ (by simpa using hp.1) (by simpa using hp.2)
  have h2 : ∀ᶠ P in 𝓝 (roundForm V r), ∀ y ∈ Metric.sphere (0 : V) 1, 0 < P y := by
    refine hc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hcont : Continuous fun p : Form V (2 * r) × V => p.1 p.2 :=
      ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    refine (hcont.tendsto (roundForm V r, y)).eventually (lt_mem_nhds ?_)
    rw [roundForm_apply, mem_sphere_zero_iff_norm.1 hy]
    simp
  filter_upwards [h1, h2] with P hP1 hP2
  have hpos (y : V) (hy : y ≠ 0) : 0 < P y := by
    have hy' := norm_pos_iff.2 hy
    have h : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hy'.ne', one_smul]
    rw [h, P.apply_smul]
    exact mul_pos (pow_pos hy' _) (hP2 _ (by simp [norm_smul, hy'.ne']))
  exact ⟨strictConvexOn_of_hess_pos (even_two_mul r) (by omega)
    (fun y v hy hv => hP1 (y, v) ⟨by simpa using hy, by simpa using hv⟩) hpos, hpos⟩

/-- The sublevel set `{P ≤ 1}` of the form `P` is a **smooth strictly convex body**: it is compact
and strictly convex with `0` in its interior, and the smooth function `P` has no critical points
with value `1`, so that the boundary `{P = 1}` is a smooth hypersurface. -/
structure IsSmoothConvexBody (P : Form V d) : Prop where
  isCompact : IsCompact {y | P y ≤ 1}
  strictConvex : StrictConvex ℝ {y | P y ≤ 1}
  zero_mem_interior : (0 : V) ∈ interior {y | P y ≤ 1}
  frontier_eq : frontier {y | P y ≤ 1} = {y | P y = 1}
  fderiv_ne_zero : ∀ y, P y = 1 → fderiv ℝ (fun y => P y) y ≠ 0

omit [FiniteDimensional ℝ V] in
/-- **Euler's identity.** -/
theorem fderiv_form_self (P : Form V d) (y : V) : fderiv ℝ (fun y => P y) y y = d * P y := by
  have h1 := congrFun (deriv_line P y y) 0
  simp only [zero_smul, add_zero] at h1
  rw [← h1]
  have h2 : (fun t : ℝ => P (y + t • y)) = fun t => (1 + t) ^ d * P y := by
    funext t
    rw [← P.apply_smul, add_smul, one_smul]
  rw [h2]
  have h3 := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow d).mul_const (P y)).deriv
  simpa using h3

theorem isSmoothConvexBody_of_strictConvexOn {P : Form V d} (hd : d ≠ 0)
    (h : StrictConvexOn ℝ univ fun y => P y) (hpos : ∀ y ≠ 0, 0 < P y) : IsSmoothConvexBody P := by
  have hlt : {y | P y < 1} ⊆ interior {y | P y ≤ 1} :=
    interior_maximal (fun y (hy : P y < 1) => (hy.le : P y ≤ 1))
      (isOpen_lt P.continuous_coe continuous_const)
  have h0 : P 0 = 0 := by simpa [hd] using P.apply_smul 0 (0 : V)
  have hcrit (y : V) (hy : P y = 1) : fderiv ℝ (fun y => P y) y ≠ 0 := fun h => by
    have := fderiv_form_self P y
    rw [h, hy] at this
    exact hd (by simpa using this.symm)
  have hint : interior {y | P y ≤ 1} = {y | P y < 1} := by
    refine Subset.antisymm (fun y hy => ?_) hlt
    refine lt_of_le_of_ne (show P y ≤ 1 from interior_subset hy) fun h1 => ?_
    have hmax : IsLocalMax (fun y => P y) y := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hy] with z hz
      exact h1 ▸ hz
    exact hcrit y h1 hmax.fderiv_eq_zero
  have hclosed : IsClosed {y | P y ≤ 1} := isClosed_le P.continuous_coe continuous_const
  refine ⟨?_, fun x hx y hy hxy a b ha hb hab => hlt ?_, hlt (by simp [h0]), ?_, hcrit⟩
  · have : ProperSpace V := FiniteDimensional.proper ℝ V
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    obtain hS | hS := (Metric.sphere (0 : V) 1).eq_empty_or_nonempty
    · refine (Bornology.isBounded_singleton (x := (0 : V))).subset fun y _ => ?_
      by_contra hy
      have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hy (mem_singleton_iff.2 h)
      exact hS.subset (show ‖y‖⁻¹ • y ∈ _ by simp [norm_smul, hy'])
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hS
      P.continuous_coe.continuousOn
    have hz0 : 0 < P z := hpos z (by rintro rfl; simp at hz)
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := max 1 (P z)⁻¹)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    by_contra! hlt'
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hlt'
    have hy0 : ‖y‖ ≠ 0 := by positivity
    have h3 : P z ≤ P (‖y‖⁻¹ • y) := hmin (by simp [norm_smul, hy0])
    have h4 : P y = ‖y‖ ^ d * P (‖y‖⁻¹ • y) := by
      rw [← P.apply_smul, smul_smul, mul_inv_cancel₀ hy0, one_smul]
    have h5 : ‖y‖ ≤ ‖y‖ ^ d := le_self_pow₀ h1.le hd
    have h6 : 1 < ‖y‖ * P z := by rwa [inv_lt_iff_one_lt_mul₀ hz0] at h2
    have h7 : P y ≤ 1 := hy
    have h8 : ‖y‖ * P z ≤ ‖y‖ ^ d * P (‖y‖⁻¹ • y) := by gcongr
    linarith
  · refine (h.2 (mem_univ x) (mem_univ y) hxy ha hb hab).trans_le ?_
    simp only [smul_eq_mul]
    calc a * P x + b * P y ≤ a * 1 + b * 1 := by gcongr <;> assumption
      _ = 1 := by rw [mul_one, mul_one, hab]
  · rw [hclosed.frontier_eq, hint]
    ext y
    simp only [mem_sdiff, mem_ofPred_eq, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- For all forms `P` of degree `2r` near `|y|²ʳ` the set `{P ≤ 1}` is a smooth strictly convex
body. -/
theorem eventually_isSmoothConvexBody {r : ℕ} (hr : r ≠ 0) :
    ∀ᶠ P in 𝓝 (roundForm V r), IsSmoothConvexBody P :=
  (eventually_strictConvexOn hr).mono fun _ h =>
    isSmoothConvexBody_of_strictConvexOn (by omega) h.1 h.2

end SymRestr

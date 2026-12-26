module

public import TopComb.CarnotCaratheodory.HorizontalCurves
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The distance of a continuous family of norms

Let `Ω` be an open set of a finite-dimensional space, and let `G x` be norms that depend
continuously on the point `x` of `Ω`. The distance of the length structure
`finslerOn (seminormCost G) _ Ω` induces the topology of `Ω`, and it is close to the norm `G x₀`
near a point `x₀`:

* `isCompatible_seminormCost`, `continuous_toSpace_seminormCost`: the topology;
* `eventually_mul_seminorm_le_pathEDist`: for `θ < 1` the distance of `x₀` and `y` is at least
  `θ G(x₀, y - x₀)` for all `y` near `x₀`;
* `seminorm_le_of_pathEDist_le`: if a curve `γ` moves with speed at most `D` for the distance and is
  differentiable at `t₀`, then `G(γ(t₀), γ'(t₀)) ≤ D`.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures LengthStructure
open scoped Topology ENNReal NNReal

namespace TopComb.CarnotCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Confinement of short paths -/

/-- Let `‖v‖ ≤ C F(z, v)` for the points `z` of the closed ball of radius `r` about `x`. A path from
`x` with `C` times its length less than `r` stays in this ball. -/
theorem mem_closedBall_of_lintegral_lt [FiniteDimensional ℝ E] {F : E → E → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) {x : E} {r : ℝ} (h : ∀ z ∈ Metric.closedBall x r, ∀ v, ‖v‖ₑ ≤ C * F z v)
    {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1 γ a b) (hx : γ a = x)
    (hlen : C * ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) < ENNReal.ofReal r) :
    ∀ t ∈ Icc a b, γ t ∈ Metric.closedBall x r := by
  subst hx
  refine mem_closedBall_of_deriv_le (g := fun t => C * F (γ t) (deriv γ t)) hγ.le
    (absolutelyContinuousOnInterval_of_isPiecewiseC1 hγ) (left_mem_Icc.2 hγ.le)
    (.of_forall fun t _ ht => h _ ht _) ?_
  rwa [lintegral_const_mul' _ _ hC, setLIntegral_congr Ioc_ae_eq_Icc.symm]

/-- Under the same hypothesis the norm distance from `x` to a point `y` with `C d(x, y) < r` is at
most `C d(x, y)`. -/
theorem edist_le_mul_of_pathEDist_lt [FiniteDimensional ℝ E] {F : E → E → ℝ≥0∞}
    {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v} {Ω : Set E} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hC0 : C ≠ 0) {x y : Ω} {r : ℝ}
    (h : ∀ z ∈ Metric.closedBall (x : E) r, ∀ v, ‖v‖ₑ ≤ C * F z v)
    (hr : C * (finslerOn F hF Ω).pathEDist x y < ENNReal.ofReal r) :
    edist (x : E) y ≤ C * (finslerOn F hF Ω).pathEDist x y := by
  rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hC)] at hr
  rw [← ENNReal.div_le_iff' hC0 hC]
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  obtain ⟨γ, a, b, hγ, -, hx, hy, hlen⟩ := pathEDist_finslerOn_lt_iff.1 (lt_min hs hr)
  have h1 := mem_closedBall_of_lintegral_lt hC h hγ hx (by
    rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hC)]
    exact hlen.trans_le (min_le_right _ _))
  rw [ENNReal.div_le_iff' hC0 hC]
  calc edist (x : E) y = edist (γ a) (γ b) := by rw [hx, hy]
    _ ≤ ∫⁻ t in uIoc a b, ‖deriv γ t‖ₑ :=
        edist_le_lintegral_deriv (absolutelyContinuousOnInterval_of_isPiecewiseC1 hγ)
    _ ≤ ∫⁻ t in Ioc a b, C * F (γ t) (deriv γ t) := by
        rw [uIoc_of_le hγ.le]
        exact setLIntegral_mono' measurableSet_Ioc fun t ht => h _ (h1 t (Ioc_subset_Icc_self ht)) _
    _ = C * ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) := lintegral_const_mul' _ _ hC
    _ ≤ C * s := by
        gcongr
        exact hlen.le.trans (min_le_left _ _)

/-! ### Comparison of the norms near a point -/

section Norms

variable [FiniteDimensional ℝ E] {Ω : Set E} {G : E → Seminorm ℝ E}

/-- Near `x₀` the seminorms `G x` differ from `G x₀` by a small multiple of the norm. -/
theorem eventually_abs_seminorm_sub_le (hΩ : IsOpen Ω)
    (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ)) {x₀ : E} (hx₀ : x₀ ∈ Ω) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝 x₀, ∀ v, |G x v - G x₀ v| ≤ ε * ‖v‖ := by
  have := FiniteDimensional.proper ℝ E
  have hcont (v : E) : ContinuousAt (fun p : E × E => G p.1 p.2) (x₀, v) :=
    hG.continuousAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : E) 1, |G x v - G x₀ v| < ε := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v _ => ?_
    have h1 : ContinuousAt (fun p : E × E => |G p.1 p.2 - G x₀ p.2|) (x₀, v) := by
      have h2 : ContinuousAt (fun p : E × E => G x₀ p.2) (x₀, v) :=
        ContinuousAt.comp (g := fun p : E × E => G p.1 p.2) (f := fun p : E × E => (x₀, p.2))
          (hcont v) (by fun_prop)
      exact ((hcont v).sub h2).abs
    exact h1.eventually_lt_const (by simpa using hε)
  filter_upwards [key] with x hx v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := (hx (‖v‖⁻¹ • v) (by simp [norm_smul, hv'.ne'])).le
    rw [map_smul_eq_mul, map_smul_eq_mul, ← mul_sub, abs_mul, norm_inv, norm_norm,
      abs_of_pos (inv_pos.2 hv'), inv_mul_le_iff₀ hv'] at h1
    linarith

/-- A norm on a finite-dimensional space is at least a positive multiple of the given norm. -/
theorem exists_mul_norm_le_seminorm {p : Seminorm ℝ E} (hp : Continuous p)
    (hpos : ∀ v, v ≠ 0 → 0 < p v) : ∃ c > 0, ∀ v, c * ‖v‖ ≤ p v := by
  obtain ⟨c, hc, h⟩ := exists_mul_enorm_le_of_continuous (G := fun _ v => p v)
    (hp.comp continuous_snd) (fun _ k v => by rw [map_smul_eq_mul, Real.norm_eq_abs])
    (fun _ => hpos) (0 : E)
  have h := h.self_of_nhds
  rcases eq_or_ne c ∞ with rfl | hc'
  · refine ⟨1, one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have h1 := h v
      rw [ENNReal.top_mul (by simpa using hv)] at h1
      exact absurd (h1.trans_lt ENNReal.ofReal_lt_top) (lt_irrefl _)
  · refine ⟨c.toReal, ENNReal.toReal_pos hc.ne' hc', fun v => ?_⟩
    have h1 := h v
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hc', ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      at h1
    exact (ENNReal.ofReal_le_ofReal_iff (apply_nonneg p v)).1 h1

omit [FiniteDimensional ℝ E] in
theorem continuous_seminorm_apply (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ))
    {x : E} (hx : x ∈ Ω) : Continuous (G x) := by
  rw [← continuousOn_univ]
  exact hG.comp (f := fun v => (x, v)) (by fun_prop) fun v _ => ⟨hx, mem_univ _⟩

/-- For `θ < 1` the norms `G x` with `x` near `x₀` are at least `θ` times the norm `G x₀`, and at
least a common positive multiple of the given norm. -/
theorem exists_closedBall_mul_le (hΩ : IsOpen Ω)
    (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v) {x₀ : E} (hx₀ : x₀ ∈ Ω) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) : ∃ c > 0, ∃ r > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ x ∈ Metric.closedBall x₀ r, ∀ v, θ * G x₀ v ≤ G x v ∧ c * ‖v‖ ≤ G x v := by
  obtain ⟨c, hc, h⟩ := exists_mul_norm_le_seminorm (continuous_seminorm_apply hG hx₀) (hpos x₀ hx₀)
  have h1 := eventually_abs_seminorm_sub_le hΩ hG hx₀ (ε := (1 - θ) * c)
    (mul_pos (by linarith) hc)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h1 (hΩ.mem_nhds hx₀))
  refine ⟨θ * c, mul_pos hθ hc, r, hr, fun x hx => (hball hx).2, fun x hx v => ?_⟩
  have h2 := abs_le.1 ((hball hx).1 v)
  have h3 := mul_le_mul_of_nonneg_left (h v) (by linarith : (0 : ℝ) ≤ 1 - θ)
  have h4 : θ * G x₀ v ≤ G x v := by linarith [h2.1]
  refine ⟨h4, le_trans ?_ h4⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) hθ.le

/-- The bound from below in terms of extended numbers. -/
theorem exists_enorm_le_mul_seminormCost (hΩ : IsOpen Ω)
    (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ r > 0, ∀ x ∈ Metric.closedBall x₀ r, ∀ v,
      ‖v‖ₑ ≤ C * seminormCost G x v := by
  obtain ⟨c, hc, r, hr, -, h⟩ := exists_closedBall_mul_le hΩ hG hpos hx₀ one_half_pos
    one_half_lt_one
  refine ⟨c⁻¹.toNNReal, Real.toNNReal_pos.2 (inv_pos.2 hc), r, hr, fun x hx v => ?_⟩
  rw [seminormCost, ← ofReal_norm, ← ENNReal.ofReal.eq_1, ← ENNReal.ofReal_mul (inv_pos.2 hc).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact (h x hx v).2

/-! ### The topology -/

theorem isCompatible_seminormCost (hΩ : IsOpen Ω)
    (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v) :
    (finslerOn (seminormCost G) (seminormCost_smul G) Ω).IsCompatible := by
  refine isCompatible_finslerOn fun x hx => ?_
  obtain ⟨C, hC, r, hr, h⟩ := exists_enorm_le_mul_seminormCost hΩ hG hpos hx
  refine ⟨(C : ℝ≥0∞)⁻¹, by simp, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy v
  rw [ENNReal.inv_mul_le_iff (by exact_mod_cast hC.ne') ENNReal.coe_ne_top]
  exact h y hy v

theorem continuous_toSpace_seminormCost (hΩ : IsOpen Ω)
    (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ)) :
    Continuous (finslerOn (seminormCost G) (seminormCost_smul G) Ω).toSpace := by
  -- The constant fields of a basis are used.
  let B := Module.finBasis ℝ E
  refine continuous_toSpace_finslerOn (V := fun i _ => B i) hΩ (fun i => contDiffOn_const)
    (fun x _ => ?_) fun i a ha => ⟨ENNReal.ofReal (G a (B i) + 1), ENNReal.ofReal_ne_top, ?_⟩
  · rw [eq_top_iff, ← B.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, .of i, rfl⟩
  · have h1 : ContinuousAt (fun x => G x (B i)) a :=
      ContinuousAt.comp (g := fun p : E × E => G p.1 p.2) (f := fun x => (x, B i))
        (hG.continuousAt ((hΩ.prod isOpen_univ).mem_nhds ⟨ha, mem_univ _⟩)) (by fun_prop)
    filter_upwards [h1.eventually_lt_const (lt_add_one _)] with x hx
      using ENNReal.ofReal_le_ofReal hx.le

/-! ### The speed of a curve -/

omit [FiniteDimensional ℝ E] in
/-- For each vector `v` and each norm `p` there is a linear functional `ℓ` with `|ℓ| ≤ p` and
`ℓ(v) = p(v)`. -/
theorem exists_dual_eq_seminorm {p : Seminorm ℝ E} (hp : Continuous p) (v : E) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ v = p v ∧ ∀ w, |ℓ w| ≤ p w := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp, fun w => by simp⟩
  let f : Module.Dual ℝ (Submodule.span ℝ {v}) :=
    p v • (LinearEquiv.coord ℝ E v hv : Submodule.span ℝ {v} →ₗ[ℝ] ℝ)
  have hf (c : ℝ) (h : c • v ∈ Submodule.span ℝ {v}) : f ⟨c • v, h⟩ = c * p v := by
    have h1 : (⟨c • v, h⟩ : Submodule.span ℝ {v}) = c • ⟨v, Submodule.mem_span_singleton_self v⟩ :=
      rfl
    have h2 : f ⟨v, Submodule.mem_span_singleton_self v⟩ = p v := by
      simp [f, LinearEquiv.coord_self]
    rw [h1, map_smul, h2, smul_eq_mul]
  obtain ⟨ℓ, h1, h2⟩ := f.exists_continuous_extension_of_le_seminorm_real _ hp (by
    rintro ⟨w, hw⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [hf, map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg p v))
  refine ⟨ℓ, ?_, h2⟩
  have h3 := h1 ⟨(1 : ℝ) • v, by simp [Submodule.mem_span_singleton_self]⟩
  rw [hf] at h3
  simpa using h3

/-- The value of a norm at the difference of the ends of an absolutely continuous curve is at most
the integral of the norm of the derivative. -/
theorem seminorm_sub_le_lintegral_deriv {p : Seminorm ℝ E} (hp : Continuous p) {σ : ℝ → E} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval σ a b) :
    ENNReal.ofReal (p (σ b - σ a)) ≤ ∫⁻ t in uIoc a b, ENNReal.ofReal (p (deriv σ t)) := by
  obtain ⟨ℓ, h1, h2⟩ := exists_dual_eq_seminorm hp (σ b - σ a)
  have h3 : AbsolutelyContinuousOnInterval (ℓ ∘ σ) a b :=
    ℓ.lipschitzWith.comp_absolutelyContinuousOnInterval h
  have h4 := edist_le_lintegral_deriv h3
  rw [edist_comm, edist_dist, Real.dist_eq, Function.comp_apply, Function.comp_apply, ← map_sub, h1,
    abs_of_nonneg (apply_nonneg p _)] at h4
  refine h4.trans (setLIntegral_mono_ae' measurableSet_uIoc ?_)
  filter_upwards [ae_differentiableAt_of_absolutelyContinuous h] with t ht ht'
  have h5 : deriv (ℓ ∘ σ) t = ℓ (deriv σ t) :=
    (ℓ.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc ht')).hasDerivAt).deriv
  rw [h5, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h2 _)

/-- **The distance near a point.** For `θ < 1` the distance of `x₀` and `y` is at least
`θ G(x₀, y - x₀)`, for all `y` near `x₀`. -/
theorem eventually_mul_seminorm_le_pathEDist (hΩ : IsOpen Ω)
    (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v) {x₀ : E} (hx₀ : x₀ ∈ Ω) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) : ∀ᶠ y in 𝓝 x₀, ∀ hy : y ∈ Ω, ENNReal.ofReal (θ * G x₀ (y - x₀)) ≤
      (finslerOn (seminormCost G) (seminormCost_smul G) Ω).pathEDist ⟨x₀, hx₀⟩ ⟨y, hy⟩ := by
  obtain ⟨c, hc, r, hr, -, h⟩ := exists_closedBall_mul_le hΩ hG hpos hx₀ hθ hθ1
  have hp := continuous_seminorm_apply hG hx₀
  have h1 : ∀ᶠ y in 𝓝 x₀, θ * G x₀ (y - x₀) < c * r := by
    have h2 : Continuous fun y => θ * G x₀ (y - x₀) := by fun_prop
    exact h2.continuousAt.eventually_lt_const (by simpa using mul_pos hc hr)
  filter_upwards [h1] with y hy hyΩ
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  obtain ⟨γ, a, b, hγ, -, ha, hb, hlen⟩ := pathEDist_finslerOn_lt_iff.1 hs
  have ha : γ a = x₀ := ha
  have hb : γ b = y := hb
  refine le_trans ?_ hlen.le
  rcases le_or_gt (ENNReal.ofReal (c * r)) (∫⁻ t in Ioc a b, seminormCost G (γ t) (deriv γ t))
    with h2 | h2
  · exact (ENNReal.ofReal_le_ofReal hy.le).trans h2
  -- The path stays in the ball.
  have hin : ∀ t ∈ Icc a b, γ t ∈ Metric.closedBall x₀ r := by
    refine mem_closedBall_of_lintegral_lt (F := seminormCost G)
      (C := ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top
      (fun z hz v => ?_) hγ ha ?_
    · rw [seminormCost, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_pos.2 hc).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact (h z hz v).2
    · rw [ENNReal.ofReal_inv_of_pos hc, mul_comm, ← div_eq_mul_inv]
      refine ENNReal.div_lt_of_lt_mul ?_
      rwa [← ENNReal.ofReal_mul hr.le, mul_comm r]
  calc ENNReal.ofReal (θ * G x₀ (y - x₀))
      = ENNReal.ofReal θ * ENNReal.ofReal (G x₀ (γ b - γ a)) := by
        rw [ENNReal.ofReal_mul hθ.le, ha, hb]
    _ ≤ ENNReal.ofReal θ * ∫⁻ t in uIoc a b, ENNReal.ofReal (G x₀ (deriv γ t)) := by
        gcongr
        exact seminorm_sub_le_lintegral_deriv hp
          (absolutelyContinuousOnInterval_of_isPiecewiseC1 hγ)
    _ = ∫⁻ t in Ioc a b, ENNReal.ofReal θ * ENNReal.ofReal (G x₀ (deriv γ t)) := by
        rw [uIoc_of_le hγ.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ t in Ioc a b, seminormCost G (γ t) (deriv γ t) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        rw [← ENNReal.ofReal_mul hθ.le]
        exact ENNReal.ofReal_le_ofReal (h _ (hin t (Ioc_subset_Icc_self ht)) _).1

/-- **The speed of a curve.** If the distance of `γ(t₀)` and `γ(t)` is at most `D |t - t₀|` for `t`
near `t₀`, and `γ` is differentiable at `t₀`, then `G(γ(t₀), γ'(t₀)) ≤ D`. -/
theorem seminorm_le_of_pathEDist_le (hΩ : IsOpen Ω)
    (hG : ContinuousOn (fun p : E × E => G p.1 p.2) (Ω ×ˢ univ))
    (hpos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < G x v) {γ : ℝ → E} {t₀ D : ℝ} {v : E} (hD : 0 ≤ D)
    (h0 : γ t₀ ∈ Ω) (hγ : HasDerivAt γ v t₀)
    (h : ∀ᶠ t in 𝓝 t₀, ∃ ht : γ t ∈ Ω, (finslerOn (seminormCost G) (seminormCost_smul G)
      Ω).pathEDist ⟨γ t₀, h0⟩ ⟨γ t, ht⟩ ≤ ENNReal.ofReal (D * |t - t₀|)) :
    G (γ t₀) v ≤ D := by
  have hp := continuous_seminorm_apply hG h0
  have key : ∀ θ ∈ Ioo (0 : ℝ) 1, θ * G (γ t₀) v ≤ D := by
    intro θ hθ
    have h1 := hγ.continuousAt.eventually
      (eventually_mul_seminorm_le_pathEDist hΩ hG hpos h0 hθ.1 hθ.2)
    have h2 : Tendsto (fun t => θ * G (γ t₀) (slope γ t₀ t)) (𝓝[≠] t₀) (𝓝 (θ * G (γ t₀) v)) :=
      (((hp.tendsto v).comp (hasDerivAt_iff_tendsto_slope.1 hγ))).const_mul θ
    refine le_of_tendsto h2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h,
      self_mem_nhdsWithin] with t h3 ⟨ht, h4⟩ h5
    have h6 : 0 < |t - t₀| := abs_pos.2 (sub_ne_zero.2 h5)
    have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((h3 ht).trans h4)
    rw [slope_def_module, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, mul_left_comm,
      inv_mul_le_iff₀ h6, mul_comm |t - t₀|]
    exact h7
  have h2 : Tendsto (fun θ : ℝ => θ * G (γ t₀) v) (𝓝[<] 1) (𝓝 (1 * G (γ t₀) v)) :=
    (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
  rw [one_mul] at h2
  exact le_of_tendsto h2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) key)

end Norms

end TopComb.CarnotCaratheodory

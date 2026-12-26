module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.ODE.LocalFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Expansions of flows to the second order

Let `V` be a vector field on a normed space `E` that is strictly differentiable at `a`, for example
continuously differentiable near `a`, and let `φ` be its flow near `a` (`IsFlowNear V a φ`). The
expansion

`φᵗ(x) = x + t V(x) + (t² / 2) V'(a) V(a) + o(t²)`

holds uniformly in `x`, that is, as `(t, x)` tends to `(0, a)` (`IsFlowNear.expansion`). For two
fields `V`, `W` with the flows `φ`, `ψ` it follows that

`ψᵗ φᵗ ψ⁻ᵗ φ⁻ᵗ (x) = x + t² [V, W](a) + o(t²)`

as `(t, x)` tends to `(0, a)` (`IsFlowNear.quadrilateral`). So the end point of the quadrilateral of
integral curves describes the Lie bracket, and the error is uniform in the starting point.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.2.
-/

@[expose] public section

open Set Filter Asymptotics VectorField
open scoped Topology

namespace TopComb.BallBox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V W : E → E} {a : E}
  {φ ψ : ℝ → E → E}

/-- The map `φ` is a **flow of the field `V` near the point `a`**: for `(t, x)` near `(0, a)` the
curve `t ↦ φ t x` is an integral curve of `V`, `φ 0 x = x`, and `φ` is continuous at `(0, a)`. -/
structure IsFlowNear (V : E → E) (a : E) (φ : ℝ → E → E) : Prop where
  zero : ∀ᶠ x in 𝓝 a, φ 0 x = x
  hasDerivAt : ∀ᶠ q in 𝓝 ((0 : ℝ), a), HasDerivAt (fun t => φ t q.2) (V (φ q.1 q.2)) q.1
  tendsto : Tendsto (fun q : ℝ × E => φ q.1 q.2) (𝓝 (0, a)) (𝓝 a)

/-- A field that is continuously differentiable near `a` has a flow near `a`. -/
theorem exists_isFlowNear [CompleteSpace E] (hV : ContDiffAt ℝ 1 V a) :
    ∃ φ, IsFlowNear V a φ := by
  obtain ⟨u, hu, hVu⟩ := hV.contDiffOn le_rfl (by simp)
  obtain ⟨Φ, h1, h2, -, h4⟩ := ODE.exists_contDiffAt_localFlow (n := 0) V (a := a)
    (by simpa using hVu) hu
  have hs : Tendsto (Prod.swap : ℝ × E → E × ℝ) (𝓝 (0, a)) (𝓝 (a, 0)) :=
    continuous_swap.tendsto (0, a)
  refine ⟨fun t x => Φ x t, .of_forall h2, hs.eventually h4, ?_⟩
  have h5 := h1.continuousAt.tendsto.comp hs
  simpa only [h2, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using h5

/-! ### Integration of estimates -/

omit [NormedSpace ℝ E] in
theorem tendsto_time : Tendsto (fun q : ℝ × E => q.1) (𝓝 (0, a)) (𝓝 0) :=
  continuous_fst.tendsto (0, a)

omit [NormedSpace ℝ E] in
theorem tendsto_point : Tendsto (fun q : ℝ × E => q.2) (𝓝 (0, a)) (𝓝 a) :=
  continuous_snd.tendsto ((0 : ℝ), a)

omit [NormedSpace ℝ E] in
theorem isLittleO_time_sq : (fun q : ℝ × E => q.1 ^ 2) =o[𝓝 (0, a)] fun q => q.1 := by
  simpa [Function.comp_def] using
    (isLittleO_pow_pow (𝕜 := ℝ) one_lt_two).comp_tendsto (tendsto_time (a := a))

omit [NormedSpace ℝ E] in
/-- The points `(t, x)` near `(0, a)` for which a property holds on the whole segment from `(0, x)`
to `(t, x)`. -/
theorem eventually_forall_uIcc {p : ℝ × E → Prop} (h : ∀ᶠ q in 𝓝 ((0 : ℝ), a), p q) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), a), ∀ s ∈ uIcc 0 q.1, p (s, q.2) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Metric.ball_mem_nhds _ hr] with q hq s hs
  refine hball _ ?_
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq ⊢
  refine ⟨lt_of_le_of_lt ?_ hq.1, hq.2⟩
  simpa using abs_sub_left_of_mem_uIcc hs

/-- If the derivative of a curve is at most `c |t|ⁿ`, then the curve is at most `c |t|ⁿ⁺¹`,
uniformly in a parameter. -/
theorem eventually_norm_le_of_deriv {g g' : ℝ × E → E} {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (h0 : ∀ᶠ x in 𝓝 a, g (0, x) = 0)
    (hg : ∀ᶠ q in 𝓝 ((0 : ℝ), a), HasDerivAt (fun t => g (t, q.2)) (g' q) q.1)
    (hb : ∀ᶠ q in 𝓝 ((0 : ℝ), a), ‖g' q‖ ≤ c * |q.1| ^ n) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), a), ‖g q‖ ≤ c * |q.1| ^ (n + 1) := by
  have h0' : ∀ᶠ q in 𝓝 ((0 : ℝ), a), g (0, q.2) = 0 := tendsto_point.eventually h0
  filter_upwards [h0', eventually_forall_uIcc (hg.and hb)] with q h1 h2
  have h3 := (convex_uIcc 0 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => g (t, q.2)) (f' := fun s => g' (s, q.2)) (C := c * |q.1| ^ n)
    (fun s hs => (h2 s hs).1.hasDerivWithinAt) (fun s hs => (h2 s hs).2.trans ?_)
    left_mem_uIcc right_mem_uIcc
  · simp only [h1, sub_zero, Real.norm_eq_abs] at h3
    rwa [pow_succ, ← mul_assoc]
  · have h4 : |s| ≤ |q.1| := by simpa using abs_sub_left_of_mem_uIcc hs
    gcongr

theorem isBigO_of_deriv {g g' : ℝ × E → E} {n : ℕ} (h0 : ∀ᶠ x in 𝓝 a, g (0, x) = 0)
    (hg : ∀ᶠ q in 𝓝 ((0 : ℝ), a), HasDerivAt (fun t => g (t, q.2)) (g' q) q.1)
    (hb : g' =O[𝓝 (0, a)] fun q => q.1 ^ n) : g =O[𝓝 (0, a)] fun q => q.1 ^ (n + 1) := by
  obtain ⟨c, hc, h⟩ := hb.exists_nonneg
  refine .of_bound c ((eventually_norm_le_of_deriv hc h0 hg (n := n) ?_).mono fun q hq => ?_)
  · simpa using h.bound
  · simpa using hq

theorem isLittleO_of_deriv {g g' : ℝ × E → E} {n : ℕ} (h0 : ∀ᶠ x in 𝓝 a, g (0, x) = 0)
    (hg : ∀ᶠ q in 𝓝 ((0 : ℝ), a), HasDerivAt (fun t => g (t, q.2)) (g' q) q.1)
    (hb : g' =o[𝓝 (0, a)] fun q => q.1 ^ n) : g =o[𝓝 (0, a)] fun q => q.1 ^ (n + 1) := by
  refine isLittleO_iff.2 fun c hc =>
    (eventually_norm_le_of_deriv hc.le h0 hg (n := n) ?_).mono fun q hq => ?_
  · simpa using isLittleO_iff.1 hb hc
  · simpa using hq

/-! ### The expansion of a flow -/

namespace IsFlowNear

/-- The flow moves the points by `O(t)`. -/
theorem isBigO_sub (h : IsFlowNear V a φ) (hV : ContinuousAt V a) :
    (fun q : ℝ × E => φ q.1 q.2 - q.2) =O[𝓝 (0, a)] fun q => q.1 := by
  have h1 := isBigO_of_deriv (g := fun q => φ q.1 q.2 - q.2) (g' := fun q => V (φ q.1 q.2)) (n := 0)
    (h.zero.mono fun x hx => by simp [hx]) (h.hasDerivAt.mono fun q hq => hq.sub_const _) (by
      simpa using (hV.tendsto.comp h.tendsto).isBigO_one ℝ)
  simpa using h1

/-- **The expansion of a flow to the first order**, uniformly in the starting point. -/
theorem isBigO_sub_sub (h : IsFlowNear V a φ) (hV : HasStrictFDerivAt V (fderiv ℝ V a) a) :
    (fun q : ℝ × E => φ q.1 q.2 - q.2 - q.1 • V q.2) =O[𝓝 (0, a)] fun q => q.1 ^ 2 := by
  refine isBigO_of_deriv (g' := fun q => V (φ q.1 q.2) - V q.2) (n := 1)
    (h.zero.mono fun x hx => by simp [hx]) (h.hasDerivAt.mono fun q hq => ?_) ?_
  · simpa using! (hq.sub_const q.2).sub ((hasDerivAt_id q.1).smul_const (V q.2))
  · have h1 : Tendsto (fun q : ℝ × E => (φ q.1 q.2, q.2)) (𝓝 (0, a)) (𝓝 (a, a)) :=
      h.tendsto.prodMk_nhds tendsto_point
    simpa [Function.comp_def] using
      (hV.isBigO_sub.comp_tendsto h1).trans (h.isBigO_sub hV.continuousAt)

/-- **The expansion of a flow to the second order**, uniformly in the starting point. -/
theorem expansion (h : IsFlowNear V a φ) (hV : HasStrictFDerivAt V (fderiv ℝ V a) a) :
    (fun q : ℝ × E => φ q.1 q.2 - q.2 - q.1 • V q.2 - (q.1 ^ 2 / 2) • fderiv ℝ V a (V a))
      =o[𝓝 (0, a)] fun q => q.1 ^ 2 := by
  refine isLittleO_of_deriv
    (g' := fun q => V (φ q.1 q.2) - V q.2 - q.1 • fderiv ℝ V a (V a)) (n := 1)
    (h.zero.mono fun x hx => by simp [hx]) (h.hasDerivAt.mono fun q hq => ?_) ?_
  · have h1 := ((hq.sub_const q.2).sub ((hasDerivAt_id q.1).smul_const (V q.2))).sub
      ((((hasDerivAt_id q.1).pow 2).div_const 2).smul_const (fderiv ℝ V a (V a)))
    simpa using! h1
  · have h1 : Tendsto (fun q : ℝ × E => (φ q.1 q.2, q.2)) (𝓝 (0, a)) (𝓝 (a, a)) :=
      h.tendsto.prodMk_nhds tendsto_point
    have h2 := (hV.isLittleO.comp_tendsto h1).trans_isBigO (h.isBigO_sub hV.continuousAt)
    have h3 : (fun q : ℝ × E => fderiv ℝ V a (φ q.1 q.2 - q.2 - q.1 • V q.2)) =o[𝓝 (0, a)]
        fun q => q.1 := by
      refine ((fderiv ℝ V a).isBigO_comp _ _).trans_isLittleO
        ((h.isBigO_sub_sub hV).trans_isLittleO isLittleO_time_sq)
    have h4 : (fun q : ℝ × E => q.1 • fderiv ℝ V a (V q.2 - V a)) =o[𝓝 (0, a)]
        fun q => q.1 := by
      have h5 : Tendsto (fun q : ℝ × E => fderiv ℝ V a (V q.2 - V a)) (𝓝 (0, a)) (𝓝 0) := by
        have h6 : Tendsto (fun q : ℝ × E => V q.2 - V a) (𝓝 (0, a)) (𝓝 (V a - V a)) :=
          (hV.continuousAt.tendsto.comp tendsto_point).sub_const (V a)
        simpa [Function.comp_def] using ((fderiv ℝ V a).continuous.tendsto _).comp h6
      simpa using (isBigO_refl (fun q : ℝ × E => q.1) (𝓝 (0, a))).smul_isLittleO
        ((isLittleO_one_iff ℝ).2 h5)
    simpa only [pow_one] using ((h2.add h3).add h4).congr_left fun q => by
      simp only [Function.comp_apply, map_sub, map_smul, smul_sub]
      abel

/-- The expansion of the flow at a point that depends on the time: if `y = x + t p + o(t)`, then
`φ^{σ t}(y) = y + σ t V(x) + t² (σ V'(a) p + σ² V'(a) V(a) / 2) + o(t²)`. -/
theorem expansion_comp (h : IsFlowNear V a φ) (hV : HasStrictFDerivAt V (fderiv ℝ V a) a)
    {y : ℝ × E → E} {p : E}
    (hy : (fun q : ℝ × E => y q - q.2 - q.1 • p) =o[𝓝 (0, a)] fun q => q.1) (σ : ℝ) :
    (fun q : ℝ × E => φ (σ * q.1) (y q) - y q - (σ * q.1) • V q.2 -
      q.1 ^ 2 • (σ • fderiv ℝ V a p + (σ ^ 2 / 2) • fderiv ℝ V a (V a)))
      =o[𝓝 (0, a)] fun q => q.1 ^ 2 := by
  have hfst : Tendsto (fun q : ℝ × E => q.1) (𝓝 (0, a)) (𝓝 0) := tendsto_time
  have hsnd : Tendsto (fun q : ℝ × E => q.2) (𝓝 (0, a)) (𝓝 a) := tendsto_point
  have hyO : (fun q : ℝ × E => y q - q.2) =O[𝓝 (0, a)] fun q => q.1 := by
    have h1 : (fun q : ℝ × E => q.1 • p) =O[𝓝 (0, a)] fun q => q.1 :=
      .of_bound ‖p‖ (.of_forall fun q => by rw [norm_smul, mul_comm])
    simpa using hy.isBigO.add h1
  have hya : Tendsto y (𝓝 (0, a)) (𝓝 a) := by
    have h1 : Tendsto (fun q : ℝ × E => y q - q.2) (𝓝 (0, a)) (𝓝 0) := hyO.trans_tendsto hfst
    simpa using h1.add hsnd
  -- The field at the point `y`.
  have h2 : (fun q : ℝ × E => V (y q) - V q.2 - q.1 • fderiv ℝ V a p) =o[𝓝 (0, a)]
      fun q => q.1 := by
    have h3 := (hV.isLittleO.comp_tendsto (hya.prodMk_nhds hsnd)).trans_isBigO hyO
    have h4 := ((fderiv ℝ V a).isBigO_comp _ _).trans_isLittleO hy
    refine (h3.add h4).congr_left fun q => ?_
    simp only [Function.comp_apply, map_sub, map_smul]
    abel
  have h5 : (fun q : ℝ × E => (σ * q.1) • (V (y q) - V q.2 - q.1 • fderiv ℝ V a p))
      =o[𝓝 (0, a)] fun q => q.1 ^ 2 := by
    have h6 : (fun q : ℝ × E => σ * q.1) =O[𝓝 (0, a)] fun q => q.1 :=
      isBigO_const_mul_self σ _ _
    simpa [pow_two] using h6.smul_isLittleO h2
  have h7 : Tendsto (fun q : ℝ × E => (σ * q.1, y q)) (𝓝 (0, a)) (𝓝 (0, a)) := by
    have := hfst.const_mul σ
    rw [mul_zero] at this
    exact this.prodMk_nhds hya
  have h8 : (fun q : ℝ × E => (σ * q.1) ^ 2) =O[𝓝 (0, a)] fun q => q.1 ^ 2 := by
    simpa only [mul_pow] using isBigO_const_mul_self (σ ^ 2) (fun q : ℝ × E => q.1 ^ 2) _
  refine ((((h.expansion hV).comp_tendsto h7).trans_isBigO h8).add h5).congr_left fun q => ?_
  simp only [Function.comp_apply]
  module

/-- The expansion to the first order at a point that depends on the time. -/
theorem expansion_comp_one (h : IsFlowNear V a φ) (hV : HasStrictFDerivAt V (fderiv ℝ V a) a)
    {y : ℝ × E → E} {p : E}
    (hy : (fun q : ℝ × E => y q - q.2 - q.1 • p) =o[𝓝 (0, a)] fun q => q.1) (σ : ℝ) :
    (fun q : ℝ × E => φ (σ * q.1) (y q) - q.2 - q.1 • (p + σ • V a)) =o[𝓝 (0, a)]
      fun q => q.1 := by
  have hsq : (fun q : ℝ × E => q.1 ^ 2) =o[𝓝 (0, a)] fun q => q.1 := isLittleO_time_sq
  have h1 := (h.expansion_comp hV hy σ).trans hsq
  set c := σ • fderiv ℝ V a p + (σ ^ 2 / 2) • fderiv ℝ V a (V a)
  have h2 : (fun q : ℝ × E => q.1 ^ 2 • c) =o[𝓝 (0, a)] fun q => q.1 :=
    (IsBigO.of_bound ‖c‖ (.of_forall fun q => by rw [norm_smul, mul_comm])).trans_isLittleO hsq
  have h3 : (fun q : ℝ × E => (σ * q.1) • (V q.2 - V a)) =o[𝓝 (0, a)] fun q => q.1 := by
    have h4 : Tendsto (fun q : ℝ × E => V q.2 - V a) (𝓝 (0, a)) (𝓝 0) := by
      simpa using (hV.continuousAt.tendsto.comp tendsto_point).sub_const (V a)
    simpa using (isBigO_const_mul_self σ (fun q : ℝ × E => q.1) (𝓝 (0, a))).smul_isLittleO
      ((isLittleO_one_iff ℝ).2 h4)
  refine (((h1.add h2).add h3).add hy).congr_left fun q => ?_
  module

/-- **The quadrilateral of two flows.** If one follows `V` and then `W` backwards for the time `t`,
and then `V` and `W` forwards for the time `t`, starting at `x`, then the end point is
`x + t² [V, W](a) + o(t²)` as `(t, x)` tends to `(0, a)` (compare D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Definition 5.4.4). The error is uniform in the starting
point `x`. -/
theorem quadrilateral (hφ : IsFlowNear V a φ) (hψ : IsFlowNear W a ψ)
    (hV : HasStrictFDerivAt V (fderiv ℝ V a) a) (hW : HasStrictFDerivAt W (fderiv ℝ W a) a) :
    (fun q : ℝ × E => ψ q.1 (φ q.1 (ψ (-q.1) (φ (-q.1) q.2))) - q.2 - q.1 ^ 2 • lieBracket ℝ V W a)
      =o[𝓝 (0, a)] fun q => q.1 ^ 2 := by
  have h0 : (fun q : ℝ × E => q.2 - q.2 - q.1 • (0 : E)) =o[𝓝 (0, a)] fun q => q.1 := by
    simp
  have h1 := hφ.expansion_comp_one hV h0 (-1)
  have h2 := hψ.expansion_comp_one hW h1 (-1)
  have h3 := hφ.expansion_comp_one hV h2 1
  refine ((((hφ.expansion_comp hV h0 (-1)).add (hψ.expansion_comp hW h1 (-1))).add
    (hφ.expansion_comp hV h2 1)).add (hψ.expansion_comp hW h3 1)).congr_left fun q => ?_
  simp only [neg_mul, one_mul, lieBracket, map_add, map_smul, map_zero]
  module

/-- **The Lie bracket as the limit of quadrilaterals** (compare D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Definition 5.4.4): the displacement along the quadrilateral of
integral curves, divided by `t²`, tends to `[V, W](a)`. -/
theorem tendsto_quadrilateral (hφ : IsFlowNear V a φ) (hψ : IsFlowNear W a ψ)
    (hV : HasStrictFDerivAt V (fderiv ℝ V a) a) (hW : HasStrictFDerivAt W (fderiv ℝ W a) a) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (ψ t (φ t (ψ (-t) (φ (-t) a))) - a)) (𝓝[≠] 0)
      (𝓝 (lieBracket ℝ V W a)) := by
  have h1 : Tendsto (fun t : ℝ => (t, a)) (𝓝[≠] 0) (𝓝 (0, a)) :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h2 := ((hφ.quadrilateral hψ hV hW).comp_tendsto h1).tendsto_inv_smul_nhds_zero
  refine (zero_add (lieBracket ℝ V W a) ▸ h2.add_const (lieBracket ℝ V W a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h3 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  simp only [Function.comp_apply]
  rw [smul_sub _ _ (t ^ 2 • _), smul_smul, inv_mul_cancel₀ h3, one_smul, sub_add_cancel]

/-- **The Lie bracket as a derivative** (compare D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Definition 5.4.4): the derivative from the right at `0` of the end point of
the quadrilateral with the time `√t` is `[V, W](a)`. -/
theorem hasDerivWithinAt_quadrilateral (hφ : IsFlowNear V a φ) (hψ : IsFlowNear W a ψ)
    (hV : HasStrictFDerivAt V (fderiv ℝ V a) a) (hW : HasStrictFDerivAt W (fderiv ℝ W a) a) :
    HasDerivWithinAt (fun t : ℝ => ψ (√t) (φ (√t) (ψ (-√t) (φ (-√t) a)))) (lieBracket ℝ V W a)
      (Ici 0) 0 := by
  have h0 : ψ 0 (φ 0 (ψ 0 (φ 0 a))) = a := by
    simp only [hφ.zero.self_of_nhds, hψ.zero.self_of_nhds]
  have h1 : Tendsto (fun t : ℝ => (√t, a)) (𝓝[≥] 0) (𝓝 (0, a)) := by
    have := ((Real.continuous_sqrt.prodMk (continuous_const (y := a))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ici 0))
    simpa using this
  refine .of_isLittleO ?_
  refine ((hφ.quadrilateral hψ hV hW).comp_tendsto h1).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.sq_sqrt ht, h0]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.sq_sqrt ht]

/-- Both flows follow the points continuously: the composition of a map that tends to `a` with the
flow for a time that tends to `0` tends to `a`. -/
theorem tendsto_comp (h : IsFlowNear V a φ) {α : Type*} {l : Filter α} {τ : α → ℝ} {y : α → E}
    (hτ : Tendsto τ l (𝓝 0)) (hy : Tendsto y l (𝓝 a)) :
    Tendsto (fun q => φ (τ q) (y q)) l (𝓝 a) :=
  h.tendsto.comp (hτ.prodMk_nhds hy)

end IsFlowNear

end TopComb.BallBox

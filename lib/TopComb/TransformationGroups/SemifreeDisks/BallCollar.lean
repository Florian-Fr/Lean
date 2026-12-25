module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact
public import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
public import TopComb.TransformationGroups.SemifreeDisks.RadialFunction

/-!
# An equivariant collar of the closed ball

A smooth circle action on the closed unit ball `D` of a Euclidean space `X` is given by a smooth map
`A : ℝ × X → X` that is a periodic flow on `D` (`BallAction`). The average of the radial field is
an invariant field on `D` that points inwards on the sphere. Its flow is defined on `X`, moves `D`
into the open ball and commutes with the action on `D` (`BallAction.exists_inward_flow`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Manifold MeasureTheory Function
open scoped ContDiff InnerProductSpace
open DifferentialGeometry.Analysis.ODE

namespace TopComb.SemifreeDisks

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **A periodic flow on the closed unit ball**, given by a smooth map on `ℝ × X`. -/
structure BallAction (A : ℝ × X → X) (T : ℝ) : Prop where
  pos : 0 < T
  smooth : ContDiff ℝ ∞ A
  mapsTo : ∀ t, ∀ x ∈ closedBall (0 : X) 1, A (t, x) ∈ closedBall (0 : X) 1
  zero : ∀ x ∈ closedBall (0 : X) 1, A (0, x) = x
  add : ∀ s t, ∀ x ∈ closedBall (0 : X) 1, A (s + t, x) = A (s, A (t, x))
  periodic : ∀ t, ∀ x ∈ closedBall (0 : X) 1, A (t + T, x) = A (t, x)

/-- The derivative of the time `t` map. -/
def spaceDeriv (A : ℝ × X → X) (t : ℝ) (x : X) : X →L[ℝ] X :=
  (fderiv ℝ A (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)

/-- The average of the inward radial field over the action. -/
def inwardField (A : ℝ × X → X) (T : ℝ) (x : X) : X :=
  -∫ t in (0 : ℝ)..T, spaceDeriv A (-t) (A (t, x)) (A (t, x))

namespace BallAction

variable {A : ℝ × X → X} {T : ℝ} (h : BallAction A T)

include h

theorem hasFDerivAt (t : ℝ) (x : X) : HasFDerivAt (fun x ↦ A (t, x)) (spaceDeriv A t x) x :=
  (h.smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem spaceDeriv_congr {s t : ℝ} (hst : ∀ x ∈ closedBall (0 : X) 1, A (s, x) = A (t, x)) {x : X}
    (hx : x ∈ closedBall (0 : X) 1) : spaceDeriv A s x = spaceDeriv A t x := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : X) 1) := uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  exact (hu x hx).eq (h.hasFDerivAt s x).hasFDerivWithinAt
    ((h.hasFDerivAt t x).hasFDerivWithinAt.congr hst (hst x hx))

theorem spaceDeriv_add (s t : ℝ) {x : X} (hx : x ∈ closedBall (0 : X) 1) :
    (spaceDeriv A s (A (t, x))).comp (spaceDeriv A t x) = spaceDeriv A (s + t) x := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : X) 1) := uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  exact (hu x hx).eq ((h.hasFDerivAt s _).comp x (h.hasFDerivAt t x)).hasFDerivWithinAt
    ((h.hasFDerivAt (s + t) x).hasFDerivWithinAt.congr (fun y hy ↦ (h.add s t y hy).symm)
      (h.add s t x hx).symm)

theorem neg_apply (t : ℝ) {x : X} (hx : x ∈ closedBall (0 : X) 1) : A (-t, A (t, x)) = x := by
  rw [← h.add _ _ _ hx, neg_add_cancel, h.zero x hx]

theorem spaceDeriv_surjective (t : ℝ) {x : X} (hx : x ∈ closedBall (0 : X) 1) (w : X) :
    ∃ v, spaceDeriv A t x v = w := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : X) 1) := uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  have h0 {y : X} (hy : y ∈ closedBall (0 : X) 1) :
      spaceDeriv A 0 y = ContinuousLinearMap.id ℝ X :=
    (hu y hy).eq (h.hasFDerivAt 0 y).hasFDerivWithinAt
      ((hasFDerivAt_id y).hasFDerivWithinAt.congr (fun z hz ↦ h.zero z hz) (h.zero y hy))
  refine ⟨spaceDeriv A (-t) (A (t, x)) w, ?_⟩
  have h1 := h.spaceDeriv_add t (-t) (h.mapsTo t x hx)
  rw [h.neg_apply t hx, add_neg_cancel, h0 (h.mapsTo t x hx)] at h1
  exact DFunLike.congr_fun h1 w

/-- At a point that is mapped to the sphere the squared norm has a nonzero derivative. -/
theorem exists_normSq_deriv_pos (t : ℝ) {x : X} (hx : x ∈ closedBall (0 : X) 1)
    (ht : ‖A (t, x)‖ = 1) : ∃ v, 0 < fderiv ℝ (fun x ↦ ‖A (t, x)‖ ^ 2) x v := by
  obtain ⟨v, hv⟩ := h.spaceDeriv_surjective t hx (A (t, x))
  refine ⟨v, ?_⟩
  rw [(h.hasFDerivAt t x).norm_sq.fderiv]
  change 0 < (2 : ℕ) • ⟪A (t, x), spaceDeriv A t x v⟫_ℝ
  rw [hv, real_inner_self_eq_norm_sq, ht]
  norm_num

theorem differentiableAt_normSq (t : ℝ) (x : X) :
    DifferentiableAt ℝ (fun x ↦ ‖A (t, x)‖ ^ 2) x := (h.hasFDerivAt t x).norm_sq.differentiableAt

theorem normSq_le (t : ℝ) {x : X} (hx : x ∈ closedBall (0 : X) 1) : ‖A (t, x)‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (h.mapsTo t x hx))

/-- The action preserves the open ball. -/
theorem norm_lt_one (t : ℝ) {x : X} (hx : ‖x‖ < 1) : ‖A (t, x)‖ < 1 := by
  have hx' := mem_closedBall_zero_iff.2 hx.le
  refine (mem_closedBall_zero_iff.1 (h.mapsTo t x hx')).lt_of_ne fun h1 ↦ ?_
  obtain ⟨v, hv⟩ := h.exists_normSq_deriv_pos t hx' h1
  have hmax : IsLocalMax (fun x ↦ ‖A (t, x)‖ ^ 2) x := by
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx)] with z hz
    rw [h1, one_pow]
    exact h.normSq_le t (mem_closedBall_zero_iff.2 (le_of_lt hz))
  rw [hmax.fderiv_eq_zero] at hv
  exact lt_irrefl _ hv

theorem norm_eq_one (t : ℝ) {x : X} (hx : ‖x‖ = 1) : ‖A (t, x)‖ = 1 := by
  have hx' := mem_closedBall_zero_iff.2 hx.le
  refine (mem_closedBall_zero_iff.1 (h.mapsTo t x hx')).eq_of_not_lt fun h1 ↦ ?_
  have h2 := h.norm_lt_one (-t) h1
  rw [h.neg_apply t hx', hx] at h2
  exact lt_irrefl _ h2

/-- The action carries the outward direction on the sphere to an outward direction. -/
theorem inner_spaceDeriv_pos (t : ℝ) {y : X} (hy : ‖y‖ = 1) :
    0 < ⟪A (t, y), spaceDeriv A t y y⟫_ℝ := by
  have h1 := h.norm_eq_one t hy
  have h2 := radial_pos_of_max (h.differentiableAt_normSq t y) hy (fun z hz ↦ by
    rw [h1, one_pow]
    exact h.normSq_le t hz) (h.exists_normSq_deriv_pos t (mem_closedBall_zero_iff.2 hy.le) h1)
  rw [(h.hasFDerivAt t y).norm_sq.fderiv] at h2
  have h3 : 0 < (2 : ℕ) • ⟪A (t, y), spaceDeriv A t y y⟫_ℝ := h2
  exact pos_of_smul_pos_left h3 (Nat.zero_le 2)

/-! ### The averaged field -/

theorem contDiff_integrand : ContDiff ℝ ∞
    (fun p : X × ℝ ↦ spaceDeriv A (-p.2) (A (p.2, p.1)) (A (p.2, p.1))) := by
  have h1 : ContDiff ℝ ∞ fun p : X × ℝ ↦ A (p.2, p.1) :=
    h.smooth.comp (contDiff_snd.prodMk contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ A) := h.smooth.fderiv_right (by simp)
  have h3 : ContDiff ℝ ∞ fun p : X × ℝ ↦ fderiv ℝ A (-p.2, A (p.2, p.1)) :=
    h2.comp (contDiff_snd.neg.prodMk h1)
  exact h3.clm_apply (contDiff_const.prodMk h1)

theorem intervalIntegrable (x : X) (a b : ℝ) : IntervalIntegrable
    (fun t ↦ spaceDeriv A (-t) (A (t, x)) (A (t, x))) volume a b :=
  (h.contDiff_integrand.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable a b

theorem contDiff_inwardField : ContDiff ℝ ∞ (inwardField A T) := by
  have h1 := intervalIntegral.contDiff_parametric_primitive_of_contDiff (n := ⊤)
    (f := fun x t ↦ spaceDeriv A (-t) (A (t, x)) (A (t, x))) h.contDiff_integrand 0
  exact (h1.comp (contDiff_id.prodMk (contDiff_const (c := T)))).neg

variable [FiniteDimensional ℝ X]

/-- The averaged field is invariant on the closed ball. -/
theorem spaceDeriv_inwardField (s : ℝ) {x : X} (hx : x ∈ closedBall (0 : X) 1) :
    spaceDeriv A s x (inwardField A T x) = inwardField A T (A (s, x)) := by
  have hsx := h.mapsTo s x hx
  let φ : ℝ → X := fun t ↦ spaceDeriv A (-t) (A (t, A (s, x))) (A (t, A (s, x)))
  have hφ : Function.Periodic φ T := fun t ↦ by
    change spaceDeriv A (-(t + T)) (A (t + T, A (s, x))) (A (t + T, A (s, x))) = _
    rw [h.periodic t _ hsx, h.spaceDeriv_congr (s := -(t + T)) (t := -t) (fun y hy ↦ ?_)
      (h.mapsTo t _ hsx)]
    rw [← h.periodic _ y hy]
    congr 2
    ring
  have h1 (t : ℝ) : spaceDeriv A s x (spaceDeriv A (-t) (A (t, x)) (A (t, x))) = φ (t - s) := by
    have h2 := h.spaceDeriv_add s (-t) (h.mapsTo t x hx)
    rw [h.neg_apply t hx] at h2
    have h3 : A (t - s, A (s, x)) = A (t, x) := by rw [← h.add _ _ _ hx, sub_add_cancel]
    change _ = spaceDeriv A (-(t - s)) (A (t - s, A (s, x))) (A (t - s, A (s, x)))
    rw [h3, neg_sub, sub_eq_add_neg, ← h2]
    rfl
  rw [inwardField, inwardField, map_neg,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (h.intervalIntegrable x 0 T)]
  simp only [h1]
  rw [intervalIntegral.integral_comp_sub_right φ s, zero_sub]
  have h2 := hφ.intervalIntegral_add_eq (-s) 0
  rw [zero_add, neg_add_eq_sub] at h2
  rw [h2]

/-- The averaged field points inwards on the sphere. -/
theorem inner_inwardField_neg {x : X} (hx : ‖x‖ = 1) : ⟪x, inwardField A T x⟫_ℝ < 0 := by
  have hx' := mem_closedBall_zero_iff.2 hx.le
  rw [inwardField, inner_neg_right, neg_lt_zero]
  change 0 < innerSL ℝ x _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (h.intervalIntegrable x 0 T)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t _ ↦ ?_) h.pos
  · exact ((innerSL ℝ x).continuous.comp
      (h.contDiff_integrand.continuous.comp (Continuous.prodMk_right x))).intervalIntegrable 0 T
  · have h1 := h.inner_spaceDeriv_pos (-t) (h.norm_eq_one t hx)
    rwa [h.neg_apply t hx'] at h1

/-! ### The flow -/

/-- **The equivariant collar flow of the closed ball.** There is a smooth flow `Θ` on `X` that moves
the closed ball into the open ball in positive time, commutes with the action on the closed ball in
nonnegative time, and moves the sphere inwards at a positive rate for a short time. -/
theorem exists_inward_flow : ∃ Θ : ℝ × X → X, ContDiff ℝ ∞ Θ ∧ (∀ x, Θ (0, x) = x) ∧
    (∀ s t x, Θ (s + t, x) = Θ (s, Θ (t, x))) ∧ (∀ t x, 0 < t → ‖x‖ ≤ 1 → ‖Θ (t, x)‖ < 1) ∧
    (∀ s t x, 0 ≤ t → ‖x‖ ≤ 1 → Θ (t, A (s, x)) = A (s, Θ (t, x))) ∧
    ∃ (c t₀ : ℝ), 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, ∀ x, ‖x‖ = 1 → ‖Θ (t, x)‖ ^ 2 ≤ 1 - c * t := by
  obtain ⟨V, hV, hVc, hVD⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact (n := ⊤)
      (isCompact_closedBall (0 : X) 1) isOpen_univ (subset_univ _)
      h.contDiff_inwardField.contDiffOn
  have hVD' {x : X} (hx : x ∈ closedBall (0 : X) 1) : V x = inwardField A T x :=
    hVD.self_of_nhdsSet hx
  let V' : (x : X) → TangentSpace 𝓘(ℝ, X) x := V
  have hV' : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X).tangent ∞ fun x ↦ (⟨x, V' x⟩ : TangentBundle 𝓘(ℝ, X) X) :=
    contMDiff_vectorSpace_iff_contDiff.2 hV
  have hcomp := exists_globalIntegralCurve_of_compactSupport V' hV' hVc
  let Θ : ℝ × X → X := fun p ↦ curveAt V' hcomp p.2 p.1
  have hΘ : ContDiff ℝ ∞ Θ := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_curveAt V' hV' hcomp
  have hΘ0 (x : X) : Θ (0, x) = x := curveAt_zero V' hcomp x
  have hadd (s t : ℝ) (x : X) : Θ (s + t, x) = Θ (s, Θ (t, x)) := by
    rw [add_comm]
    exact curveAt_add V' (hV'.of_le (by simp)) hcomp x t s
  have hd (x : X) (t : ℝ) : HasDerivAt (fun t ↦ Θ (t, x)) (V (Θ (t, x))) t := by
    have h1 : HasFDerivAt (fun t ↦ Θ (t, x))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Θ (t, x)))) t :=
      (curveAt_integralCurve V' hcomp x t).hasFDerivAt
    simpa using h1.hasDerivAt
  have hn (x : X) (t : ℝ) : HasDerivAt (fun t ↦ ‖Θ (t, x)‖ ^ 2)
      (2 * ⟪Θ (t, x), V (Θ (t, x))⟫_ℝ) t := (hd x t).norm_sq
  have hneg {x : X} (hx : ‖x‖ = 1) : ⟪x, V x⟫_ℝ < 0 := by
    rw [hVD' (mem_closedBall_zero_iff.2 hx.le)]
    exact h.inner_inwardField_neg hx
  -- The closed ball is preserved in positive time.
  have hle {x : X} (hx : ‖x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) : ‖Θ (t, x)‖ ≤ 1 := by
    have h1 := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (B := fun _ ↦ 1)
      (B' := fun _ ↦ 0) (fun s _ ↦ (hn x s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hn x s).hasDerivWithinAt) (by rw [hΘ0]; exact pow_le_one₀ (norm_nonneg _) hx)
      (fun s ↦ hasDerivAt_const s 1) (fun s _ hs ↦ ?_) (right_mem_Icc.2 ht)
    · exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
    · have h2 := hneg ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (hs.trans (one_pow 2).symm))
      linarith
  have hlt (t : ℝ) (x : X) (ht : 0 < t) (hx : ‖x‖ ≤ 1) : ‖Θ (t, x)‖ < 1 := by
    refine (hle hx ht.le).lt_of_ne fun h1 ↦ ?_
    have h2 := (hasDerivAt_iff_tendsto_slope_left_right.1 (hn x t)).1
    refine absurd (ge_of_tendsto (b := 0) h2 ?_) (not_le.2 (by linarith [hneg h1]))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds ht)]
      with s (hs : s < t) hs0
    rw [slope_def_field, h1]
    refine div_nonneg_of_nonpos ?_ (sub_nonpos.2 hs.le)
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (hle hx (le_of_lt hs0))
    linarith
  refine ⟨Θ, hΘ, hΘ0, hadd, hlt, fun s t x ht hx ↦ ?_, ?_⟩
  · -- Both sides solve the same differential equation.
    obtain ⟨C, hC⟩ := hV.lipschitzWith_of_hasCompactSupport hVc (by simp)
    have hx' := mem_closedBall_zero_iff.2 hx
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ V) (s := fun _ ↦ univ) (K := C)
      (f := fun t ↦ Θ (t, A (s, x))) (g := fun t ↦ A (s, Θ (t, x))) (a := 0) (b := t)
      (fun _ _ ↦ hC.lipschitzOnWith) (fun r _ ↦ (hd _ r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd _ r).hasDerivWithinAt) (fun _ _ ↦ mem_univ _) (fun r _ ↦ ?_) (fun r hr ↦ ?_)
      (fun _ _ ↦ mem_univ _) ?_ (right_mem_Icc.2 ht)
    · exact ((h.hasFDerivAt s _).comp_hasDerivAt r (hd x r)).continuousAt.continuousWithinAt
    · have hr' := mem_closedBall_zero_iff.2 (hle hx hr.1)
      refine (((h.hasFDerivAt s _).comp_hasDerivAt r (hd x r)).congr_deriv ?_).hasDerivWithinAt
      rw [hVD' hr', h.spaceDeriv_inwardField s hr', hVD' (h.mapsTo s _ hr')]
    · simp only [hΘ0]
  · -- The rate on the sphere.
    let w : ℝ × X → ℝ := fun p ↦ 2 * ⟪Θ p, V (Θ p)⟫_ℝ
    have hw : Continuous w :=
      continuous_const.mul (hΘ.continuous.inner (hV.continuous.comp hΘ.continuous))
    obtain ⟨c, hc, hcw⟩ : ∃ c > 0, ∀ x ∈ sphere (0 : X) 1, w (0, x) < -c := by
      rcases (sphere (0 : X) 1).eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, fun x hx ↦ (h0 ▸ hx : x ∈ (∅ : Set X)).elim⟩
      · obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_sphere (0 : X) 1).exists_isMaxOn h0
          (hw.comp (Continuous.prodMk_right 0)).continuousOn
        have h1 : w (0, x₁) < 0 := by
          change 2 * ⟪Θ (0, x₁), V (Θ (0, x₁))⟫_ℝ < 0
          rw [hΘ0]
          linarith [hneg (mem_sphere_zero_iff_norm.1 hx₁)]
        refine ⟨-w (0, x₁) / 2, by linarith, fun x hx ↦ ?_⟩
        have h2 : w (0, x) ≤ w (0, x₁) := hmax hx
        linarith
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ sphere (0 : X) 1, w (t, x) < -c :=
      (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun x hx ↦
        hw.continuousAt.eventually (gt_mem_nhds (hcw x hx))
    obtain ⟨t₀, ht₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨c, t₀ / 2, hc, by positivity, fun t ht x hx ↦ ?_⟩
    have h1 := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (B := fun t ↦ 1 - c * t) (B' := fun _ ↦ -c)
      (fun s _ ↦ (hn x s).continuousAt.continuousWithinAt) (fun s _ ↦ (hn x s).hasDerivWithinAt)
      (by rw [hΘ0, hx]; simp) (by fun_prop)
      (fun s _ ↦ by simpa using (((hasDerivAt_id s).const_mul c).const_sub 1).hasDerivWithinAt)
      (fun s hs ↦ (hball (by
        rw [dist_zero_right, Real.norm_of_nonneg hs.1]
        linarith [hs.2, ht.2]) x (mem_sphere_zero_iff_norm.2 hx)).le) (right_mem_Icc.2 ht.1)
    exact h1

end BallAction

end TopComb.SemifreeDisks

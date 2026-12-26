module

public import TopComb.MetricCones.Topology
public import TopComb.MetricConvergence.ScaledSpace
public import TopComb.PointedConvergence.Cones

/-!
# Scaling and symmetries of cones

* `KCone.scaleEquiv`: the cone of curvature `κ / c²` is the cone of curvature `κ` with the metric
  multiplied by `c`. So up to scaling there are three kinds of cones: Euclidean cones (`κ = 0`),
  spherical suspensions (`κ = 1`) and hyperbolic cones (`κ = -1`).
* `KCone.homothety`: the **homotheties** of the Euclidean cone multiply the radii and the distances
  by `c`; `KCone.homothetyEquiv`, `KCone.isScaleInvariant_apex`.
* `KCone.reflection`: for `0 < κ` the reflection that exchanges the poles is an isometry.
-/

@[expose] public section

open Real Set TopComb.LengthSpaces TopComb.MetricConvergence
  TopComb.PointedConvergence

noncomputable section

namespace TopComb.MetricCones.KCone

variable {X : Type*} [PseudoEMetricSpace X] {κ c r : ℝ}

/-! ### Scaling the curvature -/

theorem sqrt_div_sq (hc : 0 < c) (κ : ℝ) : √(κ / c ^ 2) = √κ / c := by
  rw [sqrt_div' _ (sq_nonneg c), sqrt_sq hc.le]

theorem isPolarMap_scale (hc : 0 < c) :
    haveI : NeZero c := ⟨hc.ne'⟩
    IsPolarMap (κ / c ^ 2) (fun r (x : X) => toScaled c (mk κ (r / c) x)) (toScaled c apex)
      (toScaled c coapex) := by
  have : NeZero c := ⟨hc.ne'⟩
  have h {r : ℝ} (hr' : √(κ / c ^ 2) * r ≤ π) : √κ * (r / c) ≤ π := by
    rwa [sqrt_div_sq hc, div_mul_comm, mul_comm] at hr'
  refine ⟨fun r x s y hr hr' hs hs' => ?_, fun r x hr hr' => ?_, fun r x hr hr' => ?_, ?_⟩
  · rw [dist_toScaled, dist_mk_mk (div_nonneg hr hc.le) (h hr') (div_nonneg hs hc.le) (h hs'),
      abs_of_pos hc, ← sideDist_div_sq_mul hc, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
  · rw [dist_toScaled, dist_apex_left, radius_mk (div_nonneg hr hc.le) (h hr'), abs_of_pos hc,
      mul_div_cancel₀ _ hc.ne']
  · rw [dist_toScaled, dist_coapex_left, radius_mk (div_nonneg hr hc.le) (h hr'), ← abs_mul,
      mul_sub, mul_div_cancel₀ _ hc.ne', sqrt_div_sq hc, div_div_eq_mul_div, mul_comm c,
      div_mul_eq_mul_div]
  · rw [dist_toScaled, dist_apex_left, radius_coapex, abs_of_pos hc, sqrt_div_sq hc,
      div_div_eq_mul_div, mul_comm c, div_mul_eq_mul_div]

/-- **Scaling**: the cone of curvature `κ / c²` over `X` is the cone of curvature `κ` with the
metric multiplied by `c`. The point `(r, x)` corresponds to the point `(r / c, x)`. -/
def scaleEquiv (κ : ℝ) (X : Type*) [PseudoEMetricSpace X] (hc : 0 < c) :
    KCone (κ / c ^ 2) X ≃ᵢ ScaledSpace c (KCone κ X) :=
  haveI : NeZero c := ⟨hc.ne'⟩
  equivOfPolar (isPolarMap_scale hc) fun z => by
    obtain ⟨p, rfl⟩ := (toScaled c).surjective z
    rcases p.eq_apex_or_eq_coapex_or_exists with h | h | ⟨r, x, hr, hr', h⟩
    · exact .inl (by rw [h])
    · exact .inr (.inl (by rw [h]))
    · refine .inr (.inr ⟨c * r, x, by positivity, ?_, by rw [mul_div_cancel_left₀ _ hc.ne', h]⟩)
      rw [sqrt_div_sq hc, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hc.ne']
      exact hr'.le

theorem scaleEquiv_mk (hc : 0 < c) (hr : 0 ≤ r) (hr' : √κ * r ≤ c * π) (x : X) :
    scaleEquiv κ X hc (mk (κ / c ^ 2) r x) = toScaled c (mk κ (r / c) x) :=
  haveI : NeZero c := ⟨hc.ne'⟩
  equivOfPolar_mk _ _ hr (by rwa [sqrt_div_sq hc, div_mul_eq_mul_div, div_le_iff₀' hc]) x

/-! ### Homotheties of the Euclidean cone -/

open scoped Classical in
/-- The **homothety** of the Euclidean cone with the centre at the apex and the factor `c ≥ 0`. -/
def homothety (c : ℝ) (p : KCone 0 X) : KCone 0 X :=
  if h : Nonempty X then mk 0 (c * radius p) (haveI := h; p.exists_eq_mk.choose) else apex

theorem homothety_mk (hc : 0 ≤ c) (hr : 0 ≤ r) (x : X) :
    homothety c (mk 0 r x) = mk 0 (c * r) x := by
  have h : Nonempty X := ⟨x⟩
  have h0 {t : ℝ} : √0 * t ≤ π := by simp [pi_pos.le]
  have h1 := (mk 0 r x).exists_eq_mk.choose_spec
  rw [homothety, dite_eq_left h]
  generalize (mk 0 r x).exists_eq_mk.choose = y at h1 ⊢
  rw [radius_mk hr h0] at h1 ⊢
  rw [mk_eq_mk_iff (by positivity) h0 (by positivity) h0]
  rcases ((mk_eq_mk_iff hr h0 hr h0).1 h1).2 with h2 | h2 | h2
  · exact ⟨rfl, .inl (by rw [h2, mul_zero])⟩
  · simp [pi_pos.ne] at h2
  · exact ⟨rfl, .inr (.inr (by rwa [edist_comm]))⟩

@[simp] theorem homothety_apex (c : ℝ) : homothety c (apex : KCone 0 X) = apex := by
  rw [homothety]
  split_ifs
  · have h : c * radius (apex : KCone 0 X) = 0 := by rw [radius_apex, mul_zero]
    generalize_proofs h1
    exact (congrArg (fun t => mk 0 t h1.choose) h).trans (mk_zero _)
  · rfl

/-- In the Euclidean cone over the empty space there is only the apex. -/
private theorem eq_apex_of_isEmpty [IsEmpty X] (p : KCone 0 X) : p = apex := by
  rcases p.eq_apex_or_eq_coapex_or_exists with h | h | ⟨-, x, -⟩
  · exact h
  · rw [h, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
  · exact isEmptyElim x

/-- **Homotheties multiply the distances of the Euclidean cone** by their factor. -/
theorem dist_homothety (hc : 0 ≤ c) (p q : KCone 0 X) :
    dist (homothety c p) (homothety c q) = c * dist p q := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [eq_apex_of_isEmpty p, eq_apex_of_isEmpty q, homothety_apex, dist_self, mul_zero]
  obtain ⟨x, hx⟩ := p.exists_eq_mk
  obtain ⟨y, hy⟩ := q.exists_eq_mk
  have h0 {t : ℝ} : √0 * t ≤ π := by simp [pi_pos.le]
  have hp := radius_nonneg p
  have hq := radius_nonneg q
  rw [hx, hy, homothety_mk hc hp, homothety_mk hc hq, dist_mk_mk (by positivity) h0
    (by positivity) h0, dist_mk_mk hp h0 hq h0]
  rw [← sq_eq_sq₀ (sideDist_nonneg _ _ _ _) (mul_nonneg hc (sideDist_nonneg _ _ _ _)), mul_pow,
    sideDist_zero_curvature_sq (by positivity) (by positivity), sideDist_zero_curvature_sq hp hq]
  ring

theorem radius_homothety (hc : 0 ≤ c) (p : KCone 0 X) : radius (homothety c p) = c * radius p := by
  rw [← dist_apex_left, ← dist_apex_left, ← dist_homothety hc, homothety_apex]

theorem homothety_homothety {b : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (p : KCone 0 X) :
    homothety b (homothety c p) = homothety (b * c) p := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [eq_apex_of_isEmpty p, homothety_apex, homothety_apex, homothety_apex]
  obtain ⟨x, hx⟩ := p.exists_eq_mk
  have hp := radius_nonneg p
  rw [hx, homothety_mk hc hp, homothety_mk hb (mul_nonneg hc hp),
    homothety_mk (mul_nonneg hb hc) hp, mul_assoc]

@[simp] theorem homothety_one (p : KCone 0 X) : homothety 1 p = p := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [eq_apex_of_isEmpty p, homothety_apex]
  obtain ⟨x, hx⟩ := p.exists_eq_mk
  rw [hx, homothety_mk zero_le_one (radius_nonneg p), one_mul]

/-- The Euclidean cone is isometric to itself with the metric multiplied by `c > 0`. -/
def homothetyEquiv (X : Type*) [PseudoEMetricSpace X] (hc : 0 < c) :
    KCone 0 X ≃ᵢ ScaledSpace c (KCone 0 X) where
  toFun p := toScaled c (homothety c⁻¹ p)
  invFun p := homothety c ((toScaled c).symm p)
  left_inv p := by
    change homothety c (homothety c⁻¹ p) = p
    rw [homothety_homothety hc.le (inv_nonneg.2 hc.le),
      mul_inv_cancel₀ hc.ne', homothety_one]
  right_inv p := by
    change toScaled c (homothety c⁻¹ (homothety c ((toScaled c).symm p))) = p
    rw [homothety_homothety (inv_nonneg.2 hc.le) hc.le, inv_mul_cancel₀ hc.ne', homothety_one,
      Equiv.apply_symm_apply]
  isometry_toFun := by
    have : NeZero c := ⟨hc.ne'⟩
    refine Isometry.of_dist_eq fun p q => ?_
    rw [dist_toScaled, dist_homothety (inv_nonneg.2 hc.le), abs_of_pos hc,
      mul_inv_cancel_left₀ hc.ne']

theorem homothetyEquiv_apex (hc : 0 < c) :
    homothetyEquiv X hc apex = toScaled c apex := congrArg (toScaled c) (homothety_apex _)

/-- **The Euclidean cone with its apex is scale invariant.** So it is its own tangent cone and its
own asymptotic cone. -/
theorem isScaleInvariant_apex : IsScaleInvariant (apex : KCone 0 X) := fun _ hc =>
  ⟨(homothetyEquiv X hc).symm, by rw [← homothetyEquiv_apex hc, IsometryEquiv.symm_apply_apply]⟩

/-! ### The reflection -/

theorem isPolarMap_reflection (hκ : 0 < κ) :
    IsPolarMap κ (fun r (x : X) => mk κ (π / √κ - r) x) coapex apex := by
  have h {r : ℝ} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) : 0 ≤ π / √κ - r ∧ √κ * (π / √κ - r) ≤ π := by
    refine ⟨sub_nonneg.2 ((sqrt_mul_le_iff hκ).1 hr'), ?_⟩
    rw [mul_sub, mul_div_cancel₀ _ (sqrt_pos.2 hκ).ne']
    exact sub_le_self _ (mul_nonneg (sqrt_nonneg κ) hr)
  refine ⟨fun r x s y hr hr' hs hs' => ?_, fun r x hr hr' => ?_, fun r x hr hr' => ?_, ?_⟩
  · rw [dist_mk_mk (h hr hr').1 (h hr hr').2 (h hs hs').1 (h hs hs').2, sideDist_reflect hκ]
  · rw [dist_coapex_left, radius_mk (h hr hr').1 (h hr hr').2, sub_sub_cancel, abs_of_nonneg hr]
  · rw [dist_apex_left, radius_mk (h hr hr').1 (h hr hr').2, abs_of_nonneg (h hr hr').1]
  · rw [dist_coapex_left, radius_apex, sub_zero, abs_of_nonneg (by positivity)]

/-- **The reflection** of a cone of curvature `κ > 0`, for example of a spherical suspension,
exchanges the poles and maps `(r, x)` to `(π / √κ - r, x)`. -/
def reflection (hκ : 0 < κ) (X : Type*) [PseudoEMetricSpace X] : KCone κ X ≃ᵢ KCone κ X :=
  equivOfPolar (isPolarMap_reflection hκ) fun z => by
    rcases z.eq_apex_or_eq_coapex_or_exists with h | h | ⟨r, x, hr, hr', h⟩
    · exact .inr (.inl h)
    · exact .inl h
    · refine .inr (.inr ⟨π / √κ - r, x, sub_nonneg.2 ((sqrt_mul_le_iff hκ).1 hr'.le), ?_,
        by rw [sub_sub_cancel, h]⟩)
      rw [mul_sub, mul_div_cancel₀ _ (sqrt_pos.2 hκ).ne']
      exact sub_le_self _ (by positivity)

theorem reflection_mk (hκ : 0 < κ) (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (x : X) :
    reflection hκ X (mk κ r x) = mk κ (π / √κ - r) x := equivOfPolar_mk _ _ hr hr' x

@[simp] theorem reflection_apex (hκ : 0 < κ) : reflection hκ X apex = coapex :=
  equivOfPolar_apex _ _

end TopComb.MetricCones.KCone

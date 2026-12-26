module

public import TopComb.FermiCoordinates.Overview

/-!
# Chapter 6, Section 5: comparison of circles by the evolution of their geodesic curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 239: Exercise 6.5.5.

The proof of Theorem 6.5.4 compares the lengths `G` of the coordinate vector fields `∂/∂y` of polar
coordinates on two surfaces. Theorem 6.5.1 gives this comparison by the equation of Jacobi. Here it
is derived from the equation `dk_g/dr = k_g² + K` of Lemma 6.4.7 for the circles about the centres,
which are equidistant families. Exercise 6.4.10 is not applied directly, since the curvatures of
the circles tend to `-∞` for `r → 0`; its argument is applied to the function
`G G' (k_g' - k_g)`, which tends to zero.

The curve `geodesicCircle b r` is the circle `t ↦ exp_p (r b(e^{it}))` of radius `r` about `p`,
where `b` is a linear isometry from `ℂ` to the tangent plane at `p`. The number `G` is the length of
its velocity.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.FermiCoordinates TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

namespace MetricGeometry

/-- Two solutions of the equations `g' = -k g`, `k' = k² + K` on `(0, R)` with `g(0) = 0`,
`g'(0) = 1` for functions `K ≤ L` satisfy `k ≤ l` and `h ≤ g`. -/
private theorem riccati_comparison {g h k l K L : ℝ → ℝ} {R : ℝ}
    (hg : ∀ r ∈ Ioo 0 R, HasDerivAt g (-(k r * g r)) r)
    (hh : ∀ r ∈ Ioo 0 R, HasDerivAt h (-(l r * h r)) r)
    (hk : ∀ r ∈ Ioo 0 R, HasDerivAt k (k r ^ 2 + K r) r)
    (hl : ∀ r ∈ Ioo 0 R, HasDerivAt l (l r ^ 2 + L r) r)
    (hg0 : ∀ r ∈ Ioo 0 R, 0 < g r) (hh0 : ∀ r ∈ Ioo 0 R, 0 < h r)
    (hKL : ∀ r ∈ Ioo 0 R, K r ≤ L r)
    (hg1 : Tendsto (fun r ↦ g r / r) (𝓝[>] 0) (𝓝 1))
    (hh1 : Tendsto (fun r ↦ h r / r) (𝓝[>] 0) (𝓝 1))
    (hg2 : Tendsto (fun r ↦ -(k r * g r)) (𝓝[>] 0) (𝓝 1))
    (hh2 : Tendsto (fun r ↦ -(l r * h r)) (𝓝[>] 0) (𝓝 1)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    k r ≤ l r ∧ h r ≤ g r := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h0 {f : ℝ → ℝ} (hf : Tendsto (fun r ↦ f r / r) (𝓝[>] 0) (𝓝 1)) :
      Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have := hf.mul hid
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt hr)
  -- a function with nonnegative derivative is at least its limit at zero
  have key {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ r ∈ Ioo 0 R, HasDerivAt f (f' r) r)
      (hf' : ∀ r ∈ Ioo 0 R, 0 ≤ f' r) (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) {r : ℝ}
      (hr : r ∈ Ioo 0 R) : c ≤ f r := by
    have hm : MonotoneOn f (Ioo 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
        (fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioo]
      · exact fun r hr ↦ (hf r hr).differentiableAt.differentiableWithinAt
      · exact fun r hr ↦ (hf r hr).deriv ▸ hf' r hr
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
    exact hm ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2.le
  have hW (r : ℝ) (hr : r ∈ Ioo 0 R) : 0 ≤ g r * h r * (l r - k r) := by
    refine key (f := fun r ↦ g r * h r * (l r - k r))
      (f' := fun r ↦ g r * h r * (L r - K r)) (fun r hr ↦ ?_) (fun r hr ↦ ?_) ?_ hr
    · exact (((hg r hr).mul (hh r hr)).mul ((hl r hr).sub (hk r hr))).congr_deriv (by
        simp only [Pi.mul_apply, Pi.sub_apply]; ring)
    · exact mul_nonneg (mul_nonneg (hg0 r hr).le (hh0 r hr).le) (sub_nonneg.2 (hKL r hr))
    · have := ((h0 hh1).mul hg2).sub ((h0 hg1).mul hh2)
      simp only [zero_mul, sub_zero] at this
      exact this.congr fun r ↦ by ring
  have hkl (r : ℝ) (hr : r ∈ Ioo 0 R) : k r ≤ l r :=
    sub_nonneg.1 (nonneg_of_mul_nonneg_right (hW r hr) (mul_pos (hg0 r hr) (hh0 r hr)))
  refine ⟨hkl r hr, ?_⟩
  have h3 := key (f := fun r ↦ g r / h r) (f' := fun r ↦ g r / h r * (l r - k r)) (c := 1)
    (fun r hr ↦ ((hg r hr).div (hh r hr) (hh0 r hr).ne').congr_deriv (by
      have := (hh0 r hr).ne'
      field_simp
      ring))
    (fun r hr ↦ mul_nonneg (div_nonneg (hg0 r hr).le (hh0 r hr).le)
      (sub_nonneg.2 (hkl r hr))) (by
      have := hg1.div hh1 one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_div_div_cancel_right₀ (ne_of_gt hr) _ _) hr
  rwa [le_div_iff₀ (hh0 r hr), one_mul] at h3

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω] [T2Space Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] {p : Ω}

/-- The data of the circles about a point for `riccati_comparison`. -/
private theorem circle_data (hdim : Module.finrank ℝ E = 2) (b : ℂ →ₗᵢ[ℝ] TangentSpace I p)
    {R t : ℝ} {K : ℝ → ℝ} (hD : ∀ r ∈ Ioo 0 R, r • b (circleMap 0 1 t) ∈ expDomain I Ω p ∧
      curveVelocity I (geodesicCircle b r) t ≠ 0)
    (hK : ∀ r ∈ Ioo 0 R, (leviCivitaConnection I Ω).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (geodesicCircle b r t) (K r)) (hR : 0 < R) :
    let k := fun r ↦ familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t)
    let g := polarJacobian p (b (circleMap 0 1 t)) (b (circleMap 0 1 t * Complex.I))
    (∀ r ∈ Ioo 0 R, g r = ‖curveVelocity I (geodesicCircle b r) t‖) ∧
      (∀ r ∈ Ioo 0 R, HasDerivAt g (-(k r * g r)) r) ∧
      (∀ r ∈ Ioo 0 R, HasDerivAt k (k r ^ 2 + K r) r) ∧ (∀ r ∈ Ioo 0 R, 0 < g r) ∧
      Tendsto (fun r ↦ g r / r) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r ↦ -(k r * g r)) (𝓝[>] 0) (𝓝 1) := by
  intro k g
  have hF := isEquidistantFamily_geodesicCircle b
  have hgv (r : ℝ) (hr : r • b (circleMap 0 1 t) ∈ expDomain I Ω p) :
      g r = ‖curveVelocity I (geodesicCircle b r) t‖ :=
    (norm_curveVelocity_geodesicCircle b hr).symm
  have hG (r : ℝ) (hr : r • b (circleMap 0 1 t) ∈ expDomain I Ω p) :
      √(coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t)) = g r := by
    rw [coeffG_geodesicCircle b hr, Real.sqrt_sq (norm_nonneg _), hgv r hr]
  have hG0 (r : ℝ) (hr : r ∈ Ioo 0 R) :
      coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t) ≠ 0 := by
    rw [coeffG_geodesicCircle b (hD r hr).1]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hD r hr).2)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt g (-(k r * g r)) r := by
    have h1 := hF.hasDerivAt_sqrt_coeffG (z := (r, t)) (hD r hr).1 (hG0 r hr)
    rw [hG r (hD r hr).1] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact (hG s (hD s hs).1).symm
  have hw : ‖b (circleMap 0 1 t * Complex.I)‖ = 1 := by
    rw [b.norm_map, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_one]
  refine ⟨fun r hr ↦ hgv r (hD r hr).1, hd, fun r hr ↦
    hF.hasDerivAt_familyCurvature (z := (r, t)) (hD r hr).1 hdim (hG0 r hr) (hK r hr),
    fun r hr ↦ ?_, ?_, ?_⟩
  · rw [hgv r (hD r hr).1]
    exact norm_pos_iff.2 (hD r hr).2
  · rw [← hw]
    exact tendsto_polarJacobian_div p _ _
  · rw [← hw]
    refine (tendsto_deriv_polarJacobian_zero p (b (circleMap 0 1 t)) _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr using (hd r hr).deriv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {Ω' : Type*} [TopologicalSpace Ω'] [ChartedSpace H' Ω'] [T2Space Ω'] [IsManifold J ∞ Ω']
  [RiemannianBundle (fun x : Ω' ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : Ω' ↦ TangentSpace J x)] {q : Ω'}

/-- **Exercise 6.5.5** (p. 239), the step of the proof of Theorem 6.5.4 that uses Theorem 6.5.1,
derived from Lemma 6.4.7: let `γ_r` and `σ_r` be the circles of radius `r` about points of two
surfaces, regular for `0 < r < R`, such that `K(γ_r(t)) ≤ K'(σ_r(t))`. Then the geodesic curvatures
with respect to the outward normals satisfy `k_g(γ_r) ≤ k_g(σ_r)` at `t`, and the lengths of the
coordinate vectors satisfy `G(r, t) ≥ G'(r, t)`. -/
theorem exercise_6_5_5 (hdim : Module.finrank ℝ E = 2) (hdim' : Module.finrank ℝ E' = 2)
    (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) (b' : ℂ →ₗᵢ[ℝ] TangentSpace J q) {R t : ℝ} {K K' : ℝ → ℝ}
    (hD : ∀ r ∈ Ioo 0 R, r • b (circleMap 0 1 t) ∈ expDomain I Ω p ∧
      curveVelocity I (geodesicCircle b r) t ≠ 0)
    (hD' : ∀ r ∈ Ioo 0 R, r • b' (circleMap 0 1 t) ∈ expDomain J Ω' q ∧
      curveVelocity J (geodesicCircle b' r) t ≠ 0)
    (hK : ∀ r ∈ Ioo 0 R, (leviCivitaConnection I Ω).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (geodesicCircle b r t) (K r))
    (hK' : ∀ r ∈ Ioo 0 R, (leviCivitaConnection J Ω').HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) (geodesicCircle b' r t) (K' r))
    (hle : ∀ r ∈ Ioo 0 R, K r ≤ K' r) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t) ≤
        familyCurvature J (fun z : ℝ × ℝ ↦ geodesicCircle b' z.1 z.2) (r, t) ∧
      ‖curveVelocity J (geodesicCircle b' r) t‖ ≤ ‖curveVelocity I (geodesicCircle b r) t‖ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := circle_data hdim b hD hK (hr.1.trans hr.2)
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := circle_data hdim' b' hD' hK' (hr.1.trans hr.2)
  rw [← h1 r hr, ← h1' r hr]
  exact riccati_comparison h2 h2' h3 h3' h4 h4' hle h5 h5' h6 h6' hr

end Circle

end MetricGeometry

module

public import TopComb.RiemannianMetrics.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Circle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# Normal coordinates and the Gauss lemma

A coordinate system `φ (x, y)` of a Riemannian manifold, where `x` is a real number and `y` is a
vector, is a system of *normal coordinates* if its `x`-lines are geodesics parametrized by arc
length and the coordinate vector `X` is orthogonal to the other coordinate vectors for `x = 0`
(`IsNormalCoordinateSystem`). On a surface `y` is a number as well. Coordinates that degenerate for
`x = 0`, such as the polar coordinates `exp_p (x • (cos y, sin y))` in the tangent space, are
included.

## Main results

* `IsNormalCoordinateSystem.coordMetric_eq_zero`: **the Gauss lemma**: `X` is orthogonal to the other
  coordinate vectors everywhere.
* `isNormalCoordinateSystem_of_coordMetric`: conversely, a nondegenerate coordinate system with
  `⟪X, X⟫ = 1` in which `X` is orthogonal to the other coordinate vectors is normal.
* `isNormalCoordinateSystem_geodesicCircle`: the polar coordinates defined by the exponential map
  are normal coordinates; `coeffE_geodesicCircle`, `coeffF_geodesicCircle` and
  `coeffG_geodesicCircle` are the metric coefficients.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.2.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.RiemannianMetrics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {φ : ℝ × F → M} {D : Set (ℝ × F)}

variable (I) in
/-- **Normal coordinates** on a set `D`: the `x`-lines are geodesics parametrized by arc length, and
the coordinate vector `X` is orthogonal to the other coordinate vectors for `x = 0`. -/
structure IsNormalCoordinateSystem (φ : ℝ × F → M) (D : Set (ℝ × F)) : Prop where
  /-- The `x`-lines are geodesics. -/
  isGeodesicCurveOn (y : F) : IsGeodesicCurveOn I (fun x ↦ φ (x, y)) {x | (x, y) ∈ D}
  /-- The `x`-lines are parametrized by arc length. -/
  norm_curveVelocity (x : ℝ) (y : F) (h : (x, y) ∈ D) :
    ‖curveVelocity I (fun x ↦ φ (x, y)) x‖ = 1
  /-- The coordinate vectors are orthogonal for `x = 0`. -/
  coordMetric_zero (y w : F) (h : ((0 : ℝ), y) ∈ D) :
    coordMetric I φ (0, y) (1, 0) (0, w) = 0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The scalar square of the coordinate vector `X` is the square of the speed of the `x`-line. -/
theorem coordMetric_one_zero {x : ℝ} {y : F}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × F) I φ (x, y)) :
    coordMetric I φ (x, y) (1, 0) (1, 0) = ‖curveVelocity I (fun x ↦ φ (x, y)) x‖ ^ 2 := by
  have h : HasDerivAt (fun x : ℝ ↦ (x, y)) ((1, 0) : ℝ × F) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h1 := curveVelocity_comp (φ := φ) (c := fun x : ℝ ↦ (x, y)) hφ h.differentiableAt
  rw [h.deriv] at h1
  rw [coordMetric_self, ← h1]; rfl

/-- The scalar product of the acceleration of an `x`-line with a coordinate vector, and the
derivative of the corresponding metric coefficient along this line, if the `x`-lines have unit
speed. -/
theorem hasDerivAt_coordMetric_one_zero (hD : IsOpen D)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × F) I 2 φ D)
    (hE : ∀ z ∈ D, coordMetric I φ z (1, 0) (1, 0) = 1) {x : ℝ} {y : F} (h : (x, y) ∈ D)
    (w : ℝ × F) : HasDerivAt (fun r ↦ coordMetric I φ (r, y) (1, 0) w)
      (inner ℝ (acceleration (leviCivitaConnection I M) (fun x ↦ φ (x, y)) x)
        (coordVector I φ (x, y) w)) x := by
  have hc (r : ℝ) : HasDerivAt (fun x : ℝ ↦ (x, y)) ((1, 0) : ℝ × F) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
  have h1 := hasDerivAt_coordMetric_deriv (I := I) (φ := φ) (c := fun x : ℝ ↦ (x, y)) (t := x)
    (hφ.contMDiffAt (hD.mem_nhds h)) (contDiffAt_id.prodMk contDiffAt_const) w
  have h2 : fderiv ℝ (fun z ↦ coordMetric I φ z (1, 0) (1, 0)) (x, y) = 0 := by
    have : (fun z ↦ coordMetric I φ z (1, 0) (1, 0)) =ᶠ[𝓝 (x, y)] fun _ ↦ 1 :=
      mem_of_superset (hD.mem_nhds h) hE
    rw [this.fderiv_eq, fderiv_fun_const]; rfl
  simp only [(hc _).deriv, h2, zero_apply, mul_zero, add_zero] at h1
  exact h1

/-- **The Gauss lemma.** In normal coordinates the coordinate vector `X` is orthogonal to the other
coordinate vectors at every point `(x, y)` that is joined to `(0, y)` by a segment in the domain.
The coordinate system may be degenerate. -/
theorem IsNormalCoordinateSystem.coordMetric_eq_zero (h : IsNormalCoordinateSystem I φ D)
    (hD : IsOpen D) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × F) I 2 φ D) {x : ℝ} {y : F}
    (hx : ∀ r ∈ uIcc 0 x, (r, y) ∈ D) (w : F) :
    coordMetric I φ (x, y) (1, 0) (0, w) = 0 := by
  have hE : ∀ z ∈ D, coordMetric I φ z (1, 0) (1, 0) = 1 := fun z hz ↦ by
    rw [coordMetric_one_zero ((hφ.contMDiffAt (hD.mem_nhds hz)).mdifferentiableAt two_ne_zero),
      h.norm_curveVelocity _ _ hz, one_pow]
  have hopen : IsOpen {x : ℝ | (x, y) ∈ D} := hD.preimage (by fun_prop)
  have key : ∀ r ∈ uIcc 0 x, HasDerivWithinAt (fun r ↦ coordMetric I φ (r, y) (1, 0) (0, w)) 0
      (uIcc 0 x) r := fun r hr ↦ by
    have h1 := hasDerivAt_coordMetric_one_zero hD hφ hE (hx r hr) (0, w)
    rw [((isGeodesicCurveOn_iff_of_isOpen hopen).1 (h.isGeodesicCurveOn y)).2 r (hx r hr),
      inner_zero_left] at h1
    exact h1.hasDerivWithinAt
  have h1 := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) key
    (fun _ _ ↦ norm_zero.le) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  exact h1.trans (h.coordMetric_zero y w (hx 0 left_mem_uIcc))

/-- **Coordinates with `⟪X, X⟫ = 1` and `X` orthogonal to the other coordinate vectors are normal**,
if the coordinate system is not degenerate. -/
theorem isNormalCoordinateSystem_of_coordMetric (hD : IsOpen D)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × F) I 2 φ D)
    (hsurj : ∀ z ∈ D, Function.Surjective (coordVector I φ z))
    (hE : ∀ z ∈ D, coordMetric I φ z (1, 0) (1, 0) = 1)
    (hF : ∀ z ∈ D, ∀ w, coordMetric I φ z (1, 0) (0, w) = 0) : IsNormalCoordinateSystem I φ D where
  isGeodesicCurveOn y := by
    have hopen : IsOpen {x : ℝ | (x, y) ∈ D} := hD.preimage (by fun_prop)
    refine (isGeodesicCurveOn_iff_of_isOpen hopen).2 ⟨?_, fun x hx ↦ ?_⟩
    · exact hφ.comp (t := D) (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun x hx ↦ hx
    · refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
      obtain ⟨w, hw⟩ := hsurj _ hx (acceleration (leviCivitaConnection I M) (fun x ↦ φ (x, y)) x)
      nth_rw 2 [← hw]
      refine (hasDerivAt_coordMetric_one_zero hD hφ hE hx w).unique ?_
      have h1 : (fun r ↦ coordMetric I φ (r, y) (1, 0) w) =ᶠ[𝓝 x] fun _ ↦ w.1 := by
        filter_upwards [hopen.mem_nhds hx] with r hr
        have : w = w.1 • ((1, 0) : ℝ × F) + (0, w.2) := by ext <;> simp
        rw [this, coordMetric_add_right, coordMetric_smul_right, hE _ hr, hF _ hr]; simp
      exact (hasDerivAt_const x w.1).congr_of_eventuallyEq h1
  norm_curveVelocity x y h := by
    have h1 := coordMetric_one_zero
      ((hφ.contMDiffAt (hD.mem_nhds h)).mdifferentiableAt two_ne_zero)
    rw [hE _ h] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (h1.symm.trans (one_pow 2).symm)
  coordMetric_zero y w h := hF _ h w

/-! ### Polar coordinates in the tangent plane -/

section Polar

variable [I.Boundaryless] [T2Space M] {p : M} (b : ℂ →ₗᵢ[ℝ] TangentSpace I p)

/-- The domain of the polar coordinates in the tangent plane is open. -/
theorem isOpen_setOf_smul_mem_expDomain :
    IsOpen {z : ℝ × ℝ | z.1 • b (circleMap 0 1 z.2) ∈ expDomain I M p} := by
  exact (isOpen_expDomain (I := I) p).preimage (continuous_fst.smul
    (b.continuous.comp ((continuous_circleMap 0 1).comp continuous_snd)))

/-- The polar coordinates `exp_p (r • (cos ρ, sin ρ))` are smooth functions of `r` and `ρ`. -/
theorem contMDiffOn_geodesicCircle_prod :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2)
      {z : ℝ × ℝ | z.1 • b (circleMap 0 1 z.2) ∈ expDomain I M p} := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ z.1 • b (circleMap 0 1 z.2) :=
    contDiff_fst.smul (b.contDiff.comp ((contDiff_circleMap 0 1).comp contDiff_snd))
  simp only [geodesicCircle_def]
  exact (contMDiffOn_riemannianExp (I := I) p).comp h.contMDiff.contMDiffOn fun z hz ↦ hz

/-- **The polar coordinates `exp_p (r • (cos ρ, sin ρ))` in the tangent plane are normal
coordinates**, on the set of all `(r, ρ)` for which the exponential map is defined. -/
theorem isNormalCoordinateSystem_geodesicCircle :
    IsNormalCoordinateSystem I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2)
      {z : ℝ × ℝ | z.1 • b (circleMap 0 1 z.2) ∈ expDomain I M p} := by
  have hn (ρ : ℝ) : ‖b (circleMap 0 1 ρ)‖ = 1 := by simp
  have hset (ρ : ℝ) : {x : ℝ | (x, ρ) ∈ {z : ℝ × ℝ | z.1 • b (circleMap 0 1 z.2) ∈
      expDomain I M p}} = geodesicInterval I M p (b (circleMap 0 1 ρ)) :=
    Set.ext fun r ↦ mem_geodesicInterval_iff_smul_mem_expDomain.symm
  have hcurve (ρ : ℝ) : (fun r ↦ geodesicCircle b r ρ) =
      maximalGeodesic I M p (b (circleMap 0 1 ρ)) := funext fun r ↦ by
    rw [geodesicCircle_def, riemannianExp_smul]
  refine ⟨fun ρ ↦ ?_, fun r ρ h ↦ ?_, fun ρ w h ↦ ?_⟩
  · rw [hset ρ]
    change IsGeodesicCurveOn I (fun r ↦ geodesicCircle b r ρ) _
    rw [hcurve ρ]
    exact (isGeodesicCurveOnFrom_maximalGeodesic p _).isGeodesicCurveOn
  · change ‖curveVelocity I (fun r ↦ geodesicCircle b r ρ) r‖ = 1
    have h' : r ∈ geodesicInterval I M p (b (circleMap 0 1 ρ)) := by rw [← hset ρ]; exact h
    have h1 : ∀ γ : ℝ → M, γ = maximalGeodesic I M p (b (circleMap 0 1 ρ)) →
        ‖curveVelocity I γ r‖ = 1 := by
      rintro γ rfl
      rw [norm_curveVelocity_maximalGeodesic h', hn]
    exact h1 _ (hcurve ρ)
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (0, ρ) :=
      ((contMDiffOn_geodesicCircle_prod b).contMDiffAt
        ((isOpen_setOf_smul_mem_expDomain b).mem_nhds h)).mdifferentiableAt (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s)) (0, 1) ρ :=
      (hasDerivAt_const ρ 0).prodMk (hasDerivAt_id ρ)
    have h3 := curveVelocity_comp (I := I) (t := ρ) (c := fun s : ℝ ↦ ((0 : ℝ), s))
      (φ := fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) h1 h2.differentiableAt
    have h4 : (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) ∘ (fun s : ℝ ↦ ((0 : ℝ), s)) =
        fun _ ↦ p := funext fun s ↦ geodesicCircle_zero b _
    have h5 : ∀ γ : ℝ → M, γ = (fun _ ↦ p) → curveVelocity I γ ρ = 0 := by
      rintro γ rfl
      exact curveVelocity_const p
    rw [h5 _ h4, h2.deriv] at h3
    have h6 : ((0, w) : ℝ × ℝ) = w • (0, 1) := by ext <;> simp
    rw [h6, coordMetric_smul_right, coordMetric, ← h3, inner_zero_right, mul_zero]

variable {r ρ : ℝ} (h : r • b (circleMap 0 1 ρ) ∈ expDomain I M p)
include h

private theorem mdifferentiableAt_geodesicCircle_prod :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) :=
  ((contMDiffOn_geodesicCircle_prod b).contMDiffAt
    ((isOpen_setOf_smul_mem_expDomain b).mem_nhds h)).mdifferentiableAt (by simp)

/-- In polar coordinates about a point the metric coefficient `E` is `1`. -/
theorem coeffE_geodesicCircle :
    coeffE I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) = 1 := by
  rw [coeffE, coordMetric_one_zero (mdifferentiableAt_geodesicCircle_prod b h),
    (isNormalCoordinateSystem_geodesicCircle b).norm_curveVelocity r ρ h, one_pow]

/-- In polar coordinates about a point the metric coefficient `F` vanishes. -/
theorem coeffF_geodesicCircle :
    coeffF I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) = 0 := by
  refine (isNormalCoordinateSystem_geodesicCircle b).coordMetric_eq_zero
    (isOpen_setOf_smul_mem_expDomain b) ((contMDiffOn_geodesicCircle_prod b).of_le (by simp))
    (fun s hs ↦ ?_) 1
  change s • b (circleMap 0 1 ρ) ∈ expDomain I M p
  have hr := mem_geodesicInterval_iff_smul_mem_expDomain.2 h
  exact mem_geodesicInterval_iff_smul_mem_expDomain.1
    (ordConnected_geodesicInterval.uIcc_subset zero_mem_geodesicInterval hr hs)

/-- In polar coordinates about a point the metric coefficient `G` is the square of the speed of
the geodesic circle. -/
theorem coeffG_geodesicCircle : coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) =
    ‖curveVelocity I (geodesicCircle b r) ρ‖ ^ 2 := by
  have h2 : HasDerivAt (fun s : ℝ ↦ (r, s)) (0, 1) ρ :=
    (hasDerivAt_const ρ r).prodMk (hasDerivAt_id ρ)
  have h3 := curveVelocity_comp (I := I) (t := ρ) (c := fun s : ℝ ↦ (r, s))
    (φ := fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (mdifferentiableAt_geodesicCircle_prod b h)
    h2.differentiableAt
  rw [h2.deriv] at h3
  rw [coeffG, coordMetric_self, ← h3]; rfl

end Polar

end TopComb.RiemannianMetrics

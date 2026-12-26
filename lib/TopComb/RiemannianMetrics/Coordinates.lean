module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface

/-!
# Metric coefficients and the geodesic equations in coordinates

Let `M` be a Riemannian manifold and let `φ : F → M` be a map from a normed space, thought of as a
coordinate system on a part of `M`. The scalar products of the images of two vectors `u` and `w` of
`F` under the derivative of `φ` at `z` are the coefficients `coordMetric I φ z u w` of the metric
in these coordinates. For `F = ℝ × ℝ` they are determined by the three functions `coeffE`, `coeffF`
and `coeffG` of C. F. Gauss.

## Main results

* `coordMetric_comp`: the change of the metric coefficients under a change of coordinates.
* `norm_curveVelocity_comp` and `pathELength_comp`: the length of a curve in coordinates.
* `hasDerivAt_coordMetric_deriv`: the covariant acceleration of a curve in coordinates in the form of the
  Euler--Lagrange equation of the function `g_z(u, u) / 2`.
* `inner_acceleration_coordX`, `inner_acceleration_coordY` and `isGeodesicCurveOn_comp_iff`: **the
  equations of the geodesics of a surface** in terms of `E`, `F`, `G` and their partial
  derivatives.
* `geodesicEquations_comp_iff`: the equations do not depend on the coordinate system.

The coordinate system is allowed to be degenerate wherever this is possible: only
`isGeodesicCurveOn_comp_iff` and its consequences need that the derivative of `φ` is injective at the
points of the curve.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Sections 5.1 and 5.2.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.RiemannianMetrics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Metric coefficients -/

variable (I) in
/-- The tangent vector `dφ_z u` with the coordinates `u` at the point with the coordinates `z`. For
`F = ℝ × ℝ` and the vectors `(1, 0)` and `(0, 1)` these are the coordinate vectors `X` and `Y`. -/
def coordVector (φ : F → M) (z : F) : F →ₗ[ℝ] TangentSpace I (φ z) :=
  (mfderiv 𝓘(ℝ, F) I φ z).toLinearMap

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem coordVector_apply (φ : F → M) (z u : F) :
    coordVector I φ z u = mfderiv 𝓘(ℝ, F) I φ z u := rfl

variable (I) in
/-- The coefficient `⟪dφ_z u, dφ_z w⟫` of a Riemannian metric in the coordinates `φ : F → M`. -/
def coordMetric (φ : F → M) (z u w : F) : ℝ := inner ℝ (coordVector I φ z u) (coordVector I φ z w)

variable (I) in
/-- The metric coefficient `E = ⟪X, X⟫` in the coordinates `φ (x, y)`. -/
def coeffE (φ : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ := coordMetric I φ z (1, 0) (1, 0)

variable (I) in
/-- The metric coefficient `F = ⟪X, Y⟫` in the coordinates `φ (x, y)`. -/
def coeffF (φ : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ := coordMetric I φ z (1, 0) (0, 1)

variable (I) in
/-- The metric coefficient `G = ⟪Y, Y⟫` in the coordinates `φ (x, y)`. -/
def coeffG (φ : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ := coordMetric I φ z (0, 1) (0, 1)

variable {φ : F → M} {z u u' w w' : F}

theorem coordMetric_comm : coordMetric I φ z u w = coordMetric I φ z w u := real_inner_comm _ _

theorem coordMetric_add_left :
    coordMetric I φ z (u + u') w = coordMetric I φ z u w + coordMetric I φ z u' w := by
  rw [coordMetric, map_add, inner_add_left, coordMetric, coordMetric]

theorem coordMetric_add_right :
    coordMetric I φ z u (w + w') = coordMetric I φ z u w + coordMetric I φ z u w' := by
  rw [coordMetric, map_add, inner_add_right, coordMetric, coordMetric]

theorem coordMetric_smul_left (a : ℝ) : coordMetric I φ z (a • u) w = a * coordMetric I φ z u w := by
  rw [coordMetric, map_smul, real_inner_smul_left, coordMetric]

theorem coordMetric_smul_right (a : ℝ) :
    coordMetric I φ z u (a • w) = a * coordMetric I φ z u w := by
  rw [coordMetric, map_smul, real_inner_smul_right, coordMetric]

theorem coordMetric_self : coordMetric I φ z u u = ‖coordVector I φ z u‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

theorem coordMetric_self_nonneg : 0 ≤ coordMetric I φ z u u := by
  rw [coordMetric_self]; positivity

/-- The Riemannian metric in terms of the coefficients `E`, `F` and `G`. -/
theorem coordMetric_prod (φ : ℝ × ℝ → M) (z u w : ℝ × ℝ) : coordMetric I φ z u w =
    coeffE I φ z * u.1 * w.1 + coeffF I φ z * u.1 * w.2 + coeffF I φ z * u.2 * w.1 +
      coeffG I φ z * u.2 * w.2 := by
  have key (v : ℝ × ℝ) : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [key u, key w]
  simp only [coordMetric_add_left, coordMetric_add_right, coordMetric_smul_left,
    coordMetric_smul_right]
  rw [coordMetric_comm (u := (0, 1)) (w := (1, 0))]
  simp only [coeffE, coeffF, coeffG]
  ring

theorem coeffE_nonneg (φ : ℝ × ℝ → M) (z : ℝ × ℝ) : 0 ≤ coeffE I φ z := coordMetric_self_nonneg

theorem coeffG_nonneg (φ : ℝ × ℝ → M) (z : ℝ × ℝ) : 0 ≤ coeffG I φ z := coordMetric_self_nonneg

theorem coeffF_sq_le (φ : ℝ × ℝ → M) (z : ℝ × ℝ) :
    coeffF I φ z ^ 2 ≤ coeffE I φ z * coeffG I φ z := by
  rw [sq]
  exact real_inner_mul_inner_self_le (coordVector I φ z (1, 0)) (coordVector I φ z (0, 1))

section Injective

variable {φ : ℝ × ℝ → M} {z : ℝ × ℝ} (h : Function.Injective (coordVector I φ z))
include h

theorem coeffE_pos : 0 < coeffE I φ z :=
  real_inner_self_pos.2 fun h0 ↦ by simpa using h (h0.trans (map_zero _).symm)

theorem coeffG_pos : 0 < coeffG I φ z :=
  real_inner_self_pos.2 fun h0 ↦ by simpa using h (h0.trans (map_zero _).symm)

theorem coeffF_sq_lt : coeffF I φ z ^ 2 < coeffE I φ z * coeffG I φ z := by
  have hE := coeffE_pos h
  have h1 : 0 < coordMetric I φ z (coeffF I φ z, -coeffE I φ z) (coeffF I φ z, -coeffE I φ z) :=
    real_inner_self_pos.2 fun h0 ↦ by
      have h2 := h (h0.trans (map_zero _).symm)
      exact hE.ne' (neg_eq_zero.1 (congrArg Prod.snd h2))
  rw [coordMetric_prod] at h1
  by_contra! hc
  nlinarith

end Injective

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The coordinate vectors under a change of coordinates. -/
theorem coordVector_comp {ψ : F' → F} {z : F'} (hφ : MDifferentiableAt 𝓘(ℝ, F) I φ (ψ z))
    (hψ : DifferentiableAt ℝ ψ z) (v : F') : (coordVector I (φ ∘ ψ) z v : TangentSpace I (φ (ψ z))) =
      coordVector I φ (ψ z) (fderiv ℝ ψ z v) := by
  rw [coordVector_apply, mfderiv_comp z hφ hψ.mdifferentiableAt, mfderiv_eq_fderiv]; rfl

/-- **The change of the metric coefficients under a change of coordinates.** -/
theorem coordMetric_comp {ψ : F' → F} {z u w : F'} (hφ : MDifferentiableAt 𝓘(ℝ, F) I φ (ψ z))
    (hψ : DifferentiableAt ℝ ψ z) : coordMetric I (φ ∘ ψ) z u w =
      coordMetric I φ (ψ z) (fderiv ℝ ψ z u) (fderiv ℝ ψ z w) := by
  exact congrArg₂ (fun a b : TangentSpace I (φ (ψ z)) ↦ (inner ℝ a b : ℝ)) (coordVector_comp hφ hψ u)
    (coordVector_comp hφ hψ w)

/-! ### The length of a curve in coordinates -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem curveVelocity_comp {c : ℝ → F} {t : ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, F) I φ (c t))
    (hc : DifferentiableAt ℝ c t) :
    curveVelocity I (φ ∘ c) t = coordVector I φ (c t) (deriv c t) :=
  hφ.curveVelocity_comp_mfderiv hc.hasDerivAt

theorem norm_curveVelocity_comp {c : ℝ → F} {t : ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, F) I φ (c t))
    (hc : DifferentiableAt ℝ c t) :
    ‖curveVelocity I (φ ∘ c) t‖ = √(coordMetric I φ (c t) (deriv c t) (deriv c t)) := by
  rw [curveVelocity_comp hφ hc, coordMetric_self, Real.sqrt_sq (norm_nonneg _)]

/-- **The length of a curve in coordinates.** -/
theorem pathELength_comp {c : ℝ → F} {a b : ℝ}
    (hφ : ∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, F) I φ (c t))
    (hc : ∀ t ∈ Ioo a b, DifferentiableAt ℝ c t) : pathELength I (φ ∘ c) a b =
      ∫⁻ t in Ioo a b, ENNReal.ofReal √(coordMetric I φ (c t) (deriv c t) (deriv c t)) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [← norm_curveVelocity_comp (hφ t ht) (hc t ht), ofReal_norm, curveVelocity_apply]
  rfl

/-! ### Smoothness of the coefficients -/

section Smooth

variable [IsManifold I 1 M] {n : ℕ∞ω}
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- The metric coefficients in `C^(n+1)` coordinates are `C^n` functions. -/
theorem contDiffAt_coordMetric (hφ : ContMDiffAt 𝓘(ℝ, F) I (n + 1) φ z) (u w : F) :
    ContDiffAt ℝ n (fun z ↦ coordMetric I φ z u w) z := by
  have key (v : F) : ContMDiffAt 𝓘(ℝ, F) (I.prod 𝓘(ℝ, E)) n
      (fun z ↦ TotalSpace.mk' E (φ z) (mfderiv 𝓘(ℝ, F) I φ z v)) z :=
    hφ.mfderiv_apply_sectionAlong (b := id) (s := fun _ ↦ v)
      (contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const) le_rfl
  rw [← contMDiffAt_iff_contDiffAt]
  exact ContMDiffAt.inner_bundle (key u) (key w)

end Smooth

/-! ### The acceleration of a curve in coordinates -/

section Acceleration

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The scalar product of two tangent vectors does not depend on the way in which the base point is
written. -/
theorem inner_congr_point {x y : M} (h : x = y) {a b : TangentSpace I x} {a' b' : TangentSpace I y}
    (ha : (a : E) = a') (hb : (b : E) = b') : (inner ℝ a b : ℝ) = inner ℝ a' b' := by
  subst h
  exact congrArg₂ (fun a b : TangentSpace I x ↦ (inner ℝ a b : ℝ)) ha hb

/-- The product rule for the velocity and the variation field of a family of curves. -/
theorem hasDerivAt_inner_curveVelocity_variation {f : ℝ → ℝ → M} {s t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ f z.1 z.2) (s, t)) :
    HasDerivAt (fun r ↦ inner ℝ (curveVelocity I (f s) r) (curveVelocity I (fun q ↦ f q r) s))
      (inner ℝ (acceleration (leviCivitaConnection I M) (f s) t)
          (curveVelocity I (fun q ↦ f q t) s) +
        1 / 2 * deriv (fun q ↦ inner ℝ (curveVelocity I (f q) t) (curveVelocity I (f q) t)) s)
      t := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hbase : f s t ∈ (trivializationAt E (TangentSpace I) (f s t)).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) (f s t)
  have hr : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (f s) t :=
    ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ f z.1 z.2) t hf
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hq : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun q ↦ f q t) s :=
    ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ f z.1 z.2) s hf
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have h1 := hf.differentiableAt_sectionCoord_curveVelocity_fst hbase
  have h2 := hf.differentiableAt_sectionCoord_curveVelocity_snd hbase
  have h3 := hcov.hasDerivAt_inner_alongCurve (hr.mdifferentiableAt two_ne_zero)
    hr.differentiableAt_sectionCoord_curveVelocity h1
  have h4 := hcov.hasDerivAt_inner_alongCurve (hq.mdifferentiableAt two_ne_zero) h2 h2
  have h5 := alongCurve_curveVelocity_comm (leviCivitaConnection I M)
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)) (f := f) (u := s) (v := t)
    (by simpa using hf)
  rw [h4.deriv]
  convert h3 using 1
  rw [acceleration_def, h5, real_inner_comm (alongCurve _ (fun q ↦ f q t) _ s)]
  ring

/-- **The covariant acceleration of a curve in coordinates.** The scalar product of the
acceleration of `φ ∘ c` with the image of a vector `w` is the Euler--Lagrange expression of the
function `g_z(u, u) / 2` in the direction `w`. -/
theorem hasDerivAt_coordMetric_deriv {c : ℝ → F} {t : ℝ} (hφ : ContMDiffAt 𝓘(ℝ, F) I 2 φ (c t))
    (hc : ContDiffAt ℝ 2 c t) (w : F) :
    HasDerivAt (fun r ↦ coordMetric I φ (c r) (deriv c r) w)
      (inner ℝ (acceleration (leviCivitaConnection I M) (φ ∘ c) t) (coordVector I φ (c t) w) +
        1 / 2 * fderiv ℝ (fun z ↦ coordMetric I φ z (deriv c t) (deriv c t)) (c t) w) t := by
  set f : ℝ → ℝ → M := fun s r ↦ φ (c r + s • w) with hf
  have hline : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ c z.2 + z.1 • w) (0, t) :=
    (hc.comp (0, t) contDiffAt_snd).add (contDiffAt_fst.smul contDiffAt_const)
  have hf2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ f z.1 z.2) (0, t) :=
    ContMDiffAt.comp (g := φ) (0, t) (by simpa using hφ) hline.contMDiffAt
  have h0 (r : ℝ) : c r + (0 : ℝ) • w = c r := by simp
  have hf0 : f 0 = φ ∘ c := funext fun r ↦ by simp [hf]
  have hφ1 : ∀ᶠ z in 𝓝 (c t), MDifferentiableAt 𝓘(ℝ, F) I φ z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ).mono
      fun z hz ↦ hz.mdifferentiableAt two_ne_zero
  have hc1 : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ c r :=
    (hc.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt two_ne_zero
  -- the variation field is the image of `w`
  have hw (r : ℝ) (hr : MDifferentiableAt 𝓘(ℝ, F) I φ (c r)) :
      (curveVelocity I (fun q ↦ f q r) 0 : E) = coordVector I φ (c r) w := by
    have hl : HasDerivAt (fun q : ℝ ↦ c r + q • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c r)
    have := curveVelocity_comp (φ := φ) (c := fun q : ℝ ↦ c r + q • w) (t := 0) (by rwa [h0])
      hl.differentiableAt
    rw [hl.deriv] at this
    refine this.trans ?_
    rw [h0]
  have hv (q : ℝ) (hq : MDifferentiableAt 𝓘(ℝ, F) I φ (c t + q • w)) :
      curveVelocity I (f q) t = coordVector I φ (c t + q • w) (deriv c t) := by
    have := curveVelocity_comp (φ := φ) (c := fun r : ℝ ↦ c r + q • w) (t := t) hq
      (hc1.self_of_nhds.add_const _)
    rwa [deriv_add_const] at this
  have key := hasDerivAt_inner_curveVelocity_variation hf2
  have e1 : (fun r ↦ (inner ℝ (curveVelocity I (f 0) r) (curveVelocity I (fun q ↦ f q r) 0) : ℝ))
      =ᶠ[𝓝 t] fun r ↦ coordMetric I φ (c r) (deriv c r) w := by
    filter_upwards [hc.continuousAt.eventually hφ1, hc1] with r hr hr'
    refine inner_congr_point (by simp [hf]) ?_ (hw r hr)
    rw [← curveVelocity_comp hr hr', hf0]
  have e2 : inner ℝ (acceleration (leviCivitaConnection I M) (f 0) t)
      (curveVelocity I (fun q ↦ f q t) 0) =
      inner ℝ (acceleration (leviCivitaConnection I M) (φ ∘ c) t) (coordVector I φ (c t) w) :=
    inner_congr_point (by simp [hf]) (by rw [hf0]) (hw t hφ1.self_of_nhds)
  have hline0 : HasDerivAt (fun q : ℝ ↦ c t + q • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c t)
  have hg : DifferentiableAt ℝ (fun z ↦ coordMetric I φ z (deriv c t) (deriv c t)) (c t) :=
    (contDiffAt_coordMetric (n := 1) (I := I) (by simpa [one_add_one_eq_two] using hφ)
      _ _).differentiableAt one_ne_zero
  have e3 : deriv (fun q ↦ (inner ℝ (curveVelocity I (f q) t) (curveVelocity I (f q) t) : ℝ)) 0 =
      fderiv ℝ (fun z ↦ coordMetric I φ z (deriv c t) (deriv c t)) (c t) w := by
    have h1 : (fun q ↦ (inner ℝ (curveVelocity I (f q) t) (curveVelocity I (f q) t) : ℝ)) =ᶠ[𝓝 0]
        (fun z ↦ coordMetric I φ z (deriv c t) (deriv c t)) ∘ fun q : ℝ ↦ c t + q • w := by
      have : ∀ᶠ q in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, F) I φ (c t + q • w) :=
        hline0.continuousAt.eventually (by simpa only [h0] using hφ1)
      filter_upwards [this] with q hq
      rw [hv q hq]; rfl
    rw [h1.deriv_eq]
    have h2 : HasFDerivAt (fun z ↦ coordMetric I φ z (deriv c t) (deriv c t))
        (fderiv ℝ (fun z ↦ coordMetric I φ z (deriv c t) (deriv c t)) (c t))
        (c t + (0 : ℝ) • w) := by rw [h0]; exact hg.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 hline0).deriv
  rw [e2, e3] at key
  exact key.congr_of_eventuallyEq e1.symm

/-! ### The equations of geodesics on a surface -/

section Surface

variable {φ : ℝ × ℝ → M} {x y : ℝ → ℝ} {t : ℝ}

/-- The derivatives of the metric coefficients along a curve, and the resulting expression for the
acceleration, in both coordinate directions. -/
private theorem inner_acceleration_aux (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (x t, y t))
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (w : ℝ × ℝ) :
    inner ℝ (acceleration (leviCivitaConnection I M) (fun r ↦ φ (x r, y r)) t)
        (coordVector I φ (x t, y t) w) =
      coordMetric I φ (x t, y t) (1, 0) w * deriv (deriv x) t +
        coordMetric I φ (x t, y t) (0, 1) w * deriv (deriv y) t +
      (fderiv ℝ (fun z ↦ coordMetric I φ z (1, 0) w) (x t, y t) (1, 0) * deriv x t +
        fderiv ℝ (fun z ↦ coordMetric I φ z (1, 0) w) (x t, y t) (0, 1) * deriv y t) * deriv x t +
      (fderiv ℝ (fun z ↦ coordMetric I φ z (0, 1) w) (x t, y t) (1, 0) * deriv x t +
        fderiv ℝ (fun z ↦ coordMetric I φ z (0, 1) w) (x t, y t) (0, 1) * deriv y t) * deriv y t -
      1 / 2 * (fderiv ℝ (coeffE I φ) (x t, y t) w * deriv x t ^ 2 +
        2 * fderiv ℝ (coeffF I φ) (x t, y t) w * deriv x t * deriv y t +
        fderiv ℝ (coeffG I φ) (x t, y t) w * deriv y t ^ 2) := by
  have hφ' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (1 + 1) φ (x t, y t) := by simpa [one_add_one_eq_two]
  have hd (u v : ℝ × ℝ) : HasFDerivAt (fun z ↦ coordMetric I φ z u v)
      (fderiv ℝ (fun z ↦ coordMetric I φ z u v) (x t, y t)) (x t, y t) :=
    ((contDiffAt_coordMetric (n := 1) hφ' u v).differentiableAt one_ne_zero).hasFDerivAt
  have hc1 : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ x r ∧ DifferentiableAt ℝ y r :=
    ((hx.eventually (by simp)).and (hy.eventually (by simp))).mono fun z hz ↦
      ⟨hz.1.differentiableAt two_ne_zero, hz.2.differentiableAt two_ne_zero⟩
  have hc : ∀ᶠ r in 𝓝 t, deriv (fun r ↦ (x r, y r)) r = (deriv x r, deriv y r) :=
    hc1.mono fun r hr ↦ (HasDerivAt.prodMk hr.1.hasDerivAt hr.2.hasDerivAt).deriv
  have hx1 := hc1.self_of_nhds.1.hasDerivAt
  have hy1 := hc1.self_of_nhds.2.hasDerivAt
  have hcurve : HasDerivAt (fun r ↦ (x r, y r)) (deriv x t, deriv y t) t := hx1.prodMk hy1
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t :=
    ((hy.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have split (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a, b) = L (1, 0) * a + L (0, 1) * b := by
    have : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have key := hasDerivAt_coordMetric_deriv (c := fun r ↦ (x r, y r)) (φ := φ) hφ (hx.prodMk hy) w
  rw [hc.self_of_nhds] at key
  -- the derivative of the first term of the Euler--Lagrange equation
  have h1 : HasDerivAt (fun r ↦ coordMetric I φ (x r, y r) (deriv (fun r ↦ (x r, y r)) r) w)
      ((fderiv ℝ (fun z ↦ coordMetric I φ z (1, 0) w) (x t, y t) (deriv x t, deriv y t) *
          deriv x t + coordMetric I φ (x t, y t) (1, 0) w * deriv (deriv x) t) +
        (fderiv ℝ (fun z ↦ coordMetric I φ z (0, 1) w) (x t, y t) (deriv x t, deriv y t) *
          deriv y t + coordMetric I φ (x t, y t) (0, 1) w * deriv (deriv y) t)) t := by
    refine ((((hd (1, 0) w).comp_hasDerivAt t hcurve).mul hx2).add
      (((hd (0, 1) w).comp_hasDerivAt t hcurve).mul hy2)).congr_of_eventuallyEq ?_
    filter_upwards [hc] with r hr
    rw [hr, show ((deriv x r, deriv y r) : ℝ × ℝ) =
      deriv x r • ((1, 0) : ℝ × ℝ) + deriv y r • ((0, 1) : ℝ × ℝ) by ext <;> simp,
      coordMetric_add_left, coordMetric_smul_left, coordMetric_smul_left]
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    ring
  -- the derivative of the second term
  have h2 : fderiv ℝ (fun z ↦ coordMetric I φ z (deriv x t, deriv y t) (deriv x t, deriv y t))
      (x t, y t) w = fderiv ℝ (coeffE I φ) (x t, y t) w * deriv x t ^ 2 +
        2 * fderiv ℝ (coeffF I φ) (x t, y t) w * deriv x t * deriv y t +
        fderiv ℝ (coeffG I φ) (x t, y t) w * deriv y t ^ 2 := by
    have h3 : (fun z ↦ coordMetric I φ z (deriv x t, deriv y t) (deriv x t, deriv y t)) =
        fun z ↦ coeffE I φ z * deriv x t ^ 2 + coeffF I φ z * (2 * deriv x t * deriv y t) +
          coeffG I φ z * deriv y t ^ 2 := by
      funext z; rw [coordMetric_prod]; ring
    have h4 := ((((hd (1, 0) (1, 0)).mul_const (deriv x t ^ 2)).add
      ((hd (1, 0) (0, 1)).mul_const (2 * deriv x t * deriv y t))).add
      ((hd (0, 1) (0, 1)).mul_const (deriv y t ^ 2))).fderiv
    rw [h3]
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L w) h4).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    change deriv x t ^ 2 * fderiv ℝ (coeffE I φ) (x t, y t) w +
      2 * deriv x t * deriv y t * fderiv ℝ (coeffF I φ) (x t, y t) w +
      deriv y t ^ 2 * fderiv ℝ (coeffG I φ) (x t, y t) w = _
    ring
  have h5 := key.unique h1
  rw [h2, split (fderiv ℝ (fun z ↦ coordMetric I φ z (1, 0) w) (x t, y t)),
    split (fderiv ℝ (fun z ↦ coordMetric I φ z (0, 1) w) (x t, y t))] at h5
  rw [Function.comp_def] at h5
  linear_combination h5

/-- The scalar product of the acceleration of the curve `φ (x t, y t)` with the coordinate vector
`X`. -/
theorem inner_acceleration_coordX (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (x t, y t))
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) :
    inner ℝ (acceleration (leviCivitaConnection I M) (fun r ↦ φ (x r, y r)) t)
        (coordVector I φ (x t, y t) (1, 0)) =
      coeffE I φ (x t, y t) * deriv (deriv x) t + coeffF I φ (x t, y t) * deriv (deriv y) t +
        (1 / 2 * deriv x t ^ 2 * fderiv ℝ (coeffE I φ) (x t, y t) (1, 0) +
          deriv x t * deriv y t * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1) +
          deriv y t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (0, 1) -
            1 / 2 * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0))) := by
  rw [inner_acceleration_aux hφ hx hy, coordMetric_comm (u := (0, 1)),
    show (fun z ↦ coordMetric I φ z (0, 1) (1, 0)) = coeffF I φ from
      funext fun z ↦ coordMetric_comm]
  change coeffE I φ _ * _ + coeffF I φ _ * _ + (fderiv ℝ (coeffE I φ) _ _ * _ +
    fderiv ℝ (coeffE I φ) _ _ * _) * _ + _ - _ = _
  ring

/-- The scalar product of the acceleration of the curve `φ (x t, y t)` with the coordinate vector
`Y`. -/
theorem inner_acceleration_coordY (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (x t, y t))
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) :
    inner ℝ (acceleration (leviCivitaConnection I M) (fun r ↦ φ (x r, y r)) t)
        (coordVector I φ (x t, y t) (0, 1)) =
      coeffF I φ (x t, y t) * deriv (deriv x) t + coeffG I φ (x t, y t) * deriv (deriv y) t +
        (deriv x t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (1, 0) -
            1 / 2 * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1)) +
          deriv x t * deriv y t * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0) +
          1 / 2 * deriv y t ^ 2 * fderiv ℝ (coeffG I φ) (x t, y t) (0, 1)) := by
  rw [inner_acceleration_aux hφ hx hy]
  change coeffF I φ _ * _ + coeffG I φ _ * _ + (fderiv ℝ (coeffF I φ) _ _ * _ +
    fderiv ℝ (coeffF I φ) _ _ * _) * _ + (fderiv ℝ (coeffG I φ) _ _ * _ +
    fderiv ℝ (coeffG I φ) _ _ * _) * _ - _ = _
  ring

variable (I) in
/-- **The equations of geodesics** for the curve `(x t, y t)` in the coordinates `φ` at the time
`t`. The partial derivatives of the metric coefficients with respect to the first and to the second
coordinate are the values of their derivatives at `(1, 0)` and `(0, 1)`. -/
def GeodesicEquations (φ : ℝ × ℝ → M) (x y : ℝ → ℝ) (t : ℝ) : Prop :=
  coeffE I φ (x t, y t) * deriv (deriv x) t + coeffF I φ (x t, y t) * deriv (deriv y) t =
      -(1 / 2 * deriv x t ^ 2 * fderiv ℝ (coeffE I φ) (x t, y t) (1, 0) +
        deriv x t * deriv y t * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1) +
        deriv y t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (0, 1) -
          1 / 2 * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0))) ∧
    coeffF I φ (x t, y t) * deriv (deriv x) t + coeffG I φ (x t, y t) * deriv (deriv y) t =
      -(deriv x t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (1, 0) -
          1 / 2 * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1)) +
        deriv x t * deriv y t * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0) +
        1 / 2 * deriv y t ^ 2 * fderiv ℝ (coeffG I φ) (x t, y t) (0, 1))

/-- At a point where the coordinate system is not degenerate, the acceleration of a curve on a
surface vanishes if and only if the equations of geodesics are satisfied. -/
theorem acceleration_eq_zero_iff_geodesicEquations (hE : Module.finrank ℝ E = 2)
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (x t, y t))
    (hinj : Function.Injective (coordVector I φ (x t, y t)))
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) :
    acceleration (leviCivitaConnection I M) (fun r ↦ φ (x r, y r)) t = 0 ↔
      GeodesicEquations I φ x y t := by
  have h1 := inner_acceleration_coordX hφ hx hy
  have h2 := inner_acceleration_coordY hφ hx hy
  set a := acceleration (leviCivitaConnection I M) (fun r ↦ φ (x r, y r)) t
  have h3 : a = 0 ↔ inner ℝ a (coordVector I φ (x t, y t) (1, 0)) = 0 ∧
      inner ℝ a (coordVector I φ (x t, y t) (0, 1)) = 0 := by
    refine ⟨fun h ↦ by simp [h], fun ⟨hX, hY⟩ ↦ ?_⟩
    have hsurj : Function.Surjective (coordVector I φ (x t, y t)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_prod, Module.finrank_self]; exact hE.symm)).1 hinj
    obtain ⟨v, hv⟩ := hsurj a
    have h4 : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    nth_rw 2 [← hv]
    rw [h4, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right, hX,
      hY, mul_zero, mul_zero, add_zero]
  rw [h3, h1, h2, GeodesicEquations, ← add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg]

/-- **Geodesics of a surface in coordinates.** A `C²` curve `(x t, y t)` in the domain of a
nondegenerate coordinate system is mapped to a geodesic if and only if it satisfies the equations of
geodesics. -/
theorem isGeodesicCurveOn_comp_iff (hE : Module.finrank ℝ E = 2) {J : Set ℝ} (hJ : IsOpen J)
    (hφ : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (x t, y t))
    (hinj : ∀ t ∈ J, Function.Injective (coordVector I φ (x t, y t)))
    (hx : ContDiffOn ℝ 2 x J) (hy : ContDiffOn ℝ 2 y J) :
    IsGeodesicCurveOn I (fun t ↦ φ (x t, y t)) J ↔ ∀ t ∈ J, GeodesicEquations I φ x y t := by
  have hx' (t : ℝ) (ht : t ∈ J) := hx.contDiffAt (hJ.mem_nhds ht)
  have hy' (t : ℝ) (ht : t ∈ J) := hy.contDiffAt (hJ.mem_nhds ht)
  have h : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun t ↦ φ (x t, y t)) J := fun t ht ↦
    (ContMDiffAt.comp (g := φ) t (hφ t ht)
      ((hx' t ht).prodMk (hy' t ht)).contMDiffAt).contMDiffWithinAt
  rw [isGeodesicCurveOn_iff_of_isOpen hJ, and_iff_right h]
  exact forall₂_congr fun t ht ↦ acceleration_eq_zero_iff_geodesicEquations hE (hφ t ht)
    (hinj t ht) (hx' t ht) (hy' t ht)

/-- **The equations of geodesics do not depend on the coordinate system.** If `ψ` is a change of
coordinates, a curve satisfies the equations in the coordinates `φ ∘ ψ` if and only if its image
under `ψ` satisfies the equations in the coordinates `φ`. -/
theorem geodesicEquations_comp_iff (hE : Module.finrank ℝ E = 2) {ψ : ℝ × ℝ → ℝ × ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (ψ (x t, y t)))
    (hinj : Function.Injective (coordVector I φ (ψ (x t, y t)))) (hψ : ContDiffAt ℝ 2 ψ (x t, y t))
    (hψ' : Function.Injective (fderiv ℝ ψ (x t, y t))) (hx : ContDiffAt ℝ 2 x t)
    (hy : ContDiffAt ℝ 2 y t) :
    GeodesicEquations I (φ ∘ ψ) x y t ↔
      GeodesicEquations I φ (fun r ↦ (ψ (x r, y r)).1) (fun r ↦ (ψ (x r, y r)).2) t := by
  have hc : ContDiffAt ℝ 2 (fun r ↦ ψ (x r, y r)) t :=
    ContDiffAt.comp (g := ψ) t hψ (hx.prodMk hy)
  rw [← acceleration_eq_zero_iff_geodesicEquations hE (φ := φ) (x := fun r ↦ (ψ (x r, y r)).1)
    (y := fun r ↦ (ψ (x r, y r)).2) hφ hinj (contDiffAt_fst.comp t hc) (contDiffAt_snd.comp t hc),
    ← acceleration_eq_zero_iff_geodesicEquations hE (φ := φ ∘ ψ)
      (ContMDiffAt.comp (g := φ) _ hφ hψ.contMDiffAt) ?_ hx hy]
  · rfl
  · have h : ⇑(coordVector I (φ ∘ ψ) (x t, y t)) =
        coordVector I φ (ψ (x t, y t)) ∘ fderiv ℝ ψ (x t, y t) :=
      funext (coordVector_comp (hφ.mdifferentiableAt two_ne_zero)
        (hψ.differentiableAt two_ne_zero))
    rw [h]
    exact hinj.comp hψ'

end Surface

end Acceleration

end TopComb.RiemannianMetrics

module

public import TopComb.RiemannianMetrics.CoordinateDerivatives
public import TopComb.RiemannianMetrics.NormalCoordinates
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Model
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface

/-!
# Polar coordinates and curvature

Let `S_κ` be the solution of `S'' = -κ S`, `S 0 = 0`, `S' 0 = 1` (`TauCeti.curvatureSine`), that is
`sin (√κ r) / √κ`, `r` or `sinh (√-κ r) / √-κ`.

## Main results

* `polarJacobian_eq_abs_curvatureSine`: the polar Jacobian of the exponential map in constant
  curvature `κ` is `|S_κ(r)|`.
* `coeffG_geodesicCircle_eq_curvatureSine_sq`: **the metric in polar coordinates** on a surface of
  constant curvature `κ` is `dr² + S_κ(r)² dρ²`.
* `pathELength_geodesicCircle_eq_curvatureSine`: **the length of a circle** of radius `r` on such a
  surface is `2 π |S_κ(r)|`.
* `hasSectionalCurvatureAt_of_coeffG_eq_sq`: a surface with the metric `dx² + g(x)² dy²` has the
  curvature `- g'' / g`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Sections 5.1.6 and
  6.3.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold Real
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem norm_congr_point {x y : M} (h : x = y) {a : TangentSpace I x}
    {a' : TangentSpace I y} (ha : (a : E) = a') : ‖a‖ = ‖a'‖ := by
  subst h
  exact congrArg (fun a : TangentSpace I x ↦ ‖a‖) ha

section Polar

variable [I.Boundaryless] {κ : ℝ}

/-- **The polar Jacobian in constant curvature.** -/
theorem polarJacobian_eq_abs_curvatureSine
    (hκ : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ) {p : M} {v w : TangentSpace I p}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ w v = (0 : ℝ)) {r : ℝ}
    (hr : r • v ∈ expDomain I M p) :
    polarJacobian (I := I) p v w r = |curvatureSine κ r| := by
  have h0 : (0 : ℝ) ∈ geodesicInterval I M p v := zero_mem_geodesicInterval
  have hJ := isJacobiFieldOn_mfderiv_riemannianExp (I := I) p v w
  have hp : riemannianExp I M p ((0 : ℝ) • v) = p := by rw [zero_smul, riemannianExp_zero]
  have hv0 : (curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (geodesicInterval I M p v) 0 : E) = v := by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds h0)]
    exact curveVelocity_riemannianExp_smul_zero p v
  have hw0 : (alongCurveWithin (leviCivitaConnection I M) (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))
      (geodesicInterval I M p v) 0 : E) = w := alongCurveWithin_mfderiv_riemannianExp_zero p v w
  have key := hJ.norm_eq_abs_curvatureSine_mul_norm
    ordConnected_geodesicInterval.isPreconnected h0
    (fun t _ ↦ hκ.hasSectionalCurvatureAt _) (by rw [zero_smul ℝ w]; exact map_zero _)
    ((inner_congr_point hp hw0 hv0).trans hvw) (mem_geodesicInterval_iff_smul_mem_expDomain.2 hr)
  rw [norm_congr_point hp hv0, norm_congr_point hp hw0, hv, hw, one_pow, mul_one, mul_one,
    sub_zero] at key
  rw [polarJacobian_eq_norm]
  exact key

variable {p : M} (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) {r ρ : ℝ}

private theorem polarJacobian_circleMap
    (hκ : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (h : r • b (circleMap 0 1 ρ) ∈ expDomain I M p) :
    polarJacobian (I := I) p (b (circleMap 0 1 ρ)) (b (circleMap 0 1 ρ * Complex.I)) r =
      |curvatureSine κ r| := by
  refine polarJacobian_eq_abs_curvatureSine hκ (by simp) (by simp) ?_ h
  rw [b.inner_map_map, Complex.inner]
  simp [circleMap, Complex.mul_re, Complex.mul_im]
  ring

/-- **The metric in polar coordinates on a surface of constant curvature** `κ`: the coefficient `G`
is the square of `S_κ(r)`. -/
theorem coeffG_geodesicCircle_eq_curvatureSine_sq
    (hκ : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (h : r • b (circleMap 0 1 ρ) ∈ expDomain I M p) :
    coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) = curvatureSine κ r ^ 2 := by
  rw [coeffG_geodesicCircle b h, norm_curveVelocity_geodesicCircle b h,
    polarJacobian_circleMap b hκ h, sq_abs]

/-- **The length of a circle on a surface of constant curvature.** -/
theorem pathELength_geodesicCircle_eq_curvatureSine
    (hκ : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (h : ∀ ρ, r • b (circleMap 0 1 ρ) ∈ expDomain I M p) :
    pathELength I (geodesicCircle b r) 0 (2 * π) =
      ENNReal.ofReal (2 * π * |curvatureSine κ r|) := by
  rw [pathELength_geodesicCircle b two_pi_pos.le fun ρ _ ↦ h ρ,
    intervalIntegral.integral_congr fun ρ _ ↦ polarJacobian_circleMap b hκ (h ρ),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end Polar

section Curvature

variable {φ : ℝ × ℝ → M} {z : ℝ × ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Coordinates with `E = 1`, `F = 0` are nondegenerate if and only if `G ≠ 0`. -/
theorem injective_coordVector_iff (hE : coeffE I φ z = 1) (hF : coeffF I φ z = 0) :
    Function.Injective (coordVector I φ z) ↔ coeffG I φ z ≠ 0 := by
  refine ⟨fun h ↦ (coeffG_pos h).ne', fun h ↦ ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h1 : inner ℝ (coordVector I φ z v) (coordVector I φ z (1, 0)) = (0 : ℝ) := by
    rw [hv, inner_zero_left]
  have h2 : inner ℝ (coordVector I φ z v) (coordVector I φ z (0, 1)) = (0 : ℝ) := by
    rw [hv, inner_zero_left]
  have h4 : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have e1 : inner ℝ (coordVector I φ z (1, 0)) (coordVector I φ z (1, 0)) = (1 : ℝ) := hE
  have e2 : inner ℝ (coordVector I φ z (1, 0)) (coordVector I φ z (0, 1)) = (0 : ℝ) := hF
  have e3 : inner ℝ (coordVector I φ z (0, 1)) (coordVector I φ z (1, 0)) = (0 : ℝ) :=
    (real_inner_comm _ _).trans hF
  have e4 : inner ℝ (coordVector I φ z (0, 1)) (coordVector I φ z (0, 1)) = coeffG I φ z := rfl
  rw [h4, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left] at h1 h2
  rw [e1, e3, mul_one, mul_zero, add_zero] at h1
  rw [e2, e4, mul_zero, zero_add] at h2
  exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_right h)

/-- **The curvature of the metric `dx² + g(x)² dy²`** is `- g'' / g`. -/
theorem hasSectionalCurvatureAt_of_coeffG_eq_sq (hdim : Module.finrank ℝ E = 2) {g g' : ℝ → ℝ}
    {g'' : ℝ} (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 φ z) (hinj : Function.Injective (coordVector I φ z))
    (hE : ∀ᶠ w in 𝓝 z, coeffE I φ w = 1) (hF : ∀ᶠ w in 𝓝 z, coeffF I φ w = 0)
    (hG : ∀ᶠ w in 𝓝 z, coeffG I φ w = g w.1 ^ 2) (hg : ∀ᶠ x in 𝓝 z.1, HasDerivAt g (g' x) x)
    (hg' : HasDerivAt g' g'' z.1) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I)
      (φ z) (-g'' / g z.1) := by
  obtain ⟨u, v⟩ := z
  have hG0 : coeffG I φ (u, v) = g u ^ 2 := hG.self_of_nhds
  have hG1 := coeffG_pos hinj
  have hgu : g u ≠ 0 := fun h ↦ by rw [hG0, h] at hG1; simp at hG1
  have hgc : ContinuousAt g u := hg.self_of_nhds.continuousAt
  -- the hypotheses at the points near `(u, v)`
  have hall : ∀ᶠ w : ℝ × ℝ in 𝓝 (u, v), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ w ∧
      (∀ᶠ w' in 𝓝 w, coeffE I φ w' = 1) ∧ (∀ᶠ w' in 𝓝 w, coeffF I φ w' = 0) ∧
      (∀ᶠ w' in 𝓝 w, coeffG I φ w' = g w'.1 ^ 2) ∧ HasDerivAt g (g' w.1) w.1 ∧ g w.1 ≠ 0 := by
    have h1 : ∀ᶠ w in 𝓝 (u, v), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ w :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hφ.of_le (by norm_num))
    have hfst : Tendsto (fun w : ℝ × ℝ ↦ w.1) (𝓝 (u, v)) (𝓝 u) := continuous_fst.tendsto (u, v)
    filter_upwards [h1, hE.eventually_nhds, hF.eventually_nhds, hG.eventually_nhds,
      hfst.eventually hg, hfst.eventually (hgc.eventually_ne hgu)] with w a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hinj' {w : ℝ × ℝ} (h1 : ∀ᶠ w' in 𝓝 w, coeffE I φ w' = 1)
      (h2 : ∀ᶠ w' in 𝓝 w, coeffF I φ w' = 0) (h3 : ∀ᶠ w' in 𝓝 w, coeffG I φ w' = g w'.1 ^ 2)
      (h4 : g w.1 ≠ 0) : Function.Injective (coordVector I φ w) :=
    (injective_coordVector_iff h1.self_of_nhds h2.self_of_nhds).2
      (by rw [h3.self_of_nhds]; exact pow_ne_zero 2 h4)
  have hx (q r : ℝ) : HasDerivAt (fun q : ℝ ↦ (q, r)) (1, 0) q :=
    (hasDerivAt_id q).prodMk (hasDerivAt_const q r)
  have hy (q r : ℝ) : HasDerivAt (fun r : ℝ ↦ (q, r)) (0, 1) r :=
    (hasDerivAt_const r q).prodMk (hasDerivAt_id r)
  have hφ1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ (u, v) := hφ.mdifferentiableAt (by simp)
  have key := alongCurve_alongCurve_sub_alongCurve_alongCurve (leviCivitaConnection I M)
    (f := fun q r ↦ φ (q, r)) (W := fun q r ↦ coordVector I φ (q, r) (1, 0)) (u := u) (v := v)
    (contMDiffAt_coordVector (n := 2) (by norm_num; exact hφ) (1, 0))
  have e1 : ∀ᶠ r in 𝓝 v, alongCurve (leviCivitaConnection I M) (fun q ↦ φ (q, r))
      (fun q ↦ coordVector I φ (q, r) (1, 0)) u = 0 := by
    filter_upwards [(hy u v).continuousAt.eventually hall] with r hr
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hr
    have := alongCurve_coordVector (c := fun q : ℝ ↦ (q, r)) a1 (hx u r).differentiableAt (1, 0)
    rw [(hx u r).deriv, coordNabla_one_zero hdim a1 (hinj' a2 a3 a4 a6) a2 a3] at this
    exact this
  have e2 : ∀ᶠ q in 𝓝 u, alongCurve (leviCivitaConnection I M) (fun r ↦ φ (q, r))
      (fun r ↦ coordVector I φ (q, r) (1, 0)) v = (0 : ℝ) • coordVector I φ (q, v) (1, 0) +
        (g' q / g q) • coordVector I φ (q, v) (0, 1) := by
    filter_upwards [(hx u v).continuousAt.eventually hall] with q hq
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hq
    have := alongCurve_smul_coordVector_add_of_coeffG_eq_sq hdim (c := fun r : ℝ ↦ (q, r))
      (a := fun _ ↦ 1) (b := fun _ ↦ 0) (t := v) a1 (hinj' a2 a3 a4 a6) a2 a3 a4 a5
      (hy q v).differentiableAt (differentiableAt_const _) (differentiableAt_const _)
    rw [(hy q v).deriv] at this
    simp only [one_smul, zero_smul, add_zero] at this
    refine Eq.trans this ?_
    simp
  have hb : HasDerivAt (fun q ↦ g' q / g q) ((g'' * g u - g' u * g' u) / g u ^ 2) u :=
    hg'.div hg.self_of_nhds hgu
  have e3 := alongCurve_smul_coordVector_add_of_coeffG_eq_sq hdim (c := fun q : ℝ ↦ (q, v))
      (a := fun _ ↦ 0) (b := fun q ↦ g' q / g q) (t := u) (hφ.of_le (by norm_num)) hinj hE hF hG
      hg.self_of_nhds (hx u v).differentiableAt (differentiableAt_const _) hb.differentiableAt
  rw [(hx u v).deriv, hb.deriv] at e3
  have v1 : curveVelocity I (fun q ↦ φ (q, v)) u = coordVector I φ (u, v) (1, 0) := by
    have := curveVelocity_comp (c := fun q : ℝ ↦ (q, v)) hφ1 (hx u v).differentiableAt
    rwa [(hx u v).deriv] at this
  have v2 : curveVelocity I (fun r ↦ φ (u, r)) v = coordVector I φ (u, v) (0, 1) := by
    have := curveVelocity_comp (c := fun r : ℝ ↦ (u, r)) hφ1 (hy u v).differentiableAt
    rwa [(hy u v).deriv] at this
  rw [alongCurve_congr _ _ _ e1, alongCurve_congr _ _ _ e2, v1, v2] at key
  obtain ⟨K, hK⟩ := exists_curvatureTensor_eq_smul_inner_sub_of_finrank_eq_two
    (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) (x := φ (u, v)) hdim
  have k0 : alongCurve (leviCivitaConnection I M) (fun r ↦ φ (u, r))
      (fun r ↦ (0 : TangentSpace I (φ (u, r)))) v = 0 := alongCurve_zero _ _ _
  have k1 : (leviCivitaConnection I M).curvatureTensor (φ (u, v)) (coordVector I φ (u, v) (1, 0))
      (coordVector I φ (u, v) (0, 1)) (coordVector I φ (u, v) (1, 0)) =
      (g'' / g u) • coordVector I φ (u, v) (0, 1) := by
    refine key.symm.trans ?_
    rw [k0, sub_zero]
    refine Eq.trans e3 ?_
    simp only [deriv_const, zero_mul, mul_zero, sub_zero, zero_smul, zero_add, one_mul, add_zero]
    congr 1
    field_simp
    ring
  have hKv : K = -g'' / g u := by
    have e1 : inner ℝ (coordVector I φ (u, v) (1, 0)) (coordVector I φ (u, v) (1, 0)) = (1 : ℝ) :=
      hE.self_of_nhds
    have e3 : inner ℝ (coordVector I φ (u, v) (0, 1)) (coordVector I φ (u, v) (1, 0)) = (0 : ℝ) :=
      (real_inner_comm _ _).trans hF.self_of_nhds
    have e4 : inner ℝ (coordVector I φ (u, v) (0, 1)) (coordVector I φ (u, v) (0, 1)) =
      coeffG I φ (u, v) := rfl
    rw [hK, e1, e3, zero_smul, zero_sub, one_smul] at k1
    have k2 := congrArg (fun x ↦ inner ℝ x (coordVector I φ (u, v) (0, 1))) k1
    simp only [real_inner_smul_left, inner_neg_left, e4, hG0] at k2
    field_simp at k2 ⊢
    linarith
  rw [← hKv]
  exact hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_inner_sub _ _ _ _ hK

end Curvature

end TopComb.RiemannianMetrics

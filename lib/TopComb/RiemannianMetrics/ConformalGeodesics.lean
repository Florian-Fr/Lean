module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TopComb.RiemannianMetrics.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
import TopComb.RiemannianMetrics.LocalMinimality

/-!
# Geodesics of a conformal metric

In conformal coordinates `(x, y)` of a surface the metric is `λ² (dx² + dy²)` for a positive
function `λ`. If a shortest curve is parametrized by Euclidean arc length in these coordinates, its
Euclidean curvature is `⟪N, ∇λ⟫ / λ`, where `N` is the unit normal `(-y', x')`: the curve bends
towards the direction in which `λ` increases.

## Main results

* `GeodesicEquations.curvature_conformal`: the curvature of the solutions of the equations of
  geodesics, in any parametrization.
* `deriv_deriv_of_isShortest_conformal`: the Euclidean curvature of the shortest curves.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercise 6.1.1.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
open TopComb.LengthSpaces
open scoped ContDiff Manifold Topology

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Equations

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {φ : ℝ × ℝ → M}

/-- **The curvature of the geodesics of a conformal metric** `λ² (dx² + dy²)`, in an arbitrary
parametrization: `λ (x' y'' - y' x'') = (x'² + y'²) (x' λ_y - y' λ_x)`. -/
theorem GeodesicEquations.curvature_conformal {x y : ℝ → ℝ} {t : ℝ}
    (h : GeodesicEquations I φ x y t)
    {l : ℝ × ℝ → ℝ} (hl : DifferentiableAt ℝ l (x t, y t)) (hl0 : l (x t, y t) ≠ 0)
    (hE : coeffE I φ =ᶠ[𝓝 (x t, y t)] fun z ↦ l z ^ 2)
    (hF : coeffF I φ =ᶠ[𝓝 (x t, y t)] fun _ ↦ 0)
    (hG : coeffG I φ =ᶠ[𝓝 (x t, y t)] fun z ↦ l z ^ 2) :
    l (x t, y t) * (deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t) =
      (deriv x t ^ 2 + deriv y t ^ 2) * (deriv x t * fderiv ℝ l (x t, y t) (0, 1) -
        deriv y t * fderiv ℝ l (x t, y t) (1, 0)) := by
  have h2 (u : ℝ × ℝ) : fderiv ℝ (fun z ↦ l z ^ 2) (x t, y t) u =
      2 * l (x t, y t) * fderiv ℝ l (x t, y t) u := by
    rw [fderiv_fun_pow 2 hl]
    simp
  obtain ⟨h3, h4⟩ := h
  rw [hE.eq_of_nhds, hF.eq_of_nhds, hE.fderiv_eq, hF.fderiv_eq, hG.fderiv_eq] at h3
  rw [hF.eq_of_nhds, hG.eq_of_nhds, hE.fderiv_eq, hF.fderiv_eq, hG.fderiv_eq] at h4
  simp only [h2, fderiv_fun_const, Pi.zero_apply, zero_apply] at h3 h4
  refine mul_left_cancel₀ hl0 ?_
  linear_combination deriv x t * h4 - deriv y t * h3

end Equations

variable [FiniteDimensional ℝ E] [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {φ : ℝ × ℝ → M} {D : Set (ℝ × ℝ)} {l : ℝ × ℝ → ℝ} {x y : ℝ → ℝ} {a b : ℝ}

/-- The parts of a shortest curve are shortest. -/
private theorem eVariationOn_eq_edist_of_le {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (h : eVariationOn γ (Icc a b) ≤ edist (γ a) (γ b)) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) : eVariationOn γ (Icc s t) = edist (γ s) (γ t) := by
  refine le_antisymm ?_ (eVariationOn.edist_le γ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst))
  have htop : eVariationOn γ (Icc a b) ≠ ⊤ := (h.trans_lt (edist_lt_top _ _)).ne
  have h1 : eVariationOn γ (Icc a s) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (eVariationOn.mono γ (Icc_subset_Icc_right hs.2))
  have h2 : eVariationOn γ (Icc t b) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (eVariationOn.mono γ (Icc_subset_Icc_left ht.1))
  have h3 : eVariationOn γ (Icc a s) + (eVariationOn γ (Icc s t) + eVariationOn γ (Icc t b)) =
      eVariationOn γ (Icc a b) := by
    have e1 := eVariationOn.Icc_add_Icc γ (s := univ) hst ht.2 (mem_univ t)
    have e2 := eVariationOn.Icc_add_Icc γ (s := univ) hs.1 (hst.trans ht.2) (mem_univ s)
    simp only [univ_inter] at e1 e2
    rw [e1, e2]
  have h4 : edist (γ a) (γ b) ≤ eVariationOn γ (Icc a s) +
      (edist (γ s) (γ t) + eVariationOn γ (Icc t b)) :=
    (edist_triangle _ (γ s) _).trans <| add_le_add
      (eVariationOn.edist_le γ (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1)) <|
      (edist_triangle _ (γ t) _).trans <| add_le_add le_rfl
        (eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2))
  rw [← h3] at h
  exact (ENNReal.add_le_add_iff_right h2).1 ((ENNReal.add_le_add_iff_left h1).1 (h.trans h4))

/-- **The curvature of the shortest curves of a conformal metric.** Let the metric be
`λ² (dx² + dy²)` in the coordinates `φ` and let `t ↦ φ (x t, y t)` be a shortest curve that is
parametrized by Euclidean arc length. Then `(x'', y'') = k (-y', x')` with
`k = (x' λ_y - y' λ_x) / λ`. -/
theorem deriv_deriv_of_isShortest_conformal (hdim : Module.finrank ℝ E = 2) (hD : IsOpen D)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 φ D) (hl : ContDiffOn ℝ 1 l D) (hl0 : ∀ z ∈ D, 0 < l z)
    (hE : ∀ z ∈ D, coeffE I φ z = l z ^ 2) (hF : ∀ z ∈ D, coeffF I φ z = 0)
    (hG : ∀ z ∈ D, coeffG I φ z = l z ^ 2) (hx : ContDiffOn ℝ 2 x (Ioo a b))
    (hy : ContDiffOn ℝ 2 y (Ioo a b)) (hxy : ∀ t ∈ Ioo a b, (x t, y t) ∈ D)
    (h1 : ∀ t ∈ Ioo a b, deriv x t ^ 2 + deriv y t ^ 2 = 1)
    (h : eVariationOn (fun t ↦ φ (x t, y t)) (Icc a b) ≤ edist (φ (x a, y a)) (φ (x b, y b)))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let k := (deriv x t * fderiv ℝ l (x t, y t) (0, 1) -
      deriv y t * fderiv ℝ l (x t, y t) (1, 0)) / l (x t, y t)
    deriv (deriv x) t = -(k * deriv y t) ∧ deriv (deriv y) t = k * deriv x t := by
  intro k
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let γ : ℝ → M := fun t ↦ φ (x t, y t)
  let c : ℝ → ℝ × ℝ := fun t ↦ (x t, y t)
  have hφ' {z : ℝ × ℝ} (hz : z ∈ D) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ z :=
    hφ.contMDiffAt (hD.mem_nhds hz)
  have hc : ContDiffOn ℝ 2 c (Ioo a b) := hx.prodMk hy
  have hx' {s : ℝ} (hs : s ∈ Ioo a b) : ContDiffAt ℝ 2 x s := hx.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hy' {s : ℝ} (hs : s ∈ Ioo a b) : ContDiffAt ℝ 2 y s := hy.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hlc : ContDiffOn ℝ 1 (l ∘ c) (Ioo a b) := hl.comp (hc.of_le one_le_two) hxy
  have hinj {z : ℝ × ℝ} (hz : z ∈ D) : Function.Injective (coordVector I φ z) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h2 : coordMetric I φ z v v = 0 := by rw [coordMetric_self, hv, norm_zero, sq, zero_mul]
    rw [coordMetric_prod, hE z hz, hF z hz, hG z hz] at h2
    have h3 : l z ^ 2 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by linear_combination h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 (hl0 z hz).ne')
    obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h4
    exact Prod.ext (by simpa using h5) (by simpa using h6)
  -- the arc length `S` of the curve
  let S : ℝ → ℝ := fun s ↦ ∫ r in t..s, l (c r)
  have hint {s u : ℝ} (hs : s ∈ Ioo a b) (hu : u ∈ Ioo a b) :
      IntervalIntegrable (l ∘ c) volume s u :=
    (hlc.continuousOn.mono ((ordConnected_Ioo).uIcc_subset hs hu)).intervalIntegrable
  have hS {s : ℝ} (hs : s ∈ Ioo a b) : HasDerivAt S (l (c s)) s :=
    intervalIntegral.integral_hasDerivAt_right (hint ht hs)
      (hlc.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hlc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hS2 : ContDiffOn ℝ 2 S (Ioo a b) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).2
      ⟨fun s hs ↦ (hS hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hlc.congr fun s hs ↦ (hS hs).deriv
  have hdist' {s u : ℝ} (hs : s ∈ Ioo a b) (hu : u ∈ Ioo a b) (hsu : s ≤ u) :
      dist (γ s) (γ u) = S u - S s := by
    have hsub : Icc s u ⊆ Ioo a b := Icc_subset_Ioo hs.1 hu.2
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc s u) := fun r hr ↦
      (((hφ' (hxy r (hsub hr))).of_le one_le_two).comp r
        ((hc.contDiffAt (isOpen_Ioo.mem_nhds (hsub hr))).of_le
          one_le_two).contMDiffAt).contMDiffWithinAt
    have e1 := eVariationOn_eq_edist_of_le (γ := γ) h (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self hu) hsu
    rw [eVariationOn_eq_pathELength hγ] at e1
    have e2 := pathELength_comp (I := I) (φ := φ) (c := c) (a := s) (b := u)
      (fun r hr ↦ (hφ' (hxy r (hsub (Ioo_subset_Icc_self hr)))).mdifferentiableAt two_ne_zero)
      fun r hr ↦ (hc.contDiffAt (isOpen_Ioo.mem_nhds
        (hsub (Ioo_subset_Icc_self hr)))).differentiableAt two_ne_zero
    have e3 : ∫⁻ r in Ioo s u, ENNReal.ofReal √(coordMetric I φ (c r) (deriv c r) (deriv c r)) =
        ∫⁻ r in Ioo s u, ENNReal.ofReal (l (c r)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hr' := hsub (Ioo_subset_Icc_self hr)
      have e4 : deriv c r = (deriv x r, deriv y r) :=
        (((hx' hr').differentiableAt two_ne_zero).hasDerivAt.prodMk
          ((hy' hr').differentiableAt two_ne_zero).hasDerivAt).deriv
      have e5 : coordMetric I φ (c r) (deriv c r) (deriv c r) = l (c r) ^ 2 := by
        rw [coordMetric_prod, hE _ (hxy r hr'), hF _ (hxy r hr'), hG _ (hxy r hr'), e4]
        linear_combination l (c r) ^ 2 * h1 r hr'
      change ENNReal.ofReal √(coordMetric I φ (c r) (deriv c r) (deriv c r)) = _
      rw [e5, Real.sqrt_sq (hl0 _ (hxy r hr')).le]
    have e6 : ∫⁻ r in Ioo s u, ENNReal.ofReal (l (c r)) = ENNReal.ofReal (S u - S s) := by
      have e7 : S u - S s = ∫ r in Ioo s u, l (c r) := by
        refine (intervalIntegral.integral_interval_sub_left (hint ht hu) (hint ht hs)).trans ?_
        rw [intervalIntegral.integral_of_le hsu, integral_Ioc_eq_integral_Ioo]
        rfl
      rw [e7, ofReal_integral_eq_lintegral_ofReal]
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsu).1 (hint hs hu))
      · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr ↦
          (hl0 _ (hxy r (hsub (Ioo_subset_Icc_self hr)))).le)
    have e8 : 0 ≤ S u - S s := by
      have e7 : S u - S s = ∫ r in s..u, l (c r) :=
        intervalIntegral.integral_interval_sub_left (hint ht hu) (hint ht hs)
      rw [e7]
      exact intervalIntegral.integral_nonneg hsu fun r hr ↦ (hl0 _ (hxy r (hsub hr))).le
    have e9 : edist (γ s) (γ u) = ENNReal.ofReal (S u - S s) :=
      e1.symm.trans (e2.trans (e3.trans e6))
    rw [dist_edist, e9, ENNReal.toReal_ofReal e8]
  have hdist {s u : ℝ} (hs : s ∈ Ioo a b) (hu : u ∈ Ioo a b) : dist (γ s) (γ u) = |S s - S u| := by
    rcases le_total s u with hsu | hsu
    · have := hdist' hs hu hsu
      rw [this, abs_sub_comm, abs_of_nonneg (this ▸ dist_nonneg)]
    · have := hdist' hu hs hsu
      rw [dist_comm, this, abs_of_nonneg (this ▸ dist_nonneg)]
  -- the inverse of the arc length
  have hlt : l (c t) ≠ 0 := (hl0 _ (hxy t ht)).ne'
  have hS2' {s : ℝ} (hs : s ∈ Ioo a b) : ContDiffAt ℝ 2 S s :=
    hS2.contDiffAt (isOpen_Ioo.mem_nhds hs)
  let e := (hS2' ht).toOpenPartialHomeomorph S ((hS ht).hasFDerivAt_equiv hlt) two_ne_zero
  have hte : t ∈ e.source := (hS2' ht).mem_toOpenPartialHomeomorph_source _ two_ne_zero
  have hSe : S t ∈ e.target := (hS2' ht).image_mem_toOpenPartialHomeomorph_target _ two_ne_zero
  have het : e.symm (S t) = t := e.left_inv hte
  have hO : ∀ᶠ u in 𝓝 (S t), u ∈ e.target ∧ e.symm u ∈ Ioo a b :=
    (e.open_target.eventually_mem hSe).and
      ((e.continuousAt_symm hSe).eventually (het.symm ▸ isOpen_Ioo.eventually_mem ht))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hO
  rw [Real.ball_eq_Ioo] at hball
  set J := Ioo (S t - δ) (S t + δ) with hJ
  have hτ {u : ℝ} (hu : u ∈ J) : ContDiffAt ℝ 2 e.symm u :=
    e.contDiffAt_symm_deriv (hl0 _ (hxy _ (hball u hu).2)).ne' (hball u hu).1 (hS (hball u hu).2)
      (hS2' (hball u hu).2)
  have hshort : IsShortestOn (γ ∘ e.symm) J := fun u hu v hv ↦ by
    have e1 (w : ℝ) (hw : w ∈ J) : S (e.symm w) = w := e.right_inv (hball w hw).1
    exact (hdist (hball u hu).2 (hball v hv).2).trans (by rw [e1 u hu, e1 v hv])
  have hgeo := ((isLocalGeodesicOn_Ioo_iff I).1 hshort.isLocalGeodesicOn).1
  have hStJ : S t ∈ J := ⟨by linarith, by linarith⟩
  have heq := (isGeodesicCurveOn_comp_iff (I := I) (φ := φ) (x := x ∘ e.symm) (y := y ∘ e.symm)
    hdim isOpen_Ioo (fun u hu ↦ hφ' (hxy _ (hball u hu).2)) (fun u hu ↦ hinj (hxy _ (hball u hu).2))
    (fun u hu ↦ ((hx' (hball u hu).2).comp u (hτ hu)).contDiffWithinAt)
    fun u hu ↦ ((hy' (hball u hu).2).comp u (hτ hu)).contDiffWithinAt).1 hgeo (S t) hStJ
  have hxyt : ((x ∘ e.symm) (S t), (y ∘ e.symm) (S t)) = (x t, y t) := by
    simp only [Function.comp_apply, het]
  have hDt : D ∈ 𝓝 ((x ∘ e.symm) (S t), (y ∘ e.symm) (S t)) := by
    rw [hxyt]
    exact hD.mem_nhds (hxy t ht)
  have hcurv := heq.curvature_conformal (l := l)
    ((hl.contDiffAt hDt).differentiableAt one_ne_zero) (by rw [hxyt]; exact hlt)
    (eventuallyEq_of_mem hDt hE) (eventuallyEq_of_mem hDt hF) (eventuallyEq_of_mem hDt hG)
  rw [hxyt] at hcurv
  -- the derivatives of the reparametrized curve
  set T := deriv e.symm (S t) with hT
  have hTne : T ≠ 0 := by
    have := e.hasDerivAt_symm hSe (f' := l (c t)) hlt (by rw [het]; exact hS ht)
    rw [hT, this.deriv]
    exact inv_ne_zero hlt
  have hder {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a b)) :
      deriv (f ∘ e.symm) (S t) = deriv f t * T ∧ deriv (deriv (f ∘ e.symm)) (S t) =
        deriv (deriv f) t * T ^ 2 + deriv f t * deriv (deriv e.symm) (S t) := by
    have hd {u : ℝ} (hu : u ∈ J) : deriv (f ∘ e.symm) u = deriv f (e.symm u) * deriv e.symm u :=
      deriv_comp u ((hf.contDiffAt (isOpen_Ioo.mem_nhds (hball u hu).2)).differentiableAt
        two_ne_zero) ((hτ hu).differentiableAt two_ne_zero)
    refine ⟨by rw [hd hStJ, het], ?_⟩
    have h2 : deriv (f ∘ e.symm) =ᶠ[𝓝 (S t)] fun u ↦ deriv f (e.symm u) * deriv e.symm u :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hStJ) fun u hu ↦ hd hu
    rw [h2.deriv_eq]
    have h3 : HasDerivAt (deriv f) (deriv (deriv f) t) (e.symm (S t)) := by
      rw [het]
      exact ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1 hf).2.2.contDiffAt
        (isOpen_Ioo.mem_nhds ht) |>.differentiableAt one_ne_zero |>.hasDerivAt
    have h4 : HasDerivAt e.symm T (S t) := ((hτ hStJ).differentiableAt two_ne_zero).hasDerivAt
    have h5 : HasDerivAt (deriv e.symm) (deriv (deriv e.symm) (S t)) (S t) := by
      have h6 : ContDiffOn ℝ 2 e.symm J := fun u hu ↦ (hτ hu).contDiffWithinAt
      exact ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1 h6).2.2.contDiffAt
        (isOpen_Ioo.mem_nhds hStJ) |>.differentiableAt one_ne_zero |>.hasDerivAt
    refine ((h3.comp (S t) h4).mul h5).deriv.trans ?_
    rw [Function.comp_apply, het]
    ring
  rw [(hder hx).1, (hder hx).2, (hder hy).1, (hder hy).2] at hcurv
  -- the derivative of `x'² + y'² = 1`
  have hunit : deriv x t * deriv (deriv x) t + deriv y t * deriv (deriv y) t = 0 := by
    have hd {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a b)) :
        HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1 hf).2.2.contDiffAt
        (isOpen_Ioo.mem_nhds ht) |>.differentiableAt one_ne_zero |>.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ deriv x s * deriv x s + deriv y s * deriv y s) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
          linear_combination h1 s hs)
    linear_combination (((hd hx).mul (hd hx)).add ((hd hy).mul (hd hy))).unique h2 / 2
  have hk : deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t = k := by
    refine (eq_div_iff hlt).2 (mul_left_cancel₀ (pow_ne_zero 3 hTne) ?_)
    linear_combination hcurv + T ^ 3 * (deriv x t * fderiv ℝ l (x t, y t) (0, 1) -
      deriv y t * fderiv ℝ l (x t, y t) (1, 0)) * h1 t ht
  constructor
  · linear_combination -deriv y t * hk + deriv x t * hunit - deriv (deriv x) t * h1 t ht
  · linear_combination deriv x t * hk + deriv y t * hunit - deriv (deriv y) t * h1 t ht

end TopComb.RiemannianMetrics

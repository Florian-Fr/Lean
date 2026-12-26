module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Realization
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TopComb.RiemannianMetrics.NormalCoordinates
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Circle
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.TwoDim
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation

/-!
# Chapter 6, Section 4: Jacobi fields

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.4.1–6.4.2, pp. 227–230 and
234–235: the Jacobi equation (6.12), Definition 6.4.1, Exercise 6.4.2, Lemma 6.4.3, and the
equations (6.14), (6.15) and (6.17).

The curvature operator `R(X, Y)Z` of the book is `curvatureTensor x Y X Z` in the library, see
`definition_curvatureOperator`. Jacobi fields are `TauCeti.Manifold.IsJacobiFieldOn`; on open sets
of parameters this is Definition 6.4.1 (`definition_6_4_1`). The Gaussian curvature `K` along `γ`
is the sectional curvature of the plane spanned by the two vector fields.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]
  {γ : ℝ → Ω} {Y : ∀ t, TangentSpace I (γ t)} {J : Set ℝ} {t : ℝ}

local notation "∇" => leviCivitaConnection I Ω
local notation "R" => CovariantDerivative.curvatureTensor (leviCivitaConnection I Ω)

/-- **Definition 6.4.1** (p. 228): a field `Y` of class `C²` along a geodesic `γ` is a Jacobi field
if it satisfies the Jacobi equation (6.12), `D²/dt² Y = -R(T, Y)T`. -/
theorem definition_6_4_1 (hJ : IsOpen J) : IsJacobiFieldOn I γ Y J ↔ IsGeodesicCurveOn I γ J ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) J ∧
      ∀ t ∈ J, alongCurve ∇ γ (alongCurve ∇ γ Y) t =
        -R (γ t) (Y t) (curveVelocity I γ t) (curveVelocity I γ t) := by
  rw [isJacobiFieldOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have h1 : alongCurveWithin ∇ γ (alongCurveWithin ∇ γ Y J) J t =
      alongCurve ∇ γ (alongCurve ∇ γ Y) t := by
    rw [alongCurveWithin_of_mem_nhds _ _ _ (hJ.mem_nhds ht)]
    exact alongCurve_congr _ _ _ ((hJ.eventually_mem ht).mono fun r hr ↦
      alongCurveWithin_of_mem_nhds _ _ _ (hJ.mem_nhds hr))
  rw [h1, curveVelocityWithin_of_mem_nhds (hJ.mem_nhds ht), add_eq_zero_iff_eq_neg]

/-- **The Jacobi equation** (6.12) (p. 228): the variation field `Y` of a family of geodesics `F ε`
satisfies `D²/dt² Y = -R(T, Y)T` along `F 0`. -/
theorem equation_6_12 {F : ℝ → ℝ → Ω} (hJ : IsOpen J)
    (hF : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hgeod : ∀ t ∈ J, ∀ᶠ ε in 𝓝 0, alongCurve ∇ (F ε) (curveVelocity I (F ε)) t = 0) :
    ∀ t ∈ J, alongCurve ∇ (F 0) (alongCurve ∇ (F 0) (variationField I F)) t =
      -R (F 0 t) (variationField I F t) (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) :=
  ((definition_6_4_1 hJ).1 (isJacobiFieldOn_variationField hJ hF fun t ht ↦
    (hgeod t ht).mono fun ε h ↦ by rw [acceleration_def]; exact h)).2.2

/-- The Jacobi equation depends only on the curve and the field on the open set. -/
private theorem isJacobiFieldOn_congr_curve {δ : ℝ → Ω} {W : ∀ t, TangentSpace I (δ t)}
    (hJ : IsOpen J) (hY : IsJacobiFieldOn I γ Y J) (hδ : EqOn δ γ J)
    (hW : ∀ t ∈ J, HEq (W t) (Y t)) : IsJacobiFieldOn I δ W J := by
  obtain ⟨h1, h2, h3⟩ := (definition_6_4_1 hJ).1 hY
  refine (definition_6_4_1 hJ).2 ⟨h1.congr hδ, h2.congr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have key : ∀ (x y : Ω) (u : TangentSpace I x) (v : TangentSpace I y), x = y → HEq u v →
        TotalSpace.mk' E x u = TotalSpace.mk' E y v := by
      rintro x _ u v rfl h; rw [eq_of_heq h]
    exact key _ _ _ _ (hδ ht) (hW t ht)
  · have h4 (r : ℝ) (hr : r ∈ J) : HEq (alongCurve ∇ δ W r) (alongCurve ∇ γ Y r) :=
      alongCurve_congr_heq _ _ ((hJ.eventually_mem hr).mono fun s hs ↦ hδ hs)
        ((hJ.eventually_mem hr).mono hW)
    have h5 : HEq (alongCurve ∇ δ (alongCurve ∇ δ W) t) (alongCurve ∇ γ (alongCurve ∇ γ Y) t) :=
      alongCurve_congr_heq _ _ ((hJ.eventually_mem ht).mono fun s hs ↦ hδ hs)
        ((hJ.eventually_mem ht).mono h4)
    have h6 : HEq (curveVelocity I δ t) (curveVelocity I γ t) := by
      have h7 : δ =ᶠ[𝓝 t] γ := (hJ.eventually_mem ht).mono fun s hs ↦ hδ hs
      simp only [curveVelocity_apply]
      rw [h7.mfderiv_eq]
      exact heq_tangentSpaceCast (hδ ht).symm _
    have key : ∀ (x y : Ω) (a b c : TangentSpace I x) (a' b' c' : TangentSpace I y), x = y →
        HEq a a' → HEq b b' → HEq c c' → a' = -R y b' c' c' → a = -R x b c c := by
      rintro x _ a b c a' b' c' rfl ha hb hc h
      rw [eq_of_heq ha, eq_of_heq hb, eq_of_heq hc, h]
    exact key _ _ _ _ _ _ _ _ (hδ ht) h5 (hW t ht) h6 (h3 t ht)

/-- **Exercise 6.4.2** (p. 228): every Jacobi field `Y` along a geodesic `γ` is the variation field
of a family of geodesics that contains `γ`. The geodesic `γ` is defined on an open interval that
contains `0`, and the geodesics of the family are defined on a neighbourhood of a given compact
subset `K` of this interval. The equality of the fields is stated in the tangent bundle, so that it
contains the equality `F 0 t = γ t`. -/
theorem exercise_6_4_2 [I.Boundaryless] (hY : IsJacobiFieldOn I γ Y J) (hJ : IsOpen J)
    (hJ' : IsPreconnected J) (h0 : 0 ∈ J) {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ (F : ℝ → ℝ → Ω) (U V : Set ℝ), IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ K ⊆ V ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (U ×ˢ V) ∧
      (∀ ε ∈ U, IsGeodesicCurveOn I (F ε) V) ∧
      ∀ t ∈ J, TotalSpace.mk' E (F 0 t) (variationField I F t) = TotalSpace.mk' E (γ t) (Y t) := by
  have h1 (t : ℝ) (ht : t ∈ J) :
      t ∈ geodesicInterval I Ω (γ 0) (curveVelocity I γ 0) ∧
        maximalGeodesic I Ω (γ 0) (curveVelocity I γ 0) t = γ t := by
    have hc := hJ'.ordConnected
    obtain ⟨a, ha, haJ⟩ := (hJ.eventually_mem (hc.uIcc_subset h0 ht
      ⟨le_rfl, inf_le_sup⟩)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Iio (min 0 t))) |>.exists
    obtain ⟨b, hb, hbJ⟩ := (hJ.eventually_mem (hc.uIcc_subset h0 ht
      ⟨inf_le_sup, le_rfl⟩)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (max 0 t))) |>.exists
    have hab : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans (hc.out ha hb)
    have h0' : (0 : ℝ) ∈ Ioo a b :=
      ⟨lt_of_lt_of_le haJ (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hbJ⟩
    have ht' : t ∈ Ioo a b :=
      ⟨lt_of_lt_of_le haJ (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hbJ⟩
    have h2 : IsGeodesicCurveOnFrom I γ (Ioo a b) (γ 0) (curveVelocity I γ 0) :=
      ⟨hY.isGeodesicCurveOn.mono (uniqueDiffOn_Ioo a b) hab, h0', by
        rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0')]⟩
    exact ⟨h2.subset_geodesicInterval ht', h2.eqOn_maximalGeodesic ht'⟩
  let W : ∀ t, TangentSpace I (maximalGeodesic I Ω (γ 0) (curveVelocity I γ 0) t) :=
    fun t ↦ (Y t : E)
  have h3 := isJacobiFieldOn_congr_curve (W := W) hJ hY (fun t ht ↦ (h1 t ht).2)
    fun t _ ↦ HEq.rfl
  obtain ⟨F, U, V, hU, hV, h0U, hKV, hF, hgeod, hF0, hvar⟩ :=
    h3.exists_geodesicVariation_of_isCompact hJ' h0 (fun t ht ↦ (h1 t ht).1) hK hKJ
  refine ⟨F, U, V, hU, hV, h0U, hKV, hF, hgeod, fun t ht ↦ ?_⟩
  have key : ∀ (x y : Ω) (u : TangentSpace I x) (v : TangentSpace I y), x = y →
      (u : E) = (v : E) → TotalSpace.mk' E x u = TotalSpace.mk' E y v := by
    rintro x _ u v rfl h; exact congrArg _ h
  exact key _ _ _ _ ((congrFun hF0 t).trans (h1 t ht).2) (hvar t ht)

omit [T2Space Ω] in
/-- **Lemma 6.4.3** (p. 228): the covariant derivatives of a unit vector field `W` are orthogonal to
`W`. -/
theorem lemma_6_4_3 {W : Π x : Ω, TangentSpace I x} {p : Ω} (hW : MDiffAt (T% W) p)
    (h1 : ∀ᶠ x in 𝓝 p, ‖W x‖ = 1) (Z : TangentSpace I p) : inner ℝ (∇ W p Z) (W p) = (0 : ℝ) :=
  (isMetricCompatible_leviCivitaConnection I).inner_apply_self_eq_zero_of_eventuallyEq_const hW
    (c := 1) (h1.mono fun x hx ↦ by simp only [real_inner_self_eq_norm_sq, hx, one_pow]) Z

omit [T2Space Ω] in
/-- **Lemma 6.4.3 for a unit field along a curve** (p. 228): `⟪D/dt W, W⟫ = 0`. -/
theorem lemma_6_4_3_alongCurve {W : ∀ t, TangentSpace I (γ t)}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (h1 : ∀ᶠ s in 𝓝 t, ‖W s‖ = 1) : inner ℝ (alongCurve ∇ γ W t) (W t) = (0 : ℝ) := by
  have h2 := (isMetricCompatible_leviCivitaConnection (I := I) (M := Ω)).hasDerivAt_inner_alongCurve
    hγ hW hW
  have h3 : (fun s ↦ (inner ℝ (W s) (W s) : ℝ)) =ᶠ[𝓝 t] fun _ ↦ 1 :=
    h1.mono fun s hs ↦ by simp only [real_inner_self_eq_norm_sq, hs, one_pow]
  have h4 := h2.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h3)
  rw [real_inner_comm (alongCurve _ γ _ t)] at h4
  linarith

section Length

/-- **The equation (6.14)** (p. 229) for the length `g = |Y|` of a Jacobi field `Y` along a geodesic
with unit speed, where `Y ≠ 0` is orthogonal to `T`, in any dimension:
`g'' = -g (K - ⟪D/dt N, D/dt N⟫)` with `N = Y / |Y|`. In particular, `g'' ≥ -g K`. -/
theorem equation_6_14 (hY : IsJacobiFieldOn I γ Y J) (hJ : IsOpen J) (ht : t ∈ J) (h0 : Y t ≠ 0)
    (hT : ‖curveVelocity I γ t‖ = 1) (h1 : inner ℝ (Y t) (curveVelocity I γ t) = (0 : ℝ)) :
    deriv (deriv fun r ↦ ‖Y r‖) t = -(‖Y t‖ *
        ((∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) (γ t) (Y t)
            (curveVelocity I γ t) -
          inner ℝ (alongCurve ∇ γ (fun r ↦ ‖Y r‖⁻¹ • Y r) t)
            (alongCurve ∇ γ (fun r ↦ ‖Y r‖⁻¹ • Y r) t))) := by
  have hn : ‖Y t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hd0 := (hY.hasDerivWithinAt_norm ht h0).hasDerivAt (hJ.mem_nhds ht)
  have heq : deriv (fun r ↦ ‖Y r‖) =ᶠ[𝓝 t]
      fun r ↦ inner ℝ (alongCurveWithin ∇ γ Y J r) (Y r) / ‖Y r‖ := by
    filter_upwards [hJ.mem_nhds ht, hd0.continuousAt.eventually_ne hn] with r hr hnr
    exact ((hY.hasDerivWithinAt_norm hr (norm_ne_zero_iff.1 hnr)).hasDerivAt
      (hJ.mem_nhds hr)).deriv
  have hd := (((hY.hasDerivWithinAt_inner_alongCurveWithin_self ht).hasDerivAt
    (hJ.mem_nhds ht)).div hd0 hn).congr_of_eventuallyEq heq
  have hs : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Y (γ t)) t :=
    (hY.differentiableWithinAt_sectionCoord ht).differentiableAt (hJ.mem_nhds ht)
  have hi : HasDerivAt (fun r ↦ ‖Y r‖⁻¹) _ t := hd0.inv hn
  have hN := alongCurve_smul ∇ γ Y (fun r ↦ ‖Y r‖⁻¹) hi.differentiableAt hs
  rw [hd.deriv, hN, hi.deriv]
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hJ.mem_nhds ht),
    curveVelocityWithin_of_mem_nhds (hJ.mem_nhds ht), sectionalCurvature_apply,
    Matrix.real_det_gram_fin_two, h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT,
    real_inner_self_eq_norm_sq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (alongCurve ∇ γ Y t) (Y t), mul_pow, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- **The equation (6.15)** (p. 230): on a surface the length `g = |Y|` of a Jacobi field `Y ≠ 0`
orthogonal to the geodesic satisfies `g'' = -g K`. -/
theorem equation_6_15 (hdim : Module.finrank ℝ E = 2) (hY : IsJacobiFieldOn I γ Y J)
    (hJ : IsOpen J) (ht : t ∈ J) (h0 : Y t ≠ 0)
    (hT : ‖curveVelocity I γ t‖ = 1) (h1 : ∀ r ∈ J, inner ℝ (Y r) (curveVelocity I γ r) = (0 : ℝ)) :
    deriv (deriv fun r ↦ ‖Y r‖) t = -(‖Y t‖ *
      (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) (γ t) (Y t)
        (curveVelocity I γ t)) := by
  have hγ := hY.isGeodesicCurveOn
  have hv {r : ℝ} (hr : r ∈ J) : curveVelocityWithin I γ J r = curveVelocity I γ r :=
    curveVelocityWithin_of_mem_nhds (hJ.mem_nhds hr)
  have h2 := (isMetricCompatible_leviCivitaConnection
    (I := I) (M := Ω)).hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn t ht)
    (hY.differentiableWithinAt_sectionCoord ht)
    (differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn hγ.contMDiffOn ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  have h3 := (hγ.uniqueDiffOn t ht).eq_deriv _ h2 ((hasDerivWithinAt_const t J (0 : ℝ)).congr_of_mem
    (fun r hr ↦ by rw [hv hr, h1 r hr]) ht)
  rw [← accelerationWithin_def, hγ.accelerationWithin_eq_zero t ht,
    inner_zero_right, add_zero] at h3
  have h4 := hY.deriv_deriv_norm_add_sectionalCurvature_mul hJ ht h0 hdim (by rw [hv ht, hT])
    (by rw [hv ht, h1 t ht]) h3
  rw [hv ht] at h4
  linarith

end Length

/-- **The equation (6.17)** (p. 235): in the polar coordinates `(x, y)` at a point `p` where the
curvature is `K`, `√G(x, y) = x - K x³ / 6 + o(x³)` for `x → 0`. Here `b` is an isometric embedding
of the plane into the tangent space at `p`. -/
theorem equation_6_17 [I.Boundaryless] {p : Ω} (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) {K : ℝ}
    (hK : (∇).HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) p K) (y : ℝ) :
    (fun x ↦ √(coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (x, y)) - (x - K * x ^ 3 / 6))
      =o[𝓝[>] 0] fun x ↦ x ^ 3 := by
  obtain ⟨r, hr, C, hC, h⟩ := exists_abs_norm_sq_mfderiv_riemannianExp_sub_le (I := I) p
  have hTY : Orthonormal ℝ ![b (circleMap 0 1 y), b (circleMap 0 1 y * Complex.I)] := by
    have h1 : ‖circleMap 0 1 y‖ = 1 := by simp
    have h2 : inner ℝ (b (circleMap 0 1 y)) (b (circleMap 0 1 y * Complex.I)) = (0 : ℝ) := by
      rw [b.inner_map_map, Complex.inner]
      simp [circleMap, Complex.mul_re, Complex.mul_im]
      ring
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact (b.norm_map _).trans h1
      · exact (b.norm_map _).trans (by rw [norm_mul, h1, Complex.norm_I, one_mul])
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h2
      · exact (real_inner_comm _ _).trans h2
      · exact absurd rfl hij
  have hK' := hK.sectionalCurvature_eq _ _ hTY.linearIndependent
  have hbig : (fun x ↦ √(coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (x, y)) -
      (x - K * x ^ 3 / 6)) =O[𝓝[>] 0] fun x ↦ x ^ 4 := by
    refine Asymptotics.IsBigO.of_bound (2 * (C + K ^ 2 / 36)) ?_
    have h2 : ∀ᶠ x : ℝ in 𝓝 0, |K| * x ^ 2 / 6 < 1 / 2 := by
      have h3 : ContinuousAt (fun x : ℝ ↦ |K| * x ^ 2 / 6) 0 := by fun_prop
      exact h3.eventually_lt_const (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2,
      nhdsWithin_le_nhds (Iio_mem_nhds hr), nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
      with x hx h2 hxr hx1
    have hx0 : 0 < x := hx
    obtain ⟨hmem, h3⟩ := h _ _ hTY x (by rwa [abs_of_pos hx0])
    rw [hK', abs_of_pos hx0] at h3
    rw [coeffG_geodesicCircle b hmem, norm_curveVelocity_geodesicCircle b hmem,
      polarJacobian_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < x ^ 4)]
    set g := ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I Ω p) (x • b (circleMap 0 1 y))
      (x • b (circleMap 0 1 y * Complex.I))‖
    have hg : 0 ≤ g := norm_nonneg _
    have h4 : x / 2 ≤ x - K * x ^ 3 / 6 := by
      have h5 := mul_le_mul_of_nonneg_right ((le_abs_self K)) (by positivity : 0 ≤ x ^ 3 / 6)
      nlinarith
    have h6 : |g ^ 2 - (x - K * x ^ 3 / 6) ^ 2| ≤ (C + K ^ 2 / 36) * x ^ 5 := by
      have h7 : g ^ 2 - (x - K * x ^ 3 / 6) ^ 2 =
          (g ^ 2 - x ^ 2 + 1 / 3 * K * x ^ 4) - K ^ 2 / 36 * x ^ 6 := by ring
      have h8 : K ^ 2 / 36 * x ^ 6 ≤ K ^ 2 / 36 * x ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le (le_of_lt hx1) (by norm_num))
          (by positivity)
      rw [h7]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ K ^ 2 / 36 * x ^ 6)]
      linarith
    have h9 : |g - (x - K * x ^ 3 / 6)| * (x / 2) ≤ (C + K ^ 2 / 36) * x ^ 5 := by
      refine le_trans ?_ h6
      rw [sq_sub_sq, mul_comm (g + _), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine le_of_mul_le_mul_right (h9.trans_eq ?_) (half_pos hx0)
    ring
  refine hbig.trans_isLittleO ?_
  have h10 : (fun x : ℝ ↦ x ^ 4) =o[𝓝 0] fun x ↦ x ^ 3 :=
    Asymptotics.isLittleO_pow_pow (by norm_num)
  exact h10.mono nhdsWithin_le_nhds

end MetricGeometry

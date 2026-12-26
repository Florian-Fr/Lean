module

public import TopComb.RiemannianMetrics.LocalMinimality
public import TopComb.RiemannianMetrics.NormalCoordinates
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness

/-!
# Chapter 5, Section 2: the Gauss lemma and the local minimality of geodesics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.2.2, pp. 153–154.

A region with a Riemannian metric is a Riemannian manifold `Ω` with a model `I`; completeness is not
assumed. Normal coordinates are `TopComb.RiemannianMetrics.IsNormalCoordinateSystem`: the `x`-lines
are geodesics parametrized by arc length, and `X` is orthogonal to `Y` for `x = 0`. The coordinate
system may be degenerate, as in the case of normal coordinates centered at a point. A shortest path
parametrized by arc length is `TopComb.LengthSpaces.IsShortestOn`.
-/

public section

open Bundle Manifold Metric Set TauCeti TauCeti.Manifold TopComb.RiemannianMetrics
open TopComb.LengthSpaces
open scoped ContDiff ENNReal Manifold Topology

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Gauss

variable {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]

/-- **Normal coordinates** (p. 152): a coordinate system whose `x`-lines are geodesics parametrized
by arc length and for which `X` and `Y` are orthogonal for `x = 0`. -/
theorem definition_normalCoordinates (φ : ℝ × ℝ → Ω) (D : Set (ℝ × ℝ)) :
    IsNormalCoordinateSystem I φ D ↔
      (∀ y, IsGeodesicCurveOn I (fun x ↦ φ (x, y)) {x | (x, y) ∈ D}) ∧
      (∀ x y, (x, y) ∈ D → ‖curveVelocity I (fun x ↦ φ (x, y)) x‖ = 1) ∧
      ∀ y, ((0 : ℝ), y) ∈ D → coeffF I φ (0, y) = 0 := by
  refine ⟨fun h ↦ ⟨h.1, h.2, fun y hy ↦ h.3 y 1 hy⟩, fun h ↦ ⟨h.1, h.2.1, fun y w hy ↦ ?_⟩⟩
  have h6 : ((0, w) : ℝ × ℝ) = w • (0, 1) := by ext <;> simp
  rw [h6, coordMetric_smul_right]
  exact mul_eq_zero_of_right _ (h.2.2 y hy)

/-- **Normal coordinates centered at `p`** (p. 152): the coordinates `(r, ρ) ↦ exp_p (r e_ρ)`, where
`e_ρ` is the unit vector with the polar angle `ρ` with respect to an orthonormal basis of the
tangent plane, form a system of normal coordinates. The basis is given by a linear isometry `b` of
the plane `ℂ` into the tangent space. -/
theorem normalCoordinates_centered [I.Boundaryless] [T2Space Ω] {p : Ω}
    (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) :
    IsNormalCoordinateSystem I
      (fun z : ℝ × ℝ ↦ riemannianExp I Ω p (z.1 • b (Real.cos z.2 + Real.sin z.2 * Complex.I)))
      {z : ℝ × ℝ | z.1 • b (Real.cos z.2 + Real.sin z.2 * Complex.I) ∈ expDomain I Ω p} := by
  have h (ρ : ℝ) : circleMap 0 1 ρ = Real.cos ρ + Real.sin ρ * Complex.I := by
    rw [circleMap_zero, Complex.exp_mul_I]; push_cast; ring
  simpa only [geodesicCircle_def, h] using isNormalCoordinateSystem_geodesicCircle (I := I) b

/-- **Lemma 5.2.7** (p. 153): if `E = 1` and `F = 0` in a coordinate system, then the coordinate
system is normal. The coordinate system has to be nondegenerate. -/
theorem lemma_5_2_7 (hdim : Module.finrank ℝ E = 2) {φ : ℝ × ℝ → Ω} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 φ D)
    (hinj : ∀ z ∈ D, Function.Injective (coordVector I φ z))
    (hE : ∀ z ∈ D, coeffE I φ z = 1) (hF : ∀ z ∈ D, coeffF I φ z = 0) :
    IsNormalCoordinateSystem I φ D := by
  refine isNormalCoordinateSystem_of_coordMetric hD hφ (fun z hz ↦
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod, Module.finrank_self]; exact hdim.symm)).1 (hinj z hz)) hE
    fun z hz w ↦ ?_
  have h6 : ((0, w) : ℝ × ℝ) = w • (0, 1) := by ext <;> simp
  rw [h6, coordMetric_smul_right]
  exact mul_eq_zero_of_right _ (hF z hz)

/-- **Lemma 5.2.8** (p. 153), the Gauss lemma: in normal coordinates the metric coefficient
`F = ⟨X, Y⟩` vanishes identically. The domain of the coordinates contains with `(x, y)` the segment
from `(0, y)` to `(x, y)`; the coordinate system may be degenerate. -/
theorem lemma_5_2_8 {φ : ℝ × ℝ → Ω} {D : Set (ℝ × ℝ)} (h : IsNormalCoordinateSystem I φ D)
    (hD : IsOpen D) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 φ D)
    (hseg : ∀ z ∈ D, ∀ r ∈ uIcc 0 z.1, (r, z.2) ∈ D) : ∀ z ∈ D, coeffF I φ z = 0 :=
  fun z hz ↦ h.coordMetric_eq_zero hD hφ (hseg z hz) 1

/-- **The Gauss lemma in every dimension** (p. 152): in normal coordinates `(x, y)` with `y` in a
normed space `F` the first coordinate vector is orthogonal to the others. -/
theorem lemma_5_2_8_dim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ × F → Ω}
    {D : Set (ℝ × F)} (h : IsNormalCoordinateSystem I φ D) (hD : IsOpen D)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × F) I 2 φ D) (hseg : ∀ z ∈ D, ∀ r ∈ uIcc 0 z.1, (r, z.2) ∈ D)
    (z : ℝ × F) (hz : z ∈ D) (w : F) : coordMetric I φ z (1, 0) (0, w) = 0 :=
  h.coordMetric_eq_zero hD hφ (hseg z hz) w

end Gauss

section Minimality

variable {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω] [I.Boundaryless]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]

/-- **Lemma 5.2.9** (p. 153): let `γ` be a geodesic of unit speed with `γ(0) = p`, and let
`0 ≤ b < r_p`, where `r_p` is the injectivity radius. Then `γ` is a shortest path on `[0, b]`, and
it is the only one: a curve `σ` from `p` to `γ(b)` whose length is at most `b` runs monotonically
along `γ`. The curve `σ` need not be continuous or rectifiable. -/
theorem lemma_5_2_9 {γ : ℝ → Ω} {c d b : ℝ} (hγ : IsGeodesicCurveOn I γ (Ioo c d))
    (h0 : 0 ∈ Ioo c d) (hγ1 : ‖curveVelocity I γ 0‖ = 1) (hb : 0 ≤ b) (hbd : b < d)
    (hr : ENNReal.ofReal b < injectivityRadius I Ω (γ 0)) :
    IsShortestOn γ (Icc 0 b) ∧ dist (γ 0) (γ b) = b ∧
      ∀ (σ : ℝ → Ω) (s t : ℝ), σ s = γ 0 → σ t = γ b →
        eVariationOn σ (Icc s t) ≤ ENNReal.ofReal b →
        ∃ x : ℝ → ℝ, MonotoneOn x (Icc s t) ∧ MapsTo x (Icc s t) (Icc 0 b) ∧
          ∀ u ∈ Icc s t, σ u = γ (x u) := by
  obtain ⟨r, hN, hbr⟩ := lt_injectivityRadius_iff.1 hr
  have hbr : b < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).1 hbr
  have hexp : ∀ t ∈ Icc 0 b, riemannianExp I Ω (γ 0) (t • curveVelocity I γ 0) = γ t :=
    fun t ht ↦ by
      rw [← riemannianExp_sub_smul_curveVelocity hγ h0 ⟨h0.1.trans_le ht.1, ht.2.trans_lt hbd⟩,
        sub_zero]
  have hd : dist (γ 0) (γ b) = b := by
    have := dist_eq_of_isGeodesicCurveOn hγ h0 ⟨h0.1.trans_le hb, hbd⟩ hN
      (by rwa [hγ1, mul_one, sub_zero, abs_of_nonneg hb])
    rwa [hγ1, mul_one, sub_zero, abs_of_nonneg hb] at this
  have hw : ‖b • curveVelocity I γ 0‖ = b := by
    rw [norm_smul, hγ1, mul_one, Real.norm_of_nonneg hb]
  refine ⟨fun s hs t ht ↦ ?_, hd, fun σ s t hs ht hσ ↦ ?_⟩
  · rw [← hexp s hs, ← hexp t ht, dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc
      (by rw [hexp b ⟨hb, le_rfl⟩, hd, hw]) hs ht, hγ1, mul_one]
  · obtain ⟨h1, h2⟩ := eq_riemannianExp_of_eVariationOn_le hN (by rwa [hw]) hs
      (ht.trans (hexp b ⟨hb, le_rfl⟩).symm) (by rwa [hw])
    have h3 : MapsTo (fun u ↦ dist (γ 0) (σ u)) (Icc s t) (Icc 0 b) := fun u hu ↦ by
      refine ⟨dist_nonneg, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff hb, ← edist_dist, ← hs]
      exact (eVariationOn.edist_le σ (left_mem_Icc.2 (hu.1.trans hu.2)) hu).trans hσ
    refine ⟨_, h2, h3, fun u hu ↦ ?_⟩
    rw [← hexp _ (h3 hu)]
    refine (h1 u hu).trans ?_
    rw [hw, smul_smul]
    rcases hb.eq_or_lt with rfl | hb0
    · have : dist (γ 0) (σ u) = 0 := le_antisymm (h3 hu).2 dist_nonneg
      simp [this]
    · rw [div_mul_cancel₀ _ hb0.ne']

/-- **Exercise 5.2.10** (p. 154): all shortest paths are smooth. A shortest path parametrized by arc
length is the restriction of a smooth curve, defined on a larger open interval, which is a geodesic
of unit speed. -/
theorem exercise_5_2_10 {γ : ℝ → Ω} {a b : ℝ} (hab : a < b) (hγ : IsShortestOn γ (Icc a b)) :
    ∃ c < a, ∃ d > b, ∃ δ : ℝ → Ω, EqOn δ γ (Icc a b) ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ (Ioo c d) ∧
      IsGeodesicCurveOn I δ (Ioo c d) ∧ ∀ t ∈ Ioo c d, ‖curveVelocity I δ t‖ = 1 := by
  obtain ⟨c, hc, d, hd, δ, h1, h2, h3⟩ :=
    exists_isGeodesicCurveOn_of_isLocalGeodesicOn_Icc I hab hγ.isLocalGeodesicOn
  exact ⟨c, hc, d, hd, δ, h2, h1.contMDiffOn_infty, h1, h3⟩

variable (I) in
include I in
/-- **Lemma 5.2.11** (p. 154): every point `p` has a neighbourhood such that any two points of it
are joined by exactly one shortest path, and every geodesic segment contained in the neighbourhood
is a shortest path between its end points. Paths are parametrized by arc length. -/
theorem lemma_5_2_11 (p : Ω) : ∃ U : Set Ω, IsOpen U ∧ p ∈ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ∃ γ : ℝ → Ω, IsShortestOn γ (Icc 0 (dist x y)) ∧ γ 0 = x ∧
      γ (dist x y) = y ∧ ∀ σ : ℝ → Ω, IsShortestOn σ (Icc 0 (dist x y)) → σ 0 = x →
        σ (dist x y) = y → EqOn σ γ (Icc 0 (dist x y))) ∧
    ∀ (γ : ℝ → Ω) (a b : ℝ), IsGeodesicCurveOn I γ (Icc a b) →
      (∀ t ∈ Icc a b, ‖curveVelocityWithin I γ (Icc a b) t‖ = 1) → MapsTo γ (Icc a b) U →
        IsShortestOn γ (Icc a b) := by
  obtain ⟨U, h1, h2, h3, h4⟩ := exists_isOpen_forall_isShortestOn I p
  exact ⟨U, h1, h2, h3, fun γ a b hγ hn hU ↦ h4 γ a b (isLocalGeodesicOn_Icc hγ hn) hU⟩

variable (I) in
include I in
/-- **Exercise 5.2.12** (p. 154): the proof of Lemma 5.2.11. Shortest paths and geodesics in the
sense of metric spaces, that is, locally shortest paths, are used here; on an open interval these are
the geodesics of unit speed (`TopComb.RiemannianMetrics.isLocalGeodesicOn_Ioo_iff`). -/
theorem exercise_5_2_12 (p : Ω) : ∃ U : Set Ω, IsOpen U ∧ p ∈ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ∃ γ : ℝ → Ω, IsShortestOn γ (Icc 0 (dist x y)) ∧ γ 0 = x ∧
      γ (dist x y) = y ∧ ∀ σ : ℝ → Ω, IsShortestOn σ (Icc 0 (dist x y)) → σ 0 = x →
        σ (dist x y) = y → EqOn σ γ (Icc 0 (dist x y))) ∧
    ∀ (γ : ℝ → Ω) (a b : ℝ), IsLocalGeodesicOn γ (Icc a b) → MapsTo γ (Icc a b) U →
      IsShortestOn γ (Icc a b) :=
  exists_isOpen_forall_isShortestOn I p

end Minimality

end MetricGeometry

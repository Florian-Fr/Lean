module

public import TopComb.Riemannian.KarcherComparison
import MetricReconstruction.CompactCurvature
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Betweenness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform

/-!
# Convexity radius of a compact Riemannian manifold

A uniform normal radius gives uniqueness of short minimizing segments. Spherical hinge
comparison in a larger normal ball gives midpoint convexity of squared distance along the
segments. Jensen convexity then shows that endpoints in a sufficiently small metric ball have
their whole segment in that ball.
-/

@[expose] public section

open Bundle Metric Real Set TopComb
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private def intervalBlend (a b t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have hn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    refine ⟨add_nonneg (mul_nonneg hn a.2.1) (mul_nonneg t.2.1 b.2.1), ?_⟩
    linarith [mul_nonneg hn (sub_nonneg.mpr a.2.2),
      mul_nonneg t.2.1 (sub_nonneg.mpr b.2.2)]⟩

private theorem isMetricSegment_intervalBlend {γ : unitInterval → M} {x y : M}
    (hγ : IsMetricSegment γ x y) (a b : unitInterval) :
    IsMetricSegment (fun t ↦ γ (intervalBlend a b t)) (γ a) (γ b) := by
  refine ⟨congrArg γ (Subtype.ext (by simp [intervalBlend])),
    congrArg γ (Subtype.ext (by simp [intervalBlend])), fun s t ↦ ?_⟩
  rw [hγ.dist_eq (intervalBlend a b s) (intervalBlend a b t), hγ.dist_eq a b]
  have h : (intervalBlend a b s : ℝ) - (intervalBlend a b t : ℝ) =
      ((s : ℝ) - (t : ℝ)) * ((b : ℝ) - (a : ℝ)) := by
    simp only [intervalBlend]
    ring
  rw [h, abs_mul, abs_sub_comm (b : ℝ) (a : ℝ), mul_assoc]

/-- Endpoints at distance less than the normal radius have a unique minimizing segment. -/
theorem existsUnique_isMetricSegment_of_isNormalDomain [CompleteSpace M] {x y : M} {R : ℝ}
    (hU : IsNormalDomain I M x (ball 0 R)) (hxy : dist x y < R) :
    ∃! γ : unitInterval → M, IsMetricSegment γ x y := by
  obtain ⟨v, hv, hvy⟩ := hU.mem_image_riemannianExp_ball subset_rfl hxy
  have hdist := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hv
  have hvseg := isMetricSegment_riemannianExp_smul (I := I) hdist
  rw [hvy] at hvseg
  refine ⟨_, hvseg, fun γ hγ ↦ ?_⟩
  rw [← hvy] at hγ
  have hγ' := isMetricSegment_iff_isGeodesicSegment.mp hγ
  have hrad := hU.eqOn_riemannianExp_smul_of_isGeodesicSegment subset_rfl hv hγ'
  funext t
  simpa only [IccExtend_val] using hrad t.2

/-- Sufficiently small balls are geodesically convex when the manifold has a common normal
radius and a positive curvature bound. -/
theorem geodesicallyConvex_ball_of_uniform_normalRadius [CompleteSpace M] {κ R s : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hU : ∀ y : M, IsNormalDomain I M y (ball 0 R))
    (hKR : √κ * R ≤ π / 2) (hsR : 6 * s < R) (p : M) :
    GeodesicallyConvex (ball p s) := by
  intro x hx y hy
  have hxp := mem_ball.mp hx
  have hyp := mem_ball.mp hy
  have hs : 0 < s := dist_nonneg.trans_lt hxp
  have hxy : dist x y < 2 * s := by
    linarith [dist_triangle x p y, dist_comm p y]
  refine ⟨existsUnique_isMetricSegment_of_isNormalDomain (hU x) (by linarith), ?_⟩
  intro γ hγ u
  let g : ℝ → M := IccExtend zero_le_one γ
  have hg : IsGeodesicSegment g x y := isMetricSegment_iff_isGeodesicSegment.mp hγ
  have hpγ (t : unitInterval) : dist p (γ t) < 3 * s := by
    have hd := hγ.dist_source t
    have htx := mul_le_of_le_one_left (dist_nonneg (x := x) (y := y)) t.2.2
    linarith [dist_triangle p x (γ t), dist_comm p x]
  have hγγ (a b : unitInterval) : dist (γ a) (γ b) < 2 * s := by
    rw [hγ.dist_eq]
    have hab : |(a : ℝ) - (b : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [a.2.1, b.2.2],
      by linarith [a.2.2, b.2.1]⟩
    exact (mul_le_of_le_one_left dist_nonneg hab).trans_lt hxy
  have hstay (a b : unitInterval) {δ : unitInterval → M} (hδ : IsMetricSegment δ p (γ a))
      (t : unitInterval) : δ t ∈ ball (γ b) R := by
    have hd := hδ.dist_source t
    have hdt := mul_le_of_le_one_left (dist_nonneg (x := p) (y := γ a)) t.2.2
    rw [mem_ball]
    linarith [dist_triangle (δ t) p (γ b), dist_comm (δ t) p, hpγ a, hpγ b]
  have hcont : ContinuousOn (fun t ↦ dist p (g t) ^ 2) (Icc (0 : ℝ) 1) :=
    ((continuous_const.dist continuous_id).comp_continuousOn hg.continuousOn).pow 2
  have hmid (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
      dist p (g ((a + b) / 2)) ^ 2 ≤ (dist p (g a) ^ 2 + dist p (g b) ^ 2) / 2 := by
    let a' : unitInterval := ⟨a, ha⟩
    let b' : unitInterval := ⟨b, hb⟩
    let c : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let m := intervalBlend a' b' c
    have hm : (m : ℝ) = (a + b) / 2 := by
      change (1 - 1 / 2 : ℝ) * a + 1 / 2 * b = _
      ring
    have heq (t : unitInterval) : g t = γ t := IccExtend_val zero_le_one γ t
    rw [← hm, heq m, show g a = γ a' from heq a', show g b = γ b' from heq b']
    by_cases he : γ a' = γ b'
    · have hz := (isMetricSegment_intervalBlend hγ a' b').dist_source c
      change dist (γ a') (γ m) = c * dist (γ a') (γ b') at hz
      rw [← he, dist_self, mul_zero] at hz
      rw [← dist_eq_zero.mp hz, ← he]
      exact le_of_eq (by ring)
    · have hπ (t : unitInterval) : √κ * dist p (γ t) ≤ π := by
        have h := mul_le_mul_of_nonneg_left ((hpγ t).le.trans (by linarith : 3 * s ≤ R))
          (sqrt_nonneg κ)
        linarith [pi_pos]
      exact (dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalTriangle_of_unique hκ hK hKR
        (existsUnique_isMetricSegment_of_isNormalDomain (hU (γ a')) (by linarith [hγγ a' b']))
        (hU (γ m)) he
        (mem_ball.mpr (by linarith [hpγ m]))
        (mem_ball.mpr (by linarith [hγγ a' m]))
        (mem_ball.mpr (by linarith [hγγ b' m]))
        (fun h t ↦ hstay a' m h t) (fun h t ↦ hstay b' m h t)
        (isMetricSegment_intervalBlend hγ a' b') rfl).le
  have hbound := le_chord_of_midpoint hcont.upperSemicontinuousOn
    (fun a ha b hb ↦ by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
      exact hmid a ha b hb) u.2
  rw [hg.source, hg.target, show g u = γ u from IccExtend_val zero_le_one γ u] at hbound
  have hx₂ : dist p x ^ 2 < s ^ 2 := by
    rw [dist_comm p x]
    exact pow_lt_pow_left₀ hxp dist_nonneg (by norm_num)
  have hy₂ : dist p y ^ 2 < s ^ 2 := by
    rw [dist_comm p y]
    exact pow_lt_pow_left₀ hyp dist_nonneg (by norm_num)
  have hnorm : (1 - (u : ℝ)) * dist p x ^ 2 + (u : ℝ) * dist p y ^ 2 < s ^ 2 := by
    have hu₀ : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
    by_cases hu : (u : ℝ) = 0
    · simpa only [hu, sub_zero, one_mul, zero_mul, add_zero] using hx₂
    · have := mul_lt_mul_of_pos_left hy₂ (lt_of_le_of_ne u.2.1 (Ne.symm hu))
      linarith [mul_le_mul_of_nonneg_left hx₂.le hu₀]
  rw [mem_ball, dist_comm]
  nlinarith [hbound.trans_lt hnorm, dist_nonneg (x := p) (y := γ u)]

/-- A compact Riemannian manifold with a positive uniform sectional-curvature upper bound has
positive convexity radius. -/
theorem convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE [CompactSpace M]
    {κ : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) :
    0 < convexityRadius M := by
  obtain ⟨R₀, hR₀, U, _, hU, hnormal⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball
      (I := I) (M := M)
  let R := min R₀ (π / (2 * √κ))
  have hk : 0 < √κ := sqrt_pos.mpr hκ
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hKR : √κ * R ≤ π / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right R₀ (π / (2 * √κ))) hk.le
    calc
      √κ * R ≤ √κ * (π / (2 * √κ)) := h
      _ = π / 2 := by field_simp
  have hU' (y : M) : IsNormalDomain I M y (ball 0 R) :=
    (hnormal y (hU (mem_univ y))).ball (ball_subset_ball hRR) hR
  refine (ENNReal.ofReal_pos.mpr (div_pos hR (by norm_num : (0 : ℝ) < 6))).trans_le
    (le_convexityRadius fun p s _ hsR ↦ ?_)
  apply geodesicallyConvex_ball_of_uniform_normalRadius hκ hK hU' hKR _ p
  linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < R / 6)).mp hsR]

variable (I M) in
include I in
/-- The convexity radius of a compact Riemannian manifold is positive. -/
theorem convexityRadius_pos_of_compactSpace [CompactSpace M] : 0 < convexityRadius M := by
  obtain ⟨κ, hκ, hK⟩ := exists_pos_sectionalCurvatureLE_of_compactSpace I M
  exact convexityRadius_pos_of_compactSpace_of_sectionalCurvatureLE hκ hK

end MetricReconstruction

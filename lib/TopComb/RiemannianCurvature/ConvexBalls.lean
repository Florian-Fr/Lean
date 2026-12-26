module

public import TopComb.ModelSpaces.Subspaces
public import TopComb.NormalBalls.Basic
public import TopComb.Riemannian.Convexity
public import TopComb.RiemannianCurvature.PointwiseRauch
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TopComb.NormalBalls.Geodesics
import TopComb.RiemannianCurvature.CurvatureAtPoint
import TopComb.RiemannianCurvature.CurvatureBounds

/-!
# Small balls in Riemannian manifolds are convex

The sectional curvatures of a Riemannian manifold are bounded on every compact set, above and below.
So every Riemannian manifold is, as a length space, a space of curvature bounded above and of
curvature bounded below in the sense of comparison triangles (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Definition 4.6.5). In particular every point is the centre of
normal balls, and small balls are geodesically convex: any two points of the ball are joined by
exactly one shortest path, and this path lies in the ball. The radius can be chosen uniformly for
the points of a compact set. The manifold has any dimension and need not be complete.

## Main results

* `exists_forall_sectionalCurvature_bounds`: bounds of the sectional curvatures on compact sets.
* `curvatureBoundedAbove`, `curvatureBoundedBelow`: every Riemannian manifold is a space of
  curvature bounded above and below.
* `exists_forall_isNormalBall_of_isCompact`: one number `κ` and one radius give normal balls about
  all points of a compact set.
* `IsNormalRegion.geodesicallyConvex`: normal regions of metric spaces are geodesically convex in
  the strong sense, with unique shortest paths.
* `exists_forall_geodesicallyConvex_ball`: **small balls are convex**, uniformly on compact sets.
-/

public section

open Bundle CovariantDerivative Filter Metric Set TauCeti TauCeti.Manifold
open TopComb.LengthSpaces TopComb.ModelSpaces TopComb.NormalBalls
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace TopComb.RiemannianCurvature

/-- **Normal regions are geodesically convex**: any two points are joined by exactly one shortest
path of the space, and this path lies in the region. -/
theorem _root_.TopComb.NormalBalls.IsNormalRegion.geodesicallyConvex {X : Type*} [MetricSpace X]
    {κ : ℝ} {U : Set X} (hU : IsNormalRegion κ U) : GeodesicallyConvex U := by
  refine fun x hx y hy ↦ ⟨?_, fun γ hγ t ↦ ?_⟩
  · obtain ⟨γ, hγ, -, huniq⟩ := hU.existsUnique_geodesicSegment hx hy
    refine ⟨_, isMetricSegment_of_isGeodesicSegment hγ, fun σ hσ ↦ funext fun t ↦ ?_⟩
    have := huniq _ (isMetricSegment_iff_isGeodesicSegment.1 hσ) t.2
    rwa [IccExtend_val] at this
  · have := hU.mapsTo hx hy (isMetricSegment_iff_isGeodesicSegment.1 hγ) t.2
    rwa [IccExtend_val] at this

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Bounds

variable
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A bound of the curvature tensor bounds the sectional curvatures. -/
private theorem sectionalCurvature_bounds {C : ℝ} {x : M}
    (h : ∀ u v w : TangentSpace I x,
      ‖(leviCivitaConnection I M).curvatureTensor x u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖) :
    SectionalCurvatureLEAt I M C x ∧ SectionalCurvatureGEAt I M (-C) x := by
  have key : ∀ T Y : TangentSpace I x, Orthonormal ℝ ![T, Y] →
      |(leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x T Y| ≤ C := fun T Y hTY ↦ by
    have hT : ‖T‖ = 1 := hTY.1 0
    have hY : ‖Y‖ = 1 := hTY.1 1
    rw [sectionalCurvature_eq_of_orthonormal _ _ _ _ _ hTY]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := h T Y Y
    simp only [hT, hY, mul_one] at this ⊢
    exact this
  exact ⟨sectionalCurvatureLEAt_iff_orthonormal.2 fun T Y hTY ↦ (abs_le.1 (key T Y hTY)).2,
    sectionalCurvatureGEAt_iff_orthonormal.2 fun T Y hTY ↦ (abs_le.1 (key T Y hTY)).1⟩

variable (I) in
/-- **The sectional curvatures are bounded on compact sets.** -/
theorem exists_forall_sectionalCurvature_bounds {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ x ∈ K, SectionalCurvatureLEAt I M C x ∧ SectionalCurvatureGEAt I M (-C) x := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C, hC⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) (leviCivitaConnection I M) hK
  exact ⟨C, fun x hx ↦ sectionalCurvature_bounds (hC x hx)⟩

variable (I) in
/-- The sectional curvatures are bounded near every point. -/
theorem exists_eventually_sectionalCurvature_bounds (p : M) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 p, SectionalCurvatureLEAt I M C x ∧ SectionalCurvatureGEAt I M (-C) x := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C, hC⟩ := eventually_norm_curvatureTensor_le (F := E)
    (V := fun x : M ↦ TangentSpace I x) (leviCivitaConnection I M) p
  exact ⟨C, hC.mono fun x hx ↦ sectionalCurvature_bounds hx⟩

end Bounds

variable [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

variable (I M) in
include I in
/-- **Every Riemannian manifold is a space of curvature bounded above.** -/
theorem curvatureBoundedAbove : CurvatureBoundedAbove M where
  exists_isCATOn p := by
    obtain ⟨C, hC⟩ := exists_eventually_sectionalCurvature_bounds I p
    obtain ⟨ρ, hρ, h⟩ := exists_isCATOn_ball (hC.mono fun _ h ↦ h.1)
    exact ⟨C, _, ball_mem_nhds p hρ, h⟩

variable (I M) in
include I in
/-- **Every Riemannian manifold is a space of curvature bounded below.** -/
theorem curvatureBoundedBelow : CurvatureBoundedBelow M where
  exists_isCBBOn p := by
    obtain ⟨C, hC⟩ := exists_eventually_sectionalCurvature_bounds I p
    obtain ⟨ρ, hρ, h⟩ := exists_isCBBOn_ball (hC.mono fun _ h ↦ h.2)
    exact ⟨-C, _, ball_mem_nhds p hρ, h⟩

private theorem isNormalBall_mono_curvature {X : Type*} [MetricSpace X] {κ κ' : ℝ} {p : X} {r s : ℝ}
    (h : IsNormalBall κ p r) (hκ : κ ≤ κ') (hs : 0 < s) (hsr : s ≤ r)
    (hs' : √κ' * s < Real.pi / 2) : IsNormalBall κ' p s :=
  ⟨hs, hs', (h.mono hs hsr).isCATOn.mono_curvature hκ⟩

private theorem exists_radius_union {X : Type*} [MetricSpace X] {s t : Set X}
    (hs : ∃ κ : ℝ, ∃ r > 0, ∀ p ∈ s, IsNormalBall κ p r)
    (ht : ∃ κ : ℝ, ∃ r > 0, ∀ p ∈ t, IsNormalBall κ p r) :
    ∃ κ : ℝ, ∃ r > 0, ∀ p ∈ s ∪ t, IsNormalBall κ p r := by
  obtain ⟨κ₁, r₁, h₁, hs⟩ := hs
  obtain ⟨κ₂, r₂, h₂, ht⟩ := ht
  set κ := max κ₁ κ₂
  have hpos : 0 < √κ + 1 := by positivity
  have hpi := Real.pi_pos
  obtain ⟨r, hr, h1, h2, h3⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ Real.pi / 2 / (√κ + 1) :=
    ⟨min r₁ (min r₂ (Real.pi / 2 / (√κ + 1))), by positivity, by simp, by simp, by simp⟩
  rw [le_div_iff₀ hpos] at h3
  refine ⟨κ, r, hr, fun p hp ↦ ?_⟩
  rcases hp with hp | hp
  · exact isNormalBall_mono_curvature (hs p hp) (le_max_left _ _) hr h1 (by linarith)
  · exact isNormalBall_mono_curvature (ht p hp) (le_max_right _ _) hr h2 (by linarith)

/-- **Uniform normal balls** in a space of curvature bounded above: for a compact set there are a
number `κ` and a radius `r` such that the balls of radius `r` about the points of the set are normal
balls for curvature at most `κ`. -/
theorem exists_forall_isNormalBall_of_isCompact {X : Type*} [MetricSpace X]
    [CurvatureBoundedAbove X] {K : Set X} (hK : IsCompact K) :
    ∃ κ : ℝ, ∃ r > 0, ∀ p ∈ K, IsNormalBall κ p r := by
  refine hK.induction_on ⟨0, 1, one_pos, by simp⟩
    (fun _ _ hst ⟨κ, r, hr, h⟩ ↦ ⟨κ, r, hr, fun p hp ↦ h p (hst hp)⟩)
    (fun _ _ hs ht ↦ exists_radius_union hs ht) fun p _ ↦ ?_
  obtain ⟨κ, r, h, -⟩ := CurvatureBoundedAbove.exists_isNormalBall p univ_mem
  have hr := h.pos
  refine ⟨ball p (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (by positivity)), κ, r / 2,
    by positivity, fun q hq ↦ h.of_subset (by positivity) (by linarith) (ball_subset_ball' ?_)⟩
  linarith [mem_ball.1 hq]

variable (I) in
include I in
/-- **Small balls in Riemannian manifolds are convex**, uniformly on compact sets: for a compact set
`K` there is a radius `r > 0` such that for `p ∈ K` and `0 < s ≤ r` any two points of the ball of
radius `s` about `p` are joined by exactly one shortest path, and this path lies in the ball. -/
theorem exists_forall_geodesicallyConvex_ball {K : Set M} (hK : IsCompact K) :
    ∃ r > 0, ∀ p ∈ K, ∀ s, 0 < s → s ≤ r → GeodesicallyConvex (ball p s) := by
  have := curvatureBoundedAbove I M
  obtain ⟨κ, r, hr, h⟩ := exists_forall_isNormalBall_of_isCompact hK
  exact ⟨r, hr, fun p hp s hs hsr ↦ ((h p hp).mono hs hsr).isNormalRegion.geodesicallyConvex⟩

variable (I) in
include I in
/-- **The convexity radius of a compact Riemannian manifold is positive.** -/
theorem convexityRadius_pos_of_compactSpace [CompactSpace M] : 0 < TopComb.convexityRadius M := by
  obtain ⟨r, hr, h⟩ := exists_forall_geodesicallyConvex_ball I (isCompact_univ (X := M))
  refine (ENNReal.ofReal_pos.2 hr).trans_le (le_convexityRadius fun p s hs hsr ↦
    h p (mem_univ p) s hs ((ENNReal.ofReal_lt_ofReal_iff hr).1 hsr).le)

end TopComb.RiemannianCurvature

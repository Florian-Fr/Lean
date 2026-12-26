module

public import TopComb.MetricAngles.FirstVariation
public import TopComb.LengthSpaces.HopfRinow
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The derivative of the distance from a point and from a closed set

Let `X` be a proper geodesic space with curvature at most `κ` or at least `κ`, for example a
complete locally compact length space with such a bound. Let `γ` be a curve with a direction at
`γ 0` and with speed `v`, for example a shortest path (`v = 1`), and let `A` be a nonempty closed
set that does not contain `γ 0`.

* `shortestAngles γ A`: the set of the angles between `γ` and the shortest paths from `γ 0` to `A`,
  that is, the geodesic segments of length `d(γ 0, A)` with end point in `A`.
* `exists_isLeast_shortestAngles`: this set has a smallest element `α_min`.
* `hasDerivWithinAt_infDist`: **the function `t ↦ d(γ t, A)` has the right derivative `-v cos α_min`
  at `0`**. For `A = {q}` this is the derivative of the distance from a point,
  `hasDerivWithinAt_dist`.
* `isLeast_upperAngle_of_tendsto`: if shortest paths from `γ (t i)` to `A` converge to `σ₀`, where
  `t i → 0+`, then the angle between `γ` and `σ₀` is `α_min`.
* `exists_hasDerivWithinAt_dist_dist`: for two curves `γ₁`, `γ₂` the function `d(γ₁ t, γ₂ t)` has a
  right derivative at `0`. It is the smallest value of `-v₁ cos α₁ - v₂ cos α₂` for the geodesic
  segments between the starting points.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Corollary 4.5.7, Remark
4.5.8 and Exercise 4.5.11. Limits of shortest paths are taken along ultrafilters.
-/

@[expose] public section

open Real Set Filter TauCeti Metric TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

variable {X : Type*} [MetricSpace X] {κ ε v : ℝ} {γ γ₁ γ₂ σ₀ : ℝ → X} {A : Set X}
  {ι : Type*} {l : Filter ι} {t : ι → ℝ} {σi : ι → ℝ → X}

/-- The **angles between a curve and the shortest paths to a set**: the upper angles between `γ` and
the geodesic segments from `γ 0` to points `q` of `A` with `d(γ 0, q) = d(γ 0, A)`. -/
def shortestAngles (γ : ℝ → X) (A : Set X) : Set ℝ :=
  {α | ∃ q ∈ A, dist (γ 0) q = infDist (γ 0) A ∧ ∃ σ : ℝ → X, IsGeodesicSegment σ (γ 0) q ∧
    upperAngle γ σ = α}

theorem shortestAngles_singleton (γ : ℝ → X) (q : X) : shortestAngles γ {q} =
    {α | ∃ σ : ℝ → X, IsGeodesicSegment σ (γ 0) q ∧ upperAngle γ σ = α} := by
  ext α
  simp [shortestAngles]

/-! ### Limits along ultrafilters -/

/-- In a proper space geodesic segments with convergent end points converge pointwise along every
ultrafilter. -/
theorem exists_tendsto_segment [ProperSpace X] (l : Ultrafilter ι) {x y : ι → X} {x₀ y₀ : X}
    (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (x i) (y i)) (hx : Tendsto x l (𝓝 x₀))
    (hy : Tendsto y l (𝓝 y₀)) :
    ∃ σ₀ : ℝ → X, IsGeodesicSegment σ₀ x₀ y₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s)) := by
  have h1 (s : ℝ) : ∃ z, s ∈ Icc (0 : ℝ) 1 → Tendsto (fun i => σi i s) l (𝓝 z) := by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have h2 : ∀ᶠ i in l, σi i s ∈ closedBall x₀ (dist x₀ y₀ + 2) := by
        filter_upwards [hσ, (tendsto_order.1 (hx.dist hy)).2 _ (lt_add_one _),
          hx.eventually (ball_mem_nhds _ one_pos)] with i h3 h4 h5
        have h6 := h3.dist_source_apply hs
        have h7 := mul_le_of_le_one_left (dist_nonneg (x := x i) (y := y i)) hs.2
        have h8 : dist (x i) x₀ < 1 := h5
        rw [mem_closedBall]
        linarith [dist_triangle_left (σi i s) x₀ (x i)]
      obtain ⟨z, -, hz⟩ := (isCompact_closedBall x₀ (dist x₀ y₀ + 2)).ultrafilter_le_nhds
        (l.map fun i => σi i s) (le_principal_iff.2 h2)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨x₀, fun h => absurd h hs⟩
  choose σ₀ hσ₀ using h1
  exact ⟨σ₀, isGeodesicSegment_of_tendsto hσ hx hy hσ₀, hσ₀⟩

/-- In a proper space nearest points of a closed set converge along an ultrafilter to a nearest
point. -/
theorem exists_tendsto_nearest [ProperSpace X] (hA : IsClosed A) (l : Ultrafilter ι) {x q : ι → X}
    {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (hq : ∀ᶠ i in l, q i ∈ A ∧ dist (x i) (q i) = infDist (x i)
      A) :
    ∃ q₀ ∈ A, Tendsto q l (𝓝 q₀) ∧ dist x₀ q₀ = infDist x₀ A := by
  have h1 : Tendsto (fun i => infDist (x i) A) l (𝓝 (infDist x₀ A)) :=
    ((continuous_infDist_pt A).tendsto x₀).comp hx
  have h2 : ∀ᶠ i in l, q i ∈ closedBall x₀ (infDist x₀ A + 2) := by
    filter_upwards [hq, (tendsto_order.1 h1).2 _ (lt_add_one _),
      hx.eventually (ball_mem_nhds _ one_pos)] with i h3 h4 h5
    have h8 : dist (x i) x₀ < 1 := h5
    rw [mem_closedBall]
    linarith [dist_triangle_left (q i) x₀ (x i), h3.2]
  obtain ⟨q₀, -, hq₀⟩ := (isCompact_closedBall x₀ (infDist x₀ A + 2)).ultrafilter_le_nhds
    (l.map q) (le_principal_iff.2 h2)
  have hq₀ : Tendsto q l (𝓝 q₀) := hq₀
  exact ⟨q₀, hA.mem_of_tendsto hq₀ (hq.mono fun _ h => h.1), hq₀,
    tendsto_nhds_unique ((hx.dist hq₀).congr' (hq.mono fun _ h => h.2)) h1⟩

/-! ### The estimates -/

/-- **The first variation inequality for the distance from a set**. There is no condition on the
curvature. -/
theorem eventually_infDist_le (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) (h0 : 0 < infDist (γ 0) A)
    {α : ℝ} (hα : α ∈ shortestAngles γ A) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      infDist (γ t) A ≤ infDist (γ 0) A - dist (γ 0) (γ t) * (cos α - ε) := by
  obtain ⟨q, hq, hd, σ, hσ, rfl⟩ := hα
  have hne : γ 0 ≠ q := dist_pos.1 (by rwa [hd])
  filter_upwards [eventually_dist_dist_le (γ₂ := fun _ => q) hγ tendsto_const_nhds hσ hne hε]
    with t ht
  rw [dist_self, zero_mul, sub_zero, hd] at ht
  exact (infDist_le_dist_of_mem hq).trans ht

/-- **The lower estimate for the distance from a set** in a space with a curvature bound: geodesic
segments of length `d(γ (t i), A)` from `γ (t i)` to points of `A` converge to `σ₀`. -/
theorem eventually_infDist_le_add (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasAngle γ γ 0)
    (hγ' : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) {q : ι → X} {q₀ : X} (hne : γ 0 ≠ q₀)
    (ht : Tendsto t l (𝓝[>] 0)) (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (γ (t i)) (q i))
    (hq : ∀ᶠ i in l, q i ∈ A ∧ dist (γ (t i)) (q i) = infDist (γ (t i)) A)
    (h₀ : IsGeodesicSegment σ₀ (γ 0) q₀)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) (hε : 0 < ε) :
    ∀ᶠ i in l, infDist (γ 0) A ≤
      infDist (γ (t i)) A + dist (γ 0) (γ (t i)) * (cos (upperAngle γ σ₀) + ε) := by
  obtain ⟨s, hs, k⟩ := exists_eventually_dist_segment_le hκ hγ hγ' h₀ hne ht hlim hε
  filter_upwards [hσ, hq, k] with i hi hqi k
  have h1 := hi.dist_add_dist ⟨hs.1.le, by linarith [hs.2]⟩
  linarith [infDist_le_dist_of_mem (x := γ 0) hqi.1, dist_triangle (γ 0) (σi i s) (q i), hqi.2]

/-- Limits of shortest paths from `γ (t i)` to `A` form the smallest possible angle with `γ`. The
points `γ (t i)` are different from `γ 0`. -/
private theorem isLeast_aux [l.NeBot] (hκ : CurvatureLE κ X ∨ CurvatureGE κ X)
    (hγ : HasDirection γ) {q : ι → X} {q₀ : X} (h0 : 0 < infDist (γ 0) A) (hq₀ : q₀ ∈ A)
    (hd : dist (γ 0) q₀ = infDist (γ 0) A) (ht : Tendsto t l (𝓝[>] 0))
    (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (γ (t i)) (q i))
    (hq : ∀ᶠ i in l, q i ∈ A ∧ dist (γ (t i)) (q i) = infDist (γ (t i)) A)
    (h₀ : IsGeodesicSegment σ₀ (γ 0) q₀)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) :
    IsLeast (shortestAngles γ A) (upperAngle γ σ₀) := by
  refine ⟨⟨q₀, hq₀, hd, σ₀, h₀, rfl⟩, fun α hα => ?_⟩
  have hαI : α ∈ Icc 0 π := by
    obtain ⟨-, -, -, σ, -, rfl⟩ := hα
    exact ⟨upperAngle_nonneg _ _, upperAngle_le_pi _ _⟩
  refine (strictAntiOn_cos.le_iff_ge hαI ⟨upperAngle_nonneg γ σ₀, upperAngle_le_pi γ σ₀⟩).1 ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i, h1, h2, h3⟩ := ((ht.eventually (eventually_infDist_le hγ.tendsto h0 hα
    (half_pos hε))).and ((eventually_infDist_le_add hκ hγ.hasAngle_self hγ.tendsto
    (dist_pos.1 (by rwa [hd])) ht hσ hq h₀ hlim (half_pos hε)).and
      (ht.eventually hγ.eventually_pos))).exists
  by_contra! hlt
  nlinarith

/-- **Limits of shortest paths form the smallest angle** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Remark 4.5.8, for closed sets): let `σi i` be shortest paths from
`γ (t i)` to `A`, where `t i → 0+`, with end points `q i`. If they converge pointwise to `σ₀`, then
`σ₀` is a shortest path from `γ 0` to `A`, and its angle with `γ` is the smallest one. -/
theorem isLeast_upperAngle_of_tendsto [l.NeBot] (hκ : CurvatureLE κ X ∨ CurvatureGE κ X)
    (hγ : HasDirection γ) {q : ι → X} (hA : IsClosed A) (h0 : 0 < infDist (γ 0) A)
    (ht : Tendsto t l (𝓝[>] 0)) (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (γ (t i)) (q i))
    (hq : ∀ᶠ i in l, q i ∈ A ∧ dist (γ (t i)) (q i) = infDist (γ (t i)) A)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) :
    IsLeast (shortestAngles γ A) (upperAngle γ σ₀) := by
  have hx : Tendsto (fun i => γ (t i)) l (𝓝 (γ 0)) := hγ.tendsto.comp ht
  have hy : Tendsto q l (𝓝 (σ₀ 1)) := (hlim 1 (right_mem_Icc.2 zero_le_one)).congr'
    (hσ.mono fun i hi => hi.target)
  have h1 : Tendsto (fun i => infDist (γ (t i)) A) l (𝓝 (infDist (γ 0) A)) :=
    ((continuous_infDist_pt A).tendsto _).comp hx
  exact isLeast_aux hκ hγ h0 (hA.mem_of_tendsto hy (hq.mono fun _ h => h.1))
    (tendsto_nhds_unique ((hx.dist hy).congr' (hq.mono fun _ h => h.2)) h1) ht hσ hq
    (isGeodesicSegment_of_tendsto hσ hx hy hlim) hlim

section Proper

variable [ProperSpace X] [IsGeodesicSpace X]

/-- Shortest paths from the points of `γ` to `A` and a limit along an ultrafilter. -/
private theorem exists_limit (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasDirection γ)
    (hA : IsClosed A) (hA' : A.Nonempty) (h0 : 0 < infDist (γ 0) A) (u : Ultrafilter ℝ)
    (hu : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ α, IsLeast (shortestAngles γ A) α ∧ ∀ ε > 0, ∀ᶠ t in (u : Filter ℝ),
      infDist (γ 0) A ≤ infDist (γ t) A + dist (γ 0) (γ t) * (cos α + ε) := by
  have h1 (t : ℝ) : ∃ q ∈ A, infDist (γ t) A = dist (γ t) q := hA.exists_infDist_eq_dist hA' _
  choose q hqA hq using h1
  have h2 (t : ℝ) : ∃ σ : ℝ → X, IsGeodesicSegment σ (γ t) (q t) :=
    IsGeodesicSpace.exists_isGeodesicSegment _ _
  choose σ hσ using h2
  have hq' : ∀ᶠ t in (u : Filter ℝ), q t ∈ A ∧ dist (γ t) (q t) = infDist (γ t) A :=
    .of_forall fun t => ⟨hqA t, (hq t).symm⟩
  have hx : Tendsto γ u (𝓝 (γ 0)) := hγ.tendsto.mono_left hu
  obtain ⟨q₀, hq₀, hqt, hd⟩ := exists_tendsto_nearest hA u hx hq'
  obtain ⟨σ₀, h₀, hlim⟩ := exists_tendsto_segment u (.of_forall hσ) hx hqt
  exact ⟨upperAngle γ σ₀, isLeast_aux (t := id) hκ hγ h0 hq₀ hd hu (.of_forall hσ) hq' h₀ hlim,
    fun ε hε => eventually_infDist_le_add (t := id) hκ hγ.hasAngle_self hγ.tendsto
      (dist_pos.1 (by rwa [hd])) hu (.of_forall hσ) hq' h₀ hlim hε⟩

/-- **The smallest angle is attained** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Corollary 4.5.7 and Exercise 4.5.11): among the angles between `γ` and the shortest
paths from `γ 0` to a closed set there is a smallest one. -/
theorem exists_isLeast_shortestAngles (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasDirection γ)
    (hA : IsClosed A) (hA' : A.Nonempty) (h0 : γ 0 ∉ A) :
    ∃ α, IsLeast (shortestAngles γ A) α := by
  obtain ⟨α, hα, -⟩ := exists_limit hκ hγ hA hA' ((hA.notMem_iff_infDist_pos hA').1 h0)
    (Ultrafilter.of (𝓝[>] 0)) (Ultrafilter.of_le _)
  exact ⟨α, hα⟩

/-- **The derivative of the distance from a closed set, normalized by the distance**: the quotients
`(d(γ t, A) - d(γ 0, A)) / d(γ 0, γ t)` converge to `-cos α_min`. -/
theorem tendsto_infDist_div_dist (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasDirection γ)
    (hA : IsClosed A) (hA' : A.Nonempty) (h0 : γ 0 ∉ A) :
    Tendsto (fun t => (infDist (γ t) A - infDist (γ 0) A) / dist (γ 0) (γ t)) (𝓝[>] 0)
      (𝓝 (-cos (sInf (shortestAngles γ A)))) := by
  have h0' := (hA.notMem_iff_infDist_pos hA').1 h0
  obtain ⟨α, hα⟩ := exists_isLeast_shortestAngles hκ hγ hA hA' h0
  rw [hα.csInf_eq]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), infDist (γ 0) A ≤
      infDist (γ t) A + dist (γ 0) (γ t) * (cos α + ε / 2) := by
    refine mem_iff_ultrafilter.2 fun u hu => ?_
    obtain ⟨α', hα', h⟩ := exists_limit hκ hγ hA hA' h0' u hu
    rw [hα.unique hα']
    exact h _ (half_pos hε)
  filter_upwards [h1, eventually_infDist_le hγ.tendsto h0' hα.1 (half_pos hε), hγ.eventually_pos]
    with t h1 h2 h3
  rw [Real.dist_eq, sub_neg_eq_add, div_add' _ _ _ h3.ne', abs_div, abs_of_pos h3,
    div_lt_iff₀ h3, abs_lt]
  constructor <;> nlinarith

/-- **The first variation formula for the distance from a closed set** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.5.11, for every curvature bound): let `γ` be
a curve with a direction and with speed `v` at `0`, and let `A` be a nonempty closed set with
`γ 0 ∉ A`. The function `t ↦ d(γ t, A)` has the right derivative `-v cos α_min` at `0`, where
  `α_min` is
the smallest angle between `γ` and the shortest paths from `γ 0` to `A`. -/
theorem hasDerivWithinAt_infDist (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasDirection γ)
    (hv : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 v)) (hA : IsClosed A)
    (hA' : A.Nonempty) (h0 : γ 0 ∉ A) :
    HasDerivWithinAt (fun t => infDist (γ t) A) (-(v * cos (sInf (shortestAngles γ A)))) (Ici 0)
      0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have := hv.mul (tendsto_infDist_div_dist hκ hγ hA hA' h0)
  rw [mul_neg] at this
  refine this.congr' ?_
  filter_upwards [hγ.eventually_pos] with t ht
  rw [slope_def_field, sub_zero]
  field_simp

/-- **The first variation formula for the distance from a point** (D. Burago, Y. Burago, S. Ivanov,
  *A
Course in Metric Geometry*, 2001, Corollary 4.5.7, for every curvature bound): the function
`t ↦ d(γ t, q)` has the right derivative `-v cos α_min` at `0`, where `α_min` is the smallest angle
between `γ` and the geodesic segments from `γ 0` to `q`. -/
theorem hasDerivWithinAt_dist (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasDirection γ)
    (hv : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 v)) {q : X} (h0 : γ 0 ≠ q) :
    HasDerivWithinAt (fun t => dist (γ t) q) (-(v * cos (sInf (shortestAngles γ {q})))) (Ici 0)
      0 := by
  simpa only [infDist_singleton] using
    hasDerivWithinAt_infDist hκ hγ hv isClosed_singleton (singleton_nonempty q) h0

/-- **The first variation formula along a shortest path**, for the distance from a closed set. -/
theorem _root_.TopComb.LengthSpaces.IsShortestOn.hasDerivWithinAt_infDist {a : ℝ} (ha : 0 < a)
    (hγ : IsShortestOn γ (Icc 0 a)) (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hA : IsClosed A)
    (hA' : A.Nonempty) (h0 : γ 0 ∉ A) :
    HasDerivWithinAt (fun t => infDist (γ t) A) (-cos (sInf (shortestAngles γ A))) (Ici 0) 0 := by
  have h1 : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    rw [hγ.dist_zero (Ioo_subset_Icc_self ht), div_self ht.1.ne']
  simpa using MetricAngles.hasDerivWithinAt_infDist hκ (hγ.hasDirection ha) h1 hA hA' h0

/-- **The right derivative of the distance between the points of two curves** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.5.10 together with Corollary 4.5.7). It
is the smallest value of `-v₁ cos α₁ - v₂ cos α₂` for the geodesic segments `σ` from `γ₁ 0` to
`γ₂ 0`, where `α₁`, `α₂` are the angles of `σ` with `γ₁` and `γ₂` at its end points. -/
theorem exists_hasDerivWithinAt_dist_dist (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {v₁ v₂ : ℝ}
    (h₁ : HasAngle γ₁ γ₁ 0) (h₁' : Tendsto γ₁ (𝓝[>] 0) (𝓝 (γ₁ 0)))
    (hv₁ : Tendsto (fun t => dist (γ₁ 0) (γ₁ t) / t) (𝓝[>] 0) (𝓝 v₁)) (h₂ : HasAngle γ₂ γ₂ 0)
    (h₂' : Tendsto γ₂ (𝓝[>] 0) (𝓝 (γ₂ 0)))
    (hv₂ : Tendsto (fun t => dist (γ₂ 0) (γ₂ t) / t) (𝓝[>] 0) (𝓝 v₂)) (hne : γ₁ 0 ≠ γ₂ 0) :
    ∃ D, IsLeast {d | ∃ σ : ℝ → X, IsGeodesicSegment σ (γ₁ 0) (γ₂ 0) ∧
        d = -(v₁ * cos (upperAngle γ₁ σ)) - v₂ * cos (upperAngle γ₂ fun s => σ (1 - s))} D ∧
      HasDerivWithinAt (fun t => dist (γ₁ t) (γ₂ t)) D (Ici 0) 0 := by
  set S := {d | ∃ σ : ℝ → X, IsGeodesicSegment σ (γ₁ 0) (γ₂ 0) ∧
    d = -(v₁ * cos (upperAngle γ₁ σ)) - v₂ * cos (upperAngle γ₂ fun s => σ (1 - s))}
  set f : ℝ → ℝ := fun t => (dist (γ₁ t) (γ₂ t) - dist (γ₁ 0) (γ₂ 0)) / t
  have h3 (t : ℝ) : ∃ σ : ℝ → X, IsGeodesicSegment σ (γ₁ t) (γ₂ t) :=
    IsGeodesicSpace.exists_isGeodesicSegment _ _
  choose σ hσ using h3
  -- each ultrafilter limit is the smallest element of `S`
  have key (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ 𝓝[>] 0) : ∃ D, IsLeast S D ∧
      Tendsto f u (𝓝 D) := by
    obtain ⟨σ₀, h₀, hlim⟩ := exists_tendsto_segment u (.of_forall hσ) (h₁'.mono_left hu)
      (h₂'.mono_left hu)
    have h4 : Tendsto f u _ := tendsto_dist_dist_div (t := id) hκ h₁ h₁' hv₁ h₂ h₂' hv₂ hne hu
      (.of_forall hσ) hlim
    refine ⟨_, ⟨⟨σ₀, h₀, rfl⟩, ?_⟩, h4⟩
    rintro _ ⟨τ, hτ, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hv0 (ζ : ℝ → X) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ dist (ζ 0) (ζ t) / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht using div_nonneg dist_nonneg (le_of_lt ht)
    have hv : 0 ≤ v₁ + v₂ :=
      add_nonneg (ge_of_tendsto hv₁ (hv0 γ₁)) (ge_of_tendsto hv₂ (hv0 γ₂))
    have hε' : 0 < ε / (v₁ + v₂ + 1) := by positivity
    set c₁ := cos (upperAngle γ₁ τ)
    set c₂ := cos (upperAngle γ₂ fun s => τ (1 - s))
    have h5 : Tendsto (fun t => -(dist (γ₁ 0) (γ₁ t) / t * (c₁ - ε / (v₁ + v₂ + 1))) -
        dist (γ₂ 0) (γ₂ t) / t * (c₂ - ε / (v₁ + v₂ + 1))) u
        (𝓝 (-(v₁ * (c₁ - ε / (v₁ + v₂ + 1))) - v₂ * (c₂ - ε / (v₁ + v₂ + 1)))) :=
      ((hv₁.mul_const _).neg.sub (hv₂.mul_const _)).mono_left hu
    have h6 : (v₁ + v₂) * (ε / (v₁ + v₂ + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    refine (le_of_tendsto_of_tendsto h4 h5 ?_).trans (by linarith)
    filter_upwards [hu (eventually_dist_dist_le h₁' h₂' hτ hne hε'), hu self_mem_nhdsWithin]
      with t h7 ht
    have ht : 0 < t := ht
    simp only [f]
    rw [div_le_iff₀ ht, sub_mul, neg_mul, mul_right_comm, div_mul_cancel₀ _ ht.ne', mul_right_comm,
      div_mul_cancel₀ _ ht.ne']
    linarith
  obtain ⟨D, hD, -⟩ := key (Ultrafilter.of (𝓝[>] 0)) (Ultrafilter.of_le _)
  refine ⟨D, hD, ?_⟩
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine (tendsto_iff_ultrafilter f _ _).2 (fun u hu => ?_) |>.congr fun t => ?_
  · obtain ⟨D', hD', h⟩ := key u hu
    rwa [hD.unique hD']
  · rw [slope_def_field, sub_zero]

end Proper

/-! ### Complete locally compact length spaces -/

/-- **The derivative of the distance from a point in complete locally compact length spaces** of
curvature at most `κ` or at least `κ` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
  Geometry*,
2001, Corollary 4.5.7): along a shortest path `γ` the function `t ↦ d(γ t, q)` has the right
derivative `-cos α_min` at `0`, and the smallest angle `α_min` between `γ` and the shortest paths
  from
`γ 0` to `q` is attained. -/
theorem _root_.TopComb.LengthSpaces.IsShortestOn.exists_hasDerivWithinAt_dist [IsLengthSpace X]
    [LocallyCompactSpace X] [CompleteSpace X] {a : ℝ} (ha : 0 < a) (hγ : IsShortestOn γ (Icc 0 a))
    (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {q : X} (h0 : γ 0 ≠ q) :
    ∃ α, IsLeast {α | ∃ σ : ℝ → X, IsGeodesicSegment σ (γ 0) q ∧ upperAngle γ σ = α} α ∧
      HasDerivWithinAt (fun t => dist (γ t) q) (-cos α) (Ici 0) 0 := by
  have := properSpace_of_completeSpace (X := X)
  have := isGeodesicSpace_of_properSpace (X := X)
  obtain ⟨α, hα⟩ := exists_isLeast_shortestAngles hκ (hγ.hasDirection ha) isClosed_singleton
    (singleton_nonempty q) h0
  refine ⟨α, by rwa [← shortestAngles_singleton], ?_⟩
  have := hγ.hasDerivWithinAt_infDist ha hκ isClosed_singleton (singleton_nonempty q) h0
  rw [hα.csInf_eq] at this
  simpa only [infDist_singleton] using this

end TopComb.MetricAngles

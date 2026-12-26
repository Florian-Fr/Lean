module

public import TopComb.MetricAngles.Overview

/-!
# Chapter 4, Section 5: the first variation formula

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 122–126: 4.5.1, 4.5.3, 4.5.4,
4.5.6–4.5.11.

The curvature bound is given by `CurvatureLE κ X ∨ CurvatureGE κ X` for an arbitrary real number
`κ`; the book has `κ = 0`. A shortest path from `x` to `y` is a geodesic segment on `[0, 1]`
(`TauCeti.IsGeodesicSegment`) or a curve `γ` with `IsShortestOn γ (Icc 0 a)`. The angles are written
as upper angles; under a curvature bound these are the angles of shortest paths
(`angle_exists_of_curvature_bound`). The paths converge pointwise along an arbitrary filter, for
example along a sequence `tᵢ → 0`. The set of the angles between `γ` and the shortest paths from
`γ 0` to a nearest point of `A` is `shortestAngles γ A`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricAngles
open scoped Topology

namespace MetricGeometry

/-- **Exercise 4.5.1** (p. 122): the derivative of the distance from a point `p` along a curve `γ`
with unit speed in a Euclidean space is `-cos ∠(p - γ t, γ' t)`. -/
theorem exercise_4_5_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {γ : ℝ → V} {p v :
    V}
    {S : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v S t) (hv : ‖v‖ = 1) (hp : γ t ≠ p) :
    HasDerivWithinAt (fun t => dist p (γ t)) (-cos (InnerProductGeometry.angle (p - γ t) v)) S t :=
      by
  have h := hasDerivWithinAt_dist_of_inner hγ hp
  rw [hv, one_mul, InnerProductGeometry.angle_comm] at h
  simpa only [dist_comm p] using h

section General

variable {X : Type*} [PseudoMetricSpace X] {γ σ : ℝ → X} {a b : ℝ}

/-- **Remark 4.5.3** (p. 122): `l t ≤ l 0 - t cos α + o(t)` for the distance `l t = d(γ t, p)` along
a shortest path `γ`, where `α` is the angle at `γ 0` between `γ` and a shortest path `σ` to `p`.
There is no assumption on the curvature, and `α` is the upper angle. -/
theorem remark_4_5_3 (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hσ : IsShortestOn σ (Icc 0 b)) (h0 : γ 0 = σ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (γ t) (σ b) ≤ dist (γ 0) (σ b) - t * cos (upperAngle γ σ) + ε * t := by
  filter_upwards [eventually_dist_le_sub_dist_mul_cos hb (hγ.hasDirection ha).tendsto hσ h0 hε,
    Ioo_mem_nhdsGT ha] with t h ht
  rw [hγ.dist_zero ⟨ht.1.le, ht.2.le⟩] at h
  rw [h0, hσ.dist_zero ⟨hb.le, le_rfl⟩]
  linarith

/-- **Remark 4.5.4** (p. 122): the upper right derivative of the distance from `p` along a shortest
path `γ` is at most `-cos α_min`, where `α_min` is the infimum of the upper angles between `γ` and
the shortest paths from `γ 0` to `p`. There is no assumption on the curvature. -/
theorem remark_4_5_4 (ha : 0 < a) (hγ : IsShortestOn γ (Icc 0 a)) {p : X} (hp : 0 < dist (γ 0) p)
    (h : ∃ σ : ℝ → X, σ 0 = γ 0 ∧ σ (dist (γ 0) p) = p ∧ IsShortestOn σ (Icc 0 (dist (γ 0) p))) :
    limsup (fun t => (dist (γ t) p - dist (γ 0) p) / t) (𝓝[>] 0) ≤
      -cos (sInf {α | ∃ σ : ℝ → X, σ 0 = γ 0 ∧ σ (dist (γ 0) p) = p ∧
        IsShortestOn σ (Icc 0 (dist (γ 0) p)) ∧ upperAngle γ σ = α}) := by
  have hv : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    rw [hγ.dist_zero ⟨ht.1.le, ht.2.le⟩, div_self ht.1.ne']
  have := limsup_dist_div_le_infAngle hp (hγ.hasDirection ha).tendsto hv h
  rwa [one_mul] at this

end General

variable {X : Type*} [MetricSpace X] {κ : ℝ} {γ γ₁ γ₂ : ℝ → X} {a : ℝ} {ι : Type*} {l : Filter ι}
  {t : ι → ℝ} {σ : ι → ℝ → X} {σ₀ : ℝ → X} {p : X}

private theorem tendsto_speed (ha : 0 < a) (hγ : IsShortestOn γ (Icc 0 a)) :
    Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with t ht
  rw [hγ.dist_zero ⟨ht.1.le, ht.2.le⟩, div_self ht.1.ne']

/-- **Theorem 4.5.6** (p. 123), the first variation theorem, for curvature at most `κ` or at least
`κ`: if shortest paths `σᵢ` from `γ (tᵢ)` to `p` converge to `σ₀` for `tᵢ → 0`, then the difference
quotients `(l (tᵢ) - l 0) / tᵢ` of the distance `l` from `p` converge to `-cos α`, where `α` is the
angle between `γ` and `σ₀`. -/
theorem theorem_4_5_6 (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (ha : 0 < a)
    (hγ : IsShortestOn γ (Icc 0 a)) (hp : γ 0 ≠ p) (ht : Tendsto t l (𝓝[>] 0))
    (hσ : ∀ᶠ i in l, IsGeodesicSegment (σ i) (γ (t i)) p)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σ i s) l (𝓝 (σ₀ s))) :
    Tendsto (fun i => (dist (γ (t i)) p - dist (γ 0) p) / t i) l (𝓝 (-cos (upperAngle γ σ₀))) := by
  have h := hγ.hasDirection ha
  simpa only [one_mul] using
    tendsto_dist_div hκ h.hasAngle_self h.tendsto (tendsto_speed ha hγ) hp ht hσ hlim

/-- **Exercise 4.5.9** (p. 126): Theorem 4.5.6 for a curve `γ` that has a direction at `γ 0`. The
difference quotients are taken with respect to the distance `d(γ 0, γ (tᵢ))`, which is the parameter
of a shortest path; the curve need not have a speed at `0`. -/
theorem exercise_4_5_9 (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasDirection γ) (hp : γ 0 ≠ p)
    (ht : Tendsto t l (𝓝[>] 0)) (hσ : ∀ᶠ i in l, IsGeodesicSegment (σ i) (γ (t i)) p)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σ i s) l (𝓝 (σ₀ s))) :
    Tendsto (fun i => (dist (γ (t i)) p - dist (γ 0) p) / dist (γ 0) (γ (t i))) l
      (𝓝 (-cos (upperAngle γ σ₀))) := hγ.tendsto_dist_div_dist hκ hp ht hσ hlim

/-- **Exercise 4.5.9** (p. 126) for a curve with the speed `v` at `0`, that is,
`d(γ 0, γ t) / t → v`: the difference quotients converge to `-v cos α`. For a curve with unit speed
at `0` this is formula (4.2). -/
theorem exercise_4_5_9_speed (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {v : ℝ} (hγ : HasDirection γ)
    (hv : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 v)) (hp : γ 0 ≠ p)
    (ht : Tendsto t l (𝓝[>] 0)) (hσ : ∀ᶠ i in l, IsGeodesicSegment (σ i) (γ (t i)) p)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σ i s) l (𝓝 (σ₀ s))) :
    Tendsto (fun i => (dist (γ (t i)) p - dist (γ 0) p) / t i) l
      (𝓝 (-(v * cos (upperAngle γ σ₀)))) :=
  tendsto_dist_div hκ hγ.hasAngle_self hγ.tendsto hv hp ht hσ hlim

/-- **Exercise 4.5.10** (p. 126): Theorem 4.5.6 for two moving end points. The curves `γ₁`, `γ₂`
have directions and the speeds `v₁`, `v₂` at `0`, for example geodesics with constant speed. If
shortest paths `σᵢ` from `γ₁ (tᵢ)` to `γ₂ (tᵢ)` converge to `σ₀`, then the difference quotients of
`l t = d(γ₁ t, γ₂ t)` converge to `-v₁ cos α₁ - v₂ cos α₂`, where `α₁` is the angle at `γ₁ 0`
between `γ₁` and `σ₀`, and `α₂` is the angle at `γ₂ 0` between `γ₂` and `σ₀` with the opposite
orientation. -/
theorem exercise_4_5_10 (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {v₁ v₂ : ℝ} (h₁ : HasDirection γ₁)
    (hv₁ : Tendsto (fun t => dist (γ₁ 0) (γ₁ t) / t) (𝓝[>] 0) (𝓝 v₁)) (h₂ : HasDirection γ₂)
    (hv₂ : Tendsto (fun t => dist (γ₂ 0) (γ₂ t) / t) (𝓝[>] 0) (𝓝 v₂)) (hne : γ₁ 0 ≠ γ₂ 0)
    (ht : Tendsto t l (𝓝[>] 0)) (hσ : ∀ᶠ i in l, IsGeodesicSegment (σ i) (γ₁ (t i)) (γ₂ (t i)))
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σ i s) l (𝓝 (σ₀ s))) :
    Tendsto (fun i => (dist (γ₁ (t i)) (γ₂ (t i)) - dist (γ₁ 0) (γ₂ 0)) / t i) l
      (𝓝 (-(v₁ * cos (upperAngle γ₁ σ₀)) - v₂ * cos (upperAngle γ₂ fun s => σ₀ (1 - s)))) :=
  tendsto_dist_dist_div hκ h₁.hasAngle_self h₁.tendsto hv₁ h₂.hasAngle_self h₂.tendsto hv₂ hne ht hσ
    hlim

/-- **Remark 4.5.8** (p. 126): a limit `σ₀` of shortest paths from `γ (tᵢ)` to `p`, `tᵢ → 0`, forms
the smallest angle with `γ` among all shortest paths from `γ 0` to `p`. -/
theorem remark_4_5_8 [l.NeBot] (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasDirection γ)
    (hp : γ 0 ≠ p) (ht : Tendsto t l (𝓝[>] 0))
    (hσ : ∀ᶠ i in l, IsGeodesicSegment (σ i) (γ (t i)) p)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σ i s) l (𝓝 (σ₀ s))) :
    IsLeast {α | ∃ τ : ℝ → X, IsGeodesicSegment τ (γ 0) p ∧ upperAngle γ τ = α}
      (upperAngle γ σ₀) := by
  rw [← shortestAngles_singleton]
  exact isLeast_upperAngle_of_tendsto hκ hγ (q := fun _ => p) isClosed_singleton
    (by rw [Metric.infDist_singleton]; exact dist_pos.2 hp) ht hσ
    (.of_forall fun i => ⟨rfl, Metric.infDist_singleton.symm⟩) hlim

section Proper

variable [IsLengthSpace X] [LocallyCompactSpace X] [CompleteSpace X]

/-- **Corollary 4.5.7** (p. 125): in a complete locally compact length space of curvature at most
`κ` or at least `κ`, the distance from `p` along a shortest path `γ` with `γ 0 ≠ p` has the right
derivative `-cos α` at `0`, where `α` is the smallest angle between `γ` and a shortest path from
`γ 0` to `p`. -/
theorem corollary_4_5_7 (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (ha : 0 < a)
    (hγ : IsShortestOn γ (Icc 0 a)) (hp : γ 0 ≠ p) :
    ∃ α, IsLeast {α | ∃ σ : ℝ → X, IsGeodesicSegment σ (γ 0) p ∧ upperAngle γ σ = α} α ∧
      HasDerivWithinAt (fun t => dist (γ t) p) (-cos α) (Ici 0) 0 :=
  hγ.exists_hasDerivWithinAt_dist ha hκ hp

/-- **Exercise 4.5.11** (p. 126): in a complete locally compact length space of curvature at most
`κ` or at least `κ`, the distance from a nonempty closed set `A` along a shortest path `γ` with
`γ 0 ∉ A` has the right derivative `-cos α` at `0`, where `α` is the smallest angle between `γ` and
a shortest path from `γ 0` to a nearest point of `A`. -/
theorem exercise_4_5_11 (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (ha : 0 < a)
    (hγ : IsShortestOn γ (Icc 0 a)) {A : Set X} (hA : IsClosed A) (hA' : A.Nonempty) (h0 : γ 0 ∉ A)
      :
    ∃ α, IsLeast {α | ∃ q ∈ A, dist (γ 0) q = Metric.infDist (γ 0) A ∧ ∃ σ : ℝ → X,
        IsGeodesicSegment σ (γ 0) q ∧ upperAngle γ σ = α} α ∧
      HasDerivWithinAt (fun t => Metric.infDist (γ t) A) (-cos α) (Ici 0) 0 := by
  have := properSpace_of_completeSpace (X := X)
  have := isGeodesicSpace_of_completeSpace (X := X)
  obtain ⟨α, hα⟩ := exists_isLeast_shortestAngles hκ (hγ.hasDirection ha) hA hA' h0
  refine ⟨α, hα, ?_⟩
  rw [← hα.csInf_eq]
  exact hγ.hasDerivWithinAt_infDist ha hκ hA hA' h0

end Proper

end MetricGeometry

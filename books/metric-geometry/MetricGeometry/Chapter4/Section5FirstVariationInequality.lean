module

public import MetricGeometry.Chapter4.Section5FirstVariation

/-!
# Chapter 4, Section 5: the inequality for the first variation

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 122–127: 4.5.2, 4.5.5, 4.5.12.

`γ` is a shortest path parametrized by arc length, `l t = d(p, γ t)` is the distance from a point
`p`, and `σ` is a shortest path from `γ 0` to `p`, also parametrized by arc length.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricAngles
open scoped Topology EuclideanGeometry

namespace MetricGeometry

/-- **Proposition 4.5.2** (p. 122): if the angle `α` between the shortest path `γ` and a shortest
path `σ` from `γ 0` to `p` exists, then the upper limit of `(l t - l 0) / t` for `t → +0` is at most
`-cos α`. There is no assumption on the curvature. -/
theorem proposition_4_5_2 {X : Type*} [PseudoMetricSpace X] {γ σ : ℝ → X} {a b α : ℝ} {p : X}
    (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a)) (hσ : IsShortestOn σ (Icc 0 b))
    (h0 : γ 0 = σ 0) (hp : σ b = p) (hα : HasAngle γ σ α) :
    limsup (fun t => (dist p (γ t) - dist p (γ 0)) / t) (𝓝[>] 0) ≤ -cos α := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hbd : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      fun t => (dist p (γ t) - dist p (γ 0)) / t := by
    refine IsBoundedUnder.isCoboundedUnder_le ⟨-1, ?_⟩
    rw [eventually_map]
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    rw [le_div_iff₀ ht.1]
    linarith [dist_triangle p (γ t) (γ 0), dist_comm (γ t) (γ 0), hγ.dist_zero ⟨ht.1.le, ht.2.le⟩]
  refine le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hbd ?_
  filter_upwards [remark_4_5_3 ha hb hγ hσ h0 hε, hpos] with t h ht
  rw [hα.upperAngle_eq, hp, dist_comm, dist_comm (γ 0)] at h
  rw [div_le_iff₀ ht]
  linarith

/-- **Lemma 4.5.5** (p. 122): for a triangle `abc` in the plane with the angle `α` at `a` and
`t = |ac|` the number `cos α` differs from `(|ab| - |bc|) / t` by at most `t / |ab|`. -/
theorem lemma_4_5_5 {a b c : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ a) (hc : c ≠ a) :
    |cos (∠ b a c) - (dist a b - dist b c) / dist a c| ≤ dist a c / dist a b := by
  have h := EuclideanGeometry.law_cos b a c
  have hy := dist_pos.2 hb.symm
  have ht := dist_pos.2 hc.symm
  have h1 := dist_triangle a b c
  have h2 := dist_triangle_right a b c
  have h3 := dist_triangle b a c
  rw [dist_comm b a, dist_comm c a] at h
  rw [dist_comm b a] at h3
  set y := dist a b
  set z := dist b c
  set t := dist a c
  have e : cos (∠ b a c) - (y - z) / t = (t ^ 2 - (y - z) ^ 2) / (2 * t * y) := by
    field_simp
    linear_combination h
  have h4 : (y - z) ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [e, abs_of_nonneg (div_nonneg (sub_nonneg.2 h4) (by positivity)),
    div_le_div_iff₀ (by positivity) hy]
  nlinarith [mul_pos ht hy, sq_nonneg (y - z), mul_pos (mul_pos ht ht) hy]

/-- **Remark 4.5.12** (p. 127): the first variation theorem 4.5.6 holds in spaces of curvature at
most `κ` or at least `κ` for every real number `κ`. If shortest paths `σᵢ` from `γ (tᵢ)` to `p`
converge to `σ₀` for `tᵢ → 0`, then the angle `α` between `γ` and `σ₀` exists, and
`(l (tᵢ) - l 0) / tᵢ` converges to `-cos α`. The paths `σᵢ`, `σ₀` are parametrized on `[0, 1]`. -/
theorem remark_4_5_12 {X : Type*} [MetricSpace X] {κ : ℝ} (hκ : CurvatureLE κ X ∨ CurvatureGE κ X)
    {γ σ₀ : ℝ → X} {a : ℝ} (ha : 0 < a) (hγ : IsShortestOn γ (Icc 0 a)) {p : X} (hp : γ 0 ≠ p)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) {σ : ℕ → ℝ → X}
    (hσ : ∀ i, IsGeodesicSegment (σ i) (γ (t i)) p) (h₀ : IsGeodesicSegment σ₀ (γ 0) p)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σ i s) atTop (𝓝 (σ₀ s))) :
    ∃ α, HasAngle γ (fun s => σ₀ (s / dist (γ 0) p)) α ∧
      Tendsto (fun i => (dist p (γ (t i)) - dist p (γ 0)) / t i) atTop (𝓝 (-cos α)) := by
  have hd := dist_pos.2 hp
  obtain ⟨α, hα⟩ : ∃ α, HasAngle γ (fun s => σ₀ (s / dist (γ 0) p)) α := by
    have h0 : γ 0 = σ₀ (0 / dist (γ 0) p) := by rw [zero_div, h₀.source]
    rcases hκ with h | h
    · exact CurvatureLE.exists_hasAngle (κ := κ) ha hd hγ h₀.isShortestOn h0
    · exact CurvatureGE.exists_hasAngle (κ := κ) ha hd hγ h₀.isShortestOn h0
  refine ⟨α, hα, ?_⟩
  have h := theorem_4_5_6 hκ ha hγ hp ht (.of_forall hσ) hlim
  rw [← upperAngle_segment_div_dist hd, hα.upperAngle_eq] at h
  simpa only [dist_comm _ p] using h

end MetricGeometry

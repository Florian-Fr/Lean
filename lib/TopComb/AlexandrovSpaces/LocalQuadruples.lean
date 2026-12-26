module

public import TopComb.LengthSpaces.AngleBounds
public import TopComb.LengthSpaces.Midpoints
public import TopComb.LengthStructures.FiniteDistance

/-!
# The quadruple condition in length spaces

A *quadruple* consists of a point `p` and three points `a`, `b`, `c` different from `p`. The
quadruple condition with the bound `κ` says that the three comparison angles at `p` have sum at most
`2π`. It is a condition on the six distances and does not mention shortest paths.

* `QuadrupleOn κ U`: the quadruple condition for the points of the set `U`.
* `exists_ball_forall_isGeodesicSegment`: in a locally compact length space every point has a ball
  in which any two points are joined by a shortest path of the space.
* `CurvatureGE.exists_quadrupleOn_ball`: in a metric space of curvature at least `κ` the quadruple
  condition holds near every point.
* `curvatureGE_iff_quadrupleOn`: **a locally compact length space has curvature at least `κ` if and
  only if every point has a neighbourhood with the quadruple condition** (D. Burago, Y. Burago, S.
  Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.1.1). For geodesic spaces this is
  `TopComb.LengthSpaces.curvatureGE_iff_quadruple`.
* `add_add_le_two_pi_of_hasAngle`: the quadruple condition implies that the three angles between
  three shortest paths from a common point have sum at most `2π`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology NNReal ENNReal

namespace TopComb.AlexandrovSpaces

/-! ### The condition -/

section Def

variable {X : Type*} [PseudoMetricSpace X] {κ : ℝ} {U V : Set X}

/-- **The quadruple condition** on a set `U`: for `p`, `a`, `b`, `c` in `U` with `a`, `b`, `c`
different from `p`, such that the triangles `pab`, `pbc`, `pca` have perimeter less than `2π / √κ`,
the three comparison angles at `p` have sum at most `2π`. For `κ ≤ 0` there is no condition on the
perimeters. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, formula
(10.1).) -/
def QuadrupleOn (κ : ℝ) (U : Set X) : Prop :=
  ∀ p ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, 0 < dist p a → 0 < dist p b → 0 < dist p c →
    √κ * (dist p a + dist a b + dist b p) < 2 * π →
    √κ * (dist p b + dist b c + dist c p) < 2 * π →
    √κ * (dist p c + dist c a + dist a p) < 2 * π →
    compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
      compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π

theorem QuadrupleOn.mono (h : QuadrupleOn κ V) (hUV : U ⊆ V) : QuadrupleOn κ U :=
  fun p hp a ha b hb c hc => h p (hUV hp) a (hUV ha) b (hUV hb) c (hUV hc)

/-- A point between two points of a ball lies in the ball of twice the radius. -/
theorem mem_ball_of_between {x a b m : X} {r : ℝ} (ha : a ∈ ball x r) (hb : b ∈ ball x r)
    (hm : dist a m + dist m b = dist a b) : m ∈ ball x (2 * r) := by
  rw [mem_ball] at *
  linarith [dist_triangle_left m x a, dist_triangle m b x, dist_triangle_right a b x]

end Def

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-! ### Shortest paths in small balls -/

/-- In a length space two points are joined by a shortest path if a closed ball about one of them,
of a radius greater than their distance, is compact. -/
theorem exists_isGeodesicSegment_of_isCompact [IsLengthSpace X] {x y : X} {R : ℝ}
    (hR : dist x y < R) (hc : IsCompact (closedBall x R)) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y := by
  -- a limit of curves from `x` to `y` with Lipschitz constants close to `dist x y`
  have h1 (n : ℕ) : ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ min R (dist x y + 1 / (n + 1)) * |s - t| := by
    have hpos : dist x y < min R (dist x y + 1 / (n + 1)) :=
      lt_min hR (by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity])
    have h0 := dist_nonneg.trans_lt hpos
    obtain ⟨γ, hγ, hl⟩ := LengthStructures.exists_lipschitzOnWith (x := x) (y := y)
      (r := (min R (dist x y + 1 / (n + 1))).toNNReal) (by
        rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff h0).2 hpos)
    refine ⟨γ, hγ.source, hγ.target, fun s hs t ht => ?_⟩
    have := hl.dist_le_mul s hs t ht
    rwa [Real.coe_toNNReal _ h0.le, Real.dist_eq] at this
  choose γ g0 g1 hγ using h1
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim (t : ℝ) : ∃ z, t ∈ Icc (0 : ℝ) 1 → Tendsto (fun n => γ n t) 𝒰 (𝓝 z) := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨z, -, hz⟩ := hc.ultrafilter_le_nhds (𝒰.map fun n => γ n t) (by
        refine le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun n => ?_))
        rw [mem_preimage, mem_closedBall', ← g0 n]
        refine (hγ n 0 ⟨le_rfl, zero_le_one⟩ t ht).trans ?_
        rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
        have hR0 := dist_nonneg.trans_lt hR
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1).trans
          (mul_le_of_le_one_right hR0.le ht.2))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨x, fun h => absurd h ht⟩
  choose σ hσ using hlim
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨σ, isGeodesicSegment_of_dist_le_mul_abs
    (tendsto_nhds_unique (hσ 0 h0) (by simp only [g0]; exact tendsto_const_nhds))
    (tendsto_nhds_unique (hσ 1 h1) (by simp only [g1]; exact tendsto_const_nhds))
    fun s hs t ht => ?_⟩
  have h2 : Tendsto (fun n : ℕ => (dist x y + 1 / ((n : ℝ) + 1)) * |s - t|) 𝒰
      (𝓝 (dist x y * |s - t|)) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (dist x y)).mul_const
      |s - t|).mono_left h𝒰
  exact le_of_tendsto_of_tendsto' ((hσ s hs).dist (hσ t ht)) h2 fun n =>
    (hγ n s hs t ht).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

/-- **Local existence of shortest paths**: in a locally compact length space every point is the
centre of a ball in which any two points are joined by a shortest path of the space. -/
theorem exists_ball_forall_isGeodesicSegment [LocallyCompactSpace X] [IsLengthSpace X] (p : X) :
    ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r, ∃ γ : ℝ → X, IsGeodesicSegment γ x y := by
  obtain ⟨R, hR, hc⟩ := exists_isCompact_closedBall p
  refine ⟨R / 4, by positivity, fun x hx y hy => ?_⟩
  rw [mem_ball] at hx hy
  refine exists_isGeodesicSegment_of_isCompact (R := R / 2)
    (by linarith [dist_triangle_right x y p]) (hc.of_isClosed_subset isClosed_closedBall ?_)
  exact closedBall_subset_closedBall' (by linarith)

/-! ### From the curvature bound to quadruples -/

/-- The angles at a point `m` between `p` and `a`, towards three points `a`, `b`, `c`. -/
private theorem quadruple_between [CurvatureGE κ X] {x : X} {r : ℝ}
    (hW : IsCBBOn κ (ball x (2 * r)))
    (hper : ∀ u ∈ ball x (2 * r), ∀ v ∈ ball x (2 * r), ∀ w ∈ ball x (2 * r),
      √κ * (dist u v + dist v w + dist w u) < 2 * π)
    {p a b c m : X} (hp : p ∈ ball x r) (ha : a ∈ ball x r) (hb : b ∈ ball x r)
    (hc : c ∈ ball x r) (hm : m ∈ ball x r) (h : dist p m + dist m a = dist p a)
    (hpm : 0 < dist p m) (hma : 0 < dist m a) (hmb : 0 < dist m b) (hmc : 0 < dist m c) :
    compAngle κ (dist m a) (dist m b) (dist a b) + compAngle κ (dist m b) (dist m c) (dist b c) +
      compAngle κ (dist m c) (dist m a) (dist c a) ≤ 2 * π := by
  have hr : 0 < r := pos_of_mem_ball hm
  have hsub : ball x r ⊆ ball x (2 * r) := ball_subset_ball (by linarith)
  have hseg {u v : X} (hu : u ∈ ball x r) (hv : v ∈ ball x r) :
      ∃ γ : ℝ → X, IsGeodesicSegment γ u v := by
    refine hW.exists_isGeodesicSegment (hsub hu) (hsub hv) ?_
    have := hper u (hsub hu) v (hsub hv) u (hsub hu)
    rw [dist_self, dist_comm v u] at this
    linarith
  have hmap {σ : ℝ → X} {l : ℝ} (h0 : σ 0 ∈ ball x r) (h1 : σ l ∈ ball x r)
      (hσ : IsShortestOn σ (Icc 0 l)) : MapsTo σ (Icc 0 l) (ball x (2 * r)) := fun t ht => by
    have hl := ht.1.trans ht.2
    refine mem_ball_of_between h0 h1 ?_
    exact hσ.dist_add_dist_zero ht ⟨hl, le_rfl⟩ ht.2
  obtain ⟨γ₁, h₁⟩ := hseg hp hm
  obtain ⟨γ₂, h₂⟩ := hseg hm ha
  obtain ⟨γ₃, h₃⟩ := hseg hm hb
  obtain ⟨γ₄, h₄⟩ := hseg hm hc
  obtain ⟨σ, s1, s0, -, sa⟩ := exists_isShortestOn_through h₁ h₂ h
  obtain ⟨β, hβ, β0, βb, -⟩ := exists_isShortestOn h₃
  obtain ⟨δ, hδ, δ0, δc, -⟩ := exists_isShortestOn h₄
  have s2 : IsShortestOn σ (Icc 0 (dist m a)) := s1.mono (Icc_subset_Icc_left (by linarith))
  have s3 : IsShortestOn (fun t => σ (-t)) (Icc 0 (dist p m)) := fun u hu v hv => by
    rw [s1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have σW := hmap (by rwa [s0]) (by rwa [sa]) s2
  have βW := hmap (by rwa [β0]) (by rwa [βb]) hβ
  have δW := hmap (by rwa [δ0]) (by rwa [δc]) hδ
  have hP {u v : X} (hu : u ∈ ball x r) (hv : v ∈ ball x r) :
      √κ * (dist m u + dist u v + dist m v) < 2 * π := by
    rw [dist_comm m v]; exact hper m (hsub hm) u (hsub hu) v (hsub hv)
  have k1 := hW.compAngle_le_upperAngle hma hmb s2 hβ (s0.trans β0.symm) σW βW
    (by rw [sa, βb]; exact hP ha hb)
  have k2 := hW.compAngle_le_upperAngle hmb hmc hβ hδ (β0.trans δ0.symm) βW δW
    (by rw [βb, δc]; exact hP hb hc)
  have k3 := hW.compAngle_le_upperAngle hmc hma hδ s2 (δ0.trans s0.symm) δW σW
    (by rw [δc, sa]; exact hP hc ha)
  rw [sa, βb] at k1
  rw [βb, δc] at k2
  rw [δc, sa, upperAngle_comm] at k3
  have m1 := CurvatureGE.upperAngle_add_eq_pi (κ := κ) hpm hma hmb s1 hβ (s0.trans β0.symm)
  have m2 := CurvatureGE.upperAngle_add_eq_pi (κ := κ) hpm hma hmc s1 hδ (s0.trans δ0.symm)
  have m3 := upperAngle_le_add hmb hpm hmc hβ s3 hδ (by simp only [neg_zero, s0, β0])
    (by simp only [neg_zero, s0, δ0])
  rw [upperAngle_comm δ] at m2
  linarith

/-- **The quadruple condition near a point**: in a metric space of curvature at least `κ` every
point is the centre of a ball in which the quadruple condition holds. -/
theorem CurvatureGE.exists_quadrupleOn_ball [CurvatureGE κ X] (x : X) :
    ∃ r > 0, QuadrupleOn κ (ball x r) := by
  obtain ⟨r₁, hr₁, h₁⟩ := CurvatureGE.exists_ball (κ := κ) x
  obtain ⟨r₂, hr₂, h₂⟩ := exists_ball_perimeter_lt κ x
  set r := min r₁ r₂ / 4
  have hr : 0 < r := by positivity
  have hW : IsCBBOn κ (ball x (2 * (2 * r))) := h₁.mono (ball_subset_ball (by
    have := min_le_left r₁ r₂; simp only [r]; linarith))
  have hsub : ball x (2 * (2 * r)) ⊆ ball x r₂ := ball_subset_ball (by
    have := min_le_right r₁ r₂; simp only [r]; linarith)
  have hper : ∀ u ∈ ball x (2 * (2 * r)), ∀ v ∈ ball x (2 * (2 * r)), ∀ w ∈ ball x (2 * (2 * r)),
      √κ * (dist u v + dist v w + dist w u) < 2 * π := fun u hu v hv w hw =>
    h₂ u (hsub hu) v (hsub hv) w (hsub hw)
  have hsub2 : ball x r ⊆ ball x (2 * r) := ball_subset_ball (by linarith)
  refine ⟨r, hr, fun p hp a ha b hb c hc hpa hpb hpc hab hbc hca => ?_⟩
  have hsub4 : ball x r ⊆ ball x (2 * (2 * r)) := ball_subset_ball (by linarith)
  obtain ⟨γ, hγ⟩ := hW.exists_isGeodesicSegment (hsub4 hp) (hsub4 ha)
    ((isModelTriangle_dist hab).lt₂)
  obtain ⟨α, hα, α0, αa, -⟩ := exists_isShortestOn hγ
  -- the points `α s` for small `s > 0`
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (dist p a) := Ioo_mem_nhdsGT hpa
  have hlim : Tendsto α (𝓝[>] 0) (𝓝 p) := by
    have h1 := hα.isLocalGeodesicOn.continuousOn 0 ⟨le_rfl, hpa.le⟩
    rw [ContinuousWithinAt, α0] at h1
    refine h1.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT hpa]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hd (y : X) : Tendsto (fun s => dist (α s) y) (𝓝[>] 0) (𝓝 (dist p y)) :=
    hlim.dist tendsto_const_nhds
  have pa := (sn_pos hpa (isModelTriangle_dist hab).lt₂).ne'
  have pb := (sn_pos hpb (isModelTriangle_dist hbc).lt₂).ne'
  have pc := (sn_pos hpc (isModelTriangle_dist hca).lt₂).ne'
  refine le_of_tendsto (((tendsto_compAngle (hd a) (hd b) tendsto_const_nhds pa pb).add
    (tendsto_compAngle (hd b) (hd c) tendsto_const_nhds pb pc)).add
    (tendsto_compAngle (hd c) (hd a) tendsto_const_nhds pc pa)) ?_
  filter_upwards [hmem, (tendsto_order.1 (hd b)).1 0 hpb, (tendsto_order.1 (hd c)).1 0 hpc]
    with s hs hsb hsc
  have h1 := hα.dist_add_dist_zero (Ioo_subset_Icc_self hs) ⟨hpa.le, le_rfl⟩ hs.2.le
  have h2 := hα.dist_zero (Ioo_subset_Icc_self hs)
  rw [α0, αa] at h1
  rw [α0] at h2
  exact quadruple_between hW hper (hsub2 hp) (hsub2 ha) (hsub2 hb) (hsub2 hc)
    (mem_ball_of_between hp ha h1) h1 (by rw [h2]; exact hs.1) (by linarith [hs.2]) hsb hsc

/-! ### From quadruples to the curvature bound -/

/-- The quadruple condition on a ball of radius `2r` implies the comparison of triangles in the ball
of radius `r`, if points of this ball are joined by shortest paths. -/
theorem QuadrupleOn.isCBBOn_ball {x : X} {r : ℝ} (h : QuadrupleOn κ (ball x (2 * r)))
    (hseg : ∀ u ∈ ball x r, ∀ v ∈ ball x r, ∃ γ : ℝ → X, IsGeodesicSegment γ u v) :
    IsCBBOn κ (ball x r) := by
  refine isCBBOn_iff_le_pi.2 ⟨fun u hu v hv _ => hseg u hu v hv,
    fun u hu v hv z hz m hm hp hum hmv hzm => ?_⟩
  have hsub : ball x r ⊆ ball x (2 * r) := ball_subset_ball (by linarith [pos_of_mem_ball hu])
  have hd := isModelTriangle_dist hp
  have h1 := h m (mem_ball_of_between hu hv hm) u (hsub hu) v (hsub hv) z (hsub hz)
    (by rwa [dist_comm]) hmv (by rwa [dist_comm])
    (by
      rw [dist_comm m u, dist_comm v m, show dist u m + dist u v + dist m v = 2 * dist u v by
        linarith]
      linarith [hd.lt₂])
    (by
      refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
      linarith [dist_triangle_right z m u, dist_comm u m])
    (by
      refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
      linarith [dist_triangle m v z, dist_comm u m])
  have hdeg : IsModelTriangle κ (dist m u) (dist m v) (dist u v) := by
    rw [dist_comm m u]
    refine ⟨by linarith, by linarith, hm.ge, ?_⟩
    rw [hm, ← two_mul]
    linarith [hd.lt₂]
  rw [(compAngle_eq_pi_iff hdeg (by rwa [dist_comm]) hmv).2 (by rw [dist_comm m u, hm])] at h1
  rw [compAngle_comm _ (dist m v), dist_comm m z, dist_comm m u, dist_comm v z] at h1
  linarith

/-- If every point has a neighbourhood with the quadruple condition and a neighbourhood in which
points are joined by shortest paths, then the space has curvature at least `κ`. -/
theorem curvatureGE_of_quadrupleOn (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U)
    (hseg : ∀ p : X, ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      ∃ γ : ℝ → X, IsGeodesicSegment γ x y) :
    CurvatureGE κ X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hq⟩ := h x
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, hr, hs⟩ := hseg x
  refine ⟨ball x (min r (ε / 2)), ball_mem_nhds _ (by positivity), ?_⟩
  refine QuadrupleOn.isCBBOn_ball (hq.mono ((ball_subset_ball ?_).trans hεU)) fun u hu v hv =>
    hs u (ball_subset_ball (min_le_left _ _) hu) v (ball_subset_ball (min_le_left _ _) hv)
  linarith [min_le_right r (ε / 2)]

/-- **Curvature at least `κ` in terms of four points** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Proposition 10.1.1): a locally compact length space has curvature at
least `κ` if and only if every point has a neighbourhood in which the quadruple condition holds. -/
theorem curvatureGE_iff_quadrupleOn [LocallyCompactSpace X] [IsLengthSpace X] :
    CurvatureGE κ X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U :=
  ⟨fun _ x => let ⟨r, hr, h⟩ := CurvatureGE.exists_quadrupleOn_ball (κ := κ) x
    ⟨ball x r, ball_mem_nhds x hr, h⟩,
    fun h => curvatureGE_of_quadrupleOn h exists_ball_forall_isGeodesicSegment⟩

/-! ### Three shortest paths from a point -/

/-- **Three angles at a point.** The quadruple condition near `p` implies that the angles between
three shortest paths from `p` have sum at most `2π`. (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 10.1.3.) -/
theorem add_add_le_two_pi_of_hasAngle {γ₁ γ₂ γ₃ : ℝ → X} {l₁ l₂ l₃ θ₁₂ θ₂₃ θ₃₁ : ℝ} {U : Set X}
    (hU : U ∈ 𝓝 (γ₁ 0)) (hq : QuadrupleOn κ U) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃)
    (h₁ : IsShortestOn γ₁ (Icc 0 l₁)) (h₂ : IsShortestOn γ₂ (Icc 0 l₂))
    (h₃ : IsShortestOn γ₃ (Icc 0 l₃)) (h₁₂ : γ₁ 0 = γ₂ 0) (h₁₃ : γ₁ 0 = γ₃ 0)
    (H₁₂ : HasAngle γ₁ γ₂ θ₁₂) (H₂₃ : HasAngle γ₂ γ₃ θ₂₃) (H₃₁ : HasAngle γ₃ γ₁ θ₃₁) :
    θ₁₂ + θ₂₃ + θ₃₁ ≤ 2 * π := by
  have hdiag : Tendsto (fun s : ℝ => (s, s)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMk tendsto_id
  have T₁₂ := ((tendsto_compAngleAt_iff κ hl₁ hl₂ h₁ h₂ h₁₂).2 H₁₂).comp hdiag
  have T₂₃ := ((tendsto_compAngleAt_iff κ hl₂ hl₃ h₂ h₃ (h₁₂.symm.trans h₁₃)).2 H₂₃).comp hdiag
  have T₃₁ := ((tendsto_compAngleAt_iff κ hl₃ hl₁ h₃ h₁ h₁₃.symm).2 H₃₁).comp hdiag
  refine le_of_tendsto ((T₁₂.add T₂₃).add T₃₁) ?_
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r', hr', hper⟩ := exists_ball_perimeter_lt κ (γ₁ 0)
  have hρ : 0 < min (min l₁ (min l₂ l₃)) (min r r') := by positivity
  filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
  have hs' := hs.2
  simp only [lt_min_iff] at hs'
  obtain ⟨⟨s1, s2, s3⟩, sr, sr'⟩ := hs'
  have d1 := h₁.dist_zero ⟨hs.1.le, s1.le⟩
  have d2 := h₂.dist_zero ⟨hs.1.le, s2.le⟩
  have d3 := h₃.dist_zero ⟨hs.1.le, s3.le⟩
  rw [← h₁₂] at d2
  rw [← h₁₃] at d3
  have e {y : X} (hy : dist (γ₁ 0) y = s) : y ∈ ball (γ₁ 0) r ∧ y ∈ ball (γ₁ 0) r' := by
    rw [mem_ball', mem_ball', hy]; exact ⟨sr, sr'⟩
  have c := mem_ball_self (x := γ₁ 0) hr'
  have := hq _ (hrU (mem_ball_self hr)) _ (hrU (e d1).1) _ (hrU (e d2).1) _ (hrU (e d3).1)
    (by rw [d1]; exact hs.1) (by rw [d2]; exact hs.1) (by rw [d3]; exact hs.1)
    (hper _ c _ (e d1).2 _ (e d2).2) (hper _ c _ (e d2).2 _ (e d3).2)
    (hper _ c _ (e d3).2 _ (e d1).2)
  simpa only [Function.comp_apply, compAngleAt, ← h₁₂, ← h₁₃] using this

/-- **Three angles at a point** in a metric space of curvature at least `κ`: the angles between
three shortest paths from a common point have sum at most `2π`. (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 10.1.3.) -/
theorem CurvatureGE.upperAngle_add_add_le [CurvatureGE κ X] {γ₁ γ₂ γ₃ : ℝ → X} {l₁ l₂ l₃ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (h₁ : IsShortestOn γ₁ (Icc 0 l₁))
    (h₂ : IsShortestOn γ₂ (Icc 0 l₂)) (h₃ : IsShortestOn γ₃ (Icc 0 l₃)) (h₁₂ : γ₁ 0 = γ₂ 0)
    (h₁₃ : γ₁ 0 = γ₃ 0) :
    upperAngle γ₁ γ₂ + upperAngle γ₂ γ₃ + upperAngle γ₃ γ₁ ≤ 2 * π := by
  obtain ⟨r, hr, hq⟩ := CurvatureGE.exists_quadrupleOn_ball (κ := κ) (γ₁ 0)
  obtain ⟨θ₁₂, H₁₂⟩ := CurvatureGE.exists_hasAngle (κ := κ) hl₁ hl₂ h₁ h₂ h₁₂
  obtain ⟨θ₂₃, H₂₃⟩ := CurvatureGE.exists_hasAngle (κ := κ) hl₂ hl₃ h₂ h₃ (h₁₂.symm.trans h₁₃)
  obtain ⟨θ₃₁, H₃₁⟩ := CurvatureGE.exists_hasAngle (κ := κ) hl₃ hl₁ h₃ h₁ h₁₃.symm
  rw [H₁₂.upperAngle_eq, H₂₃.upperAngle_eq, H₃₁.upperAngle_eq]
  exact add_add_le_two_pi_of_hasAngle (ball_mem_nhds _ hr) hq hl₁ hl₂ hl₃ h₁ h₂ h₃ h₁₂ h₁₃ H₁₂ H₂₃
    H₃₁

end TopComb.AlexandrovSpaces

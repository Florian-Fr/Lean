module

public import TopComb.ModelSpaces.Products
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# Products have no negative upper and no positive lower curvature bound

The Euclidean product of two shortest paths is a flat rectangle. Therefore a Euclidean product
`X × Y` of two spaces that are not discrete does not have curvature at most `κ` for any `κ < 0`, and
it does not have curvature at least `κ` for any `κ > 0`.

* `not_curvatureLE_prod`, `not_curvatureGE_prod`: the statement for a pair of points that are not
  isolated.
* `preconnectedSpace_of_isLengthSpace`: length spaces are connected.
* `subsingleton_of_curvatureLE_prod`, `subsingleton_of_curvatureGE_prod`: if `X` and `Y` are
  connected, for example length spaces, then one of them has at most one point.

## Proof

In the rectangle take the isosceles right triangle with the legs `√2 t`. The midpoint of the
hypotenuse has the distance `t` from the opposite vertex, and the hypotenuse has the length `2 t`.
In the plane of curvature `κ` this distance `c` satisfies `cs t * cs c = cs (√2 t)`. For `κ ≠ 0` and
small `t > 0` one has `cs (√2 t) < (cs t) ^ 2` (`curvatureCosine_sqrt_two_mul_lt`), that is
`cs c < cs t`.
-/

public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.SplittingTheorem
open scoped Topology

namespace TopComb.ModelSpaces

variable {κ : ℝ}

/-- For `κ ≠ 0` the inequality `cs (√2 t) < (cs t) ^ 2` holds for `0 < t` and `2 √κ t ≤ π`. -/
theorem curvatureCosine_sqrt_two_mul_lt (hκ : κ ≠ 0) {t : ℝ} (ht : 0 < t) (h : √κ * (2 * t) ≤ π) :
    curvatureCosine κ (√2 * t) < curvatureCosine κ t ^ 2 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have h2' : √2 < 2 := by nlinarith [sqrt_nonneg 2]
  have hI {u : ℝ} (hu : u ∈ Ioo 0 t) : √κ * (2 * u) ≤ π :=
    (mul_le_mul_of_nonneg_left (by linarith [hu.2]) (sqrt_nonneg κ)).trans h
  have hl (a u : ℝ) : HasDerivAt (fun u : ℝ => a * u) a u := by
    simpa only [mul_one, id] using (hasDerivAt_id u).const_mul a
  -- The derivative of the difference.
  let H (u : ℝ) : ℝ := κ * (√2 * curvatureSine κ (√2 * u) - curvatureSine κ (2 * u))
  have hH (u : ℝ) : HasDerivAt H (4 * κ ^ 2 * (hav κ (2 * u) - hav κ (√2 * u))) u := by
    refine HasDerivAt.congr_deriv ((((hasDerivAt_curvatureSine κ (√2 * u)).comp u
      (hl √2 u)).const_mul √2).sub ((hasDerivAt_curvatureSine κ (2 * u)).comp u
      (hl 2 u)) |>.const_mul κ) ?_
    linear_combination κ * curvatureCosine κ (√2 * u) * h2 + 4 * κ * mul_hav κ (√2 * u) -
      4 * κ * mul_hav κ (2 * u)
  have hH0 {u : ℝ} (hu : u ∈ Ioo 0 t) : 0 < H u := by
    have hm : StrictMonoOn H (Icc 0 u) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 u)
        (fun v _ => (hH v).continuousAt.continuousWithinAt) fun v hv => ?_
      rw [interior_Icc] at hv
      rw [(hH v).deriv]
      have hv0 : 0 < v := hv.1
      have hv' := hI ⟨hv.1, hv.2.trans hu.2⟩
      have := hav_lt_hav (κ := κ) (mul_nonneg (sqrt_nonneg 2) hv0.le)
        (mul_lt_mul_of_pos_right h2' hv0) hv'
      have h3 : 0 < κ ^ 2 := by positivity
      nlinarith
    have := hm (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le) hu.1
    simpa [H] using this
  let G (u : ℝ) : ℝ := curvatureCosine κ u ^ 2 - curvatureCosine κ (√2 * u)
  have hG (u : ℝ) : HasDerivAt G (H u) u := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_curvatureCosine κ u).pow 2).sub
      ((hasDerivAt_curvatureCosine κ (√2 * u)).comp u (hl √2 u))) ?_
    have h3 := sn_add κ u u
    rw [← two_mul] at h3
    simp only [H, h3]
    norm_num
    ring
  have hm : StrictMonoOn G (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (fun v _ => (hG v).continuousAt.continuousWithinAt) fun v hv => ?_
    rw [interior_Icc] at hv
    rw [(hG v).deriv]
    exact hH0 hv
  have := hm (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht
  simpa [G] using this

/-- The isosceles right triangle with the legs `√2 t` in the plane of curvature `κ`: the distance
from the vertex to the midpoint of the side with the length `2 t`. -/
private theorem cs_cevianDist {t : ℝ} (ht : 0 < t) (h : √κ * (2 * t) < π)
    (hT : IsModelTriangle κ (√2 * t) (t + t) (√2 * t)) :
    curvatureCosine κ t * curvatureCosine κ (cevianDist κ (√2 * t) (√2 * t) t t) =
      curvatureCosine κ (√2 * t) := by
  have h1 := hT.stewart_cs ht.le ht.le
  have h2 : 0 < curvatureSine κ t := sn_pos ht
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt h)
  rw [sn_add] at h1
  refine mul_left_cancel₀ (mul_pos two_pos h2).ne' ?_
  linear_combination h1

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A small flat isosceles right triangle in a product. -/
private theorem exists_flat_triangle {p : WithLp 2 (X × Y)} [(𝓝[≠] p.fst).NeBot]
    [(𝓝[≠] p.snd).NeBot] {W : Set (WithLp 2 (X × Y))} (hW : W ∈ 𝓝 p)
    (hgeo : ∀ x ∈ W, ∀ y ∈ W, √κ * dist x y < π → ∃ γ : ℝ → _, IsGeodesicSegment γ x y) :
    ∃ t > 0, √κ * (4 * t) < π ∧ ∃ A ∈ W, ∃ B ∈ W, ∃ C ∈ W, ∃ m, dist A B = √2 * t ∧
      dist A C = √2 * t ∧ dist B m = t ∧ dist m C = t ∧ dist B C = t + t ∧ dist A m = t := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨δ, hδ, hδr, hδκ⟩ : ∃ δ > 0, δ ≤ r / 2 ∧ √κ * (4 * δ) < π := by
    refine ⟨min (r / 2) (π / (4 * (√κ + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (r / 2) (π / (4 * (√κ + 1))) ≤ π / (4 * (√κ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < min (r / 2) (π / (4 * (√κ + 1))) := by positivity
    linarith
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ Metric.ball p.fst δ, x ≠ p.fst :=
    Filter.nonempty_of_mem (inter_mem_nhdsWithin {p.fst}ᶜ (Metric.ball_mem_nhds p.fst hδ)) |>.imp
      fun x hx => ⟨hx.2, hx.1⟩
  obtain ⟨y, hy, hyp⟩ : ∃ y ∈ Metric.ball p.snd δ, y ≠ p.snd :=
    Filter.nonempty_of_mem (inter_mem_nhdsWithin {p.snd}ᶜ (Metric.ball_mem_nhds p.snd hδ)) |>.imp
      fun x hx => ⟨hx.2, hx.1⟩
  rw [Metric.mem_ball, dist_comm] at hx hy
  have hball {z : WithLp 2 (X × Y)} (h1 : dist p.fst z.fst < δ) (h2 : dist p.snd z.snd < δ) :
      z ∈ W := by
    refine hrW (Metric.mem_ball'.2 ?_)
    have := prod_dist_sq p z
    nlinarith [dist_nonneg (x := p.fst) (y := z.fst), dist_nonneg (x := p.snd) (y := z.snd),
      dist_nonneg (x := p) (y := z)]
  have hself : p ∈ W := hrW (Metric.mem_ball_self hr)
  have hsmall {s : ℝ} (hs : s < δ) : √κ * s < π :=
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt hδκ
  -- Shortest paths in the factors.
  obtain ⟨α, hα⟩ : ∃ α : ℝ → X, IsGeodesicSegment α p.fst x := by
    have hz : (WithLp.toLp 2 (x, p.snd) : WithLp 2 (X × Y)) ∈ W := hball hx (by simpa using hδ)
    have hd : dist p (WithLp.toLp 2 (x, p.snd)) = dist p.fst x := by simp [dist_prod_eq]
    obtain ⟨γ, hγ⟩ := hgeo p hself _ hz (by rw [hd]; exact hsmall hx)
    exact ⟨_, (isGeodesicSegment_prod_iff.1 hγ).1⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → Y, IsGeodesicSegment β p.snd y := by
    have hz : (WithLp.toLp 2 (p.fst, y) : WithLp 2 (X × Y)) ∈ W := hball (by simpa using hδ) hy
    have hd : dist p (WithLp.toLp 2 (p.fst, y)) = dist p.snd y := by simp [dist_prod_eq]
    obtain ⟨γ, hγ⟩ := hgeo p hself _ hz (by rw [hd]; exact hsmall hy)
    exact ⟨_, (isGeodesicSegment_prod_iff.1 hγ).2⟩
  have hα' := hα.isShortestOn
  have hβ' := hβ.isShortestOn
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → X, σ = fun t => α (t / dist p.fst x) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → Y, τ = fun t => β (t / dist p.snd y) := ⟨_, rfl⟩
  rw [← hσ] at hα'
  rw [← hτ] at hβ'
  have hσ0 : σ 0 = p.fst := by rw [hσ]; simpa using hα.source
  have hτ0 : τ 0 = p.snd := by rw [hτ]; simpa using hβ.source
  obtain ⟨h, h0, hh1, hh2⟩ : ∃ h > 0, h ≤ dist p.fst x ∧ h ≤ dist p.snd y :=
    ⟨min (dist p.fst x) (dist p.snd y), lt_min (dist_pos.2 hxp.symm) (dist_pos.2 hyp.symm),
      min_le_left _ _, min_le_right _ _⟩
  have dσ {u v : ℝ} (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h) : dist (σ u) (σ v) = |u - v| :=
    hα' u ⟨hu.1, hu.2.trans hh1⟩ v ⟨hv.1, hv.2.trans hh1⟩
  have dτ {u v : ℝ} (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h) : dist (τ u) (τ v) = |u - v| :=
    hβ' u ⟨hu.1, hu.2.trans hh2⟩ v ⟨hv.1, hv.2.trans hh2⟩
  let F (u v : ℝ) : WithLp 2 (X × Y) := WithLp.toLp 2 (σ u, τ v)
  have hF {u v u' v' : ℝ} (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h) (hu' : u' ∈ Icc 0 h)
      (hv' : v' ∈ Icc 0 h) : dist (F u v) (F u' v') = √((u - u') ^ 2 + (v - v') ^ 2) := by
    rw [dist_prod_eq]
    change √(dist (σ u) (σ u') ^ 2 + dist (τ v) (τ v') ^ 2) = _
    rw [dσ hu hu', dτ hv hv', sq_abs, sq_abs]
  have hFW {u v : ℝ} (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h) : F u v ∈ W := by
    refine hball ?_ ?_
    · change dist p.fst (σ u) < δ
      rw [← hσ0, dσ ⟨le_rfl, h0.le⟩ hu, zero_sub, abs_neg, abs_of_nonneg hu.1]
      linarith [hu.2]
    · change dist p.snd (τ v) < δ
      rw [← hτ0, dτ ⟨le_rfl, h0.le⟩ hv, zero_sub, abs_neg, abs_of_nonneg hv.1]
      linarith [hv.2]
  have i0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, h0.le⟩
  have i1 : h ∈ Icc 0 h := ⟨h0.le, le_rfl⟩
  have i2 : h / 2 ∈ Icc 0 h := ⟨by linarith, by linarith⟩
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have hs0 : 0 < √2 := by positivity
  obtain ⟨t, ht0, rfl⟩ : ∃ t > 0, h = √2 * t := ⟨h / √2, by positivity, by field_simp⟩
  have ht : t ≤ √2 * t := by
    have : 1 ≤ √2 := by nlinarith
    nlinarith
  refine ⟨t, ht0, ?_, F 0 0, hFW i0 i0, F (√2 * t) 0, hFW i1 i0, F 0 (√2 * t), hFW i0 i1,
    F (√2 * t / 2) (√2 * t / 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt hδκ
  · rw [hF i0 i0 i1 i0, sqrt_eq_iff_mul_self_eq_of_pos h0]; ring
  · rw [hF i0 i0 i0 i1, sqrt_eq_iff_mul_self_eq_of_pos h0]; ring
  · rw [hF i1 i0 i2 i2, sqrt_eq_iff_mul_self_eq_of_pos ht0]
    linear_combination (-t ^ 2 / 2) * h2
  · rw [hF i2 i2 i0 i1, sqrt_eq_iff_mul_self_eq_of_pos ht0]
    linear_combination (-t ^ 2 / 2) * h2
  · rw [hF i1 i0 i0 i1, sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
    linear_combination (-2 * t ^ 2) * h2
  · rw [hF i0 i0 i2 i2, sqrt_eq_iff_mul_self_eq_of_pos ht0]
    linear_combination (-t ^ 2 / 2) * h2

/-- **A Euclidean product does not have a negative upper curvature bound** near a pair of points
that are not isolated. -/
theorem not_curvatureLE_prod (hκ : κ < 0) (p : WithLp 2 (X × Y)) [(𝓝[≠] p.fst).NeBot]
    [(𝓝[≠] p.snd).NeBot] : ¬CurvatureLE κ (WithLp 2 (X × Y)) := by
  intro h
  obtain ⟨W, hW, hc⟩ := h.exists_isCATOn p
  obtain ⟨t, ht, htκ, A, hA, B, hB, C, hC, m, hAB, hAC, hBm, hmC, hBC, hAm⟩ :=
    exists_flat_triangle hW fun x hx y hy => hc.exists_isGeodesicSegment hx hy
  have h0 : √κ = 0 := sqrt_eq_zero_of_nonpos hκ.le
  have hp : √κ * (dist B C + dist C A + dist A B) < 2 * π := by
    rw [h0, zero_mul]; positivity
  have h1 := hc.dist_le hB hC hA (by rw [hBm, hmC, hBC]) hp
  have hT := isModelTriangle_dist hp
  rw [hAB, hAC, hBC] at hT
  rw [hAB, hAC, hBm, hmC, hAm] at h1
  have h2 := cs_cevianDist ht (by rw [h0, zero_mul]; positivity) hT
  have h3 := curvatureCosine_sqrt_two_mul_lt hκ.ne ht (by rw [h0, zero_mul]; positivity)
  have h4 := hav_le_hav ht.le h1 (sqrt_mul_cevianDist_le κ _ _ _ _)
  have h5 := mul_hav κ t
  have h6 := mul_hav κ (cevianDist κ (√2 * t) (√2 * t) t t)
  have h7 : 0 < curvatureCosine κ t :=
    curvatureCosine_pos ht.le fun h => absurd h hκ.not_gt
  have h8 := mul_le_mul_of_nonpos_left h4 hκ.le
  rw [h5, h6] at h8
  have h9 := mul_le_mul_of_nonneg_left (show curvatureCosine κ t ≤
    curvatureCosine κ (cevianDist κ (√2 * t) (√2 * t) t t) by linarith) h7.le
  linarith [sq (curvatureCosine κ t)]

/-- **A Euclidean product does not have a positive lower curvature bound** near a pair of points
that are not isolated. -/
theorem not_curvatureGE_prod (hκ : 0 < κ) (p : WithLp 2 (X × Y)) [(𝓝[≠] p.fst).NeBot]
    [(𝓝[≠] p.snd).NeBot] : ¬CurvatureGE κ (WithLp 2 (X × Y)) := by
  intro h
  obtain ⟨W, hW, hc⟩ := h.exists_isCBBOn p
  obtain ⟨t, ht, htκ, A, hA, B, hB, C, hC, m, hAB, hAC, hBm, hmC, hBC, hAm⟩ :=
    exists_flat_triangle hW fun x hx y hy => hc.exists_isGeodesicSegment hx hy
  have h2' : √2 ≤ 2 := by nlinarith [mul_self_sqrt (zero_le_two (α := ℝ)), sqrt_nonneg 2]
  have hp : √κ * (dist B C + dist C A + dist A B) < 2 * π := by
    rw [hBC, dist_comm C, hAC, hAB]
    have : √κ * (t + t + √2 * t + √2 * t) ≤ √κ * (2 * (4 * t)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sqrt_nonneg κ)
    linarith
  have h1 := hc.le_dist hB hC hA (by rw [hBm, hmC, hBC]) hp
  have hT := isModelTriangle_dist hp
  rw [hAB, hAC, hBC] at hT
  rw [hAB, hAC, hBm, hmC, hAm] at h1
  have hs : √κ * (2 * t) < π :=
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt htκ
  have hs' : √κ * t ≤ π :=
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans hs.le
  have h2 := cs_cevianDist ht hs hT
  have h3 := curvatureCosine_sqrt_two_mul_lt hκ.ne' ht hs.le
  have h4 := hav_le_hav (cevianDist_nonneg κ _ _ _ _) h1 hs'
  have h5 := mul_hav κ t
  have h6 := mul_hav κ (cevianDist κ (√2 * t) (√2 * t) t t)
  have h7 : 0 < curvatureCosine κ t := curvatureCosine_pos ht.le fun h => by
    rw [lt_div_iff₀ (mul_pos two_pos (sqrt_pos.2 h))]; linarith
  have h8 := mul_le_mul_of_nonneg_left h4 hκ.le
  rw [h5, h6] at h8
  have h9 := mul_le_mul_of_nonneg_left (show curvatureCosine κ t ≤
    curvatureCosine κ (cevianDist κ (√2 * t) (√2 * t) t t) by linarith) h7.le
  linarith [sq (curvatureCosine κ t)]

/-- A length space with finite distances is connected. With this theorem the next two statements
apply to length spaces. -/
theorem preconnectedSpace_of_isLengthSpace (X : Type*) [MetricSpace X]
    [IsLengthSpace X] : PreconnectedSpace X := by
  rcases isEmpty_or_nonempty X with h | h
  · infer_instance
  · have : PathConnectedSpace X :=
      ⟨h, fun x y => LengthStructures.joined_of_edist_ne_top (edist_ne_top x y)⟩
    infer_instance

/-- **If a Euclidean product of connected spaces has curvature at most `κ < 0`**, then one of the
factors has at most one point. -/
theorem subsingleton_of_curvatureLE_prod [PreconnectedSpace X] [PreconnectedSpace Y] (hκ : κ < 0)
    [h : CurvatureLE κ (WithLp 2 (X × Y))] : Subsingleton X ∨ Subsingleton Y := by
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := hn
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  have : ConnectedSpace Y := { toNonempty := ⟨y⟩ }
  have : (𝓝[≠] (WithLp.toLp 2 (x, y) : WithLp 2 (X × Y)).fst).NeBot :=
    inferInstanceAs (𝓝[≠] x).NeBot
  have : (𝓝[≠] (WithLp.toLp 2 (x, y) : WithLp 2 (X × Y)).snd).NeBot :=
    inferInstanceAs (𝓝[≠] y).NeBot
  exact not_curvatureLE_prod hκ (WithLp.toLp 2 (x, y)) h

/-- **If a Euclidean product of connected spaces has curvature at least `κ > 0`**, then one of the
factors has at most one point. -/
theorem subsingleton_of_curvatureGE_prod [PreconnectedSpace X] [PreconnectedSpace Y] (hκ : 0 < κ)
    [h : CurvatureGE κ (WithLp 2 (X × Y))] : Subsingleton X ∨ Subsingleton Y := by
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := hn
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  have : ConnectedSpace Y := { toNonempty := ⟨y⟩ }
  have : (𝓝[≠] (WithLp.toLp 2 (x, y) : WithLp 2 (X × Y)).fst).NeBot :=
    inferInstanceAs (𝓝[≠] x).NeBot
  have : (𝓝[≠] (WithLp.toLp 2 (x, y) : WithLp 2 (X × Y)).snd).NeBot :=
    inferInstanceAs (𝓝[≠] y).NeBot
  exact not_curvatureGE_prod hκ (WithLp.toLp 2 (x, y)) h

end TopComb.ModelSpaces

module

public import TopComb.HadamardSpaces.Rays
public import TopComb.IdealBoundary.BusemannFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TopComb.LengthSpaces.Midpoints

/-!
# Busemann functions in spaces of nonpositive curvature

Let `X` be a CAT(0) space.

* `isGeodConvexFun_busemann`: Busemann functions are convex along geodesics, so horoballs are convex
  (`isGeodConvex_horoball`).
* `busemann_asymptotic_ray`: along a ray that is asymptotic to `γ` the Busemann function of `γ`
  decreases with speed `1`.
* `busemann_eq_add_of_atBoundedDist`: **the Busemann functions of asymptotic rays differ by a
  constant**. The space need not be complete.
* `atBoundedDist_iff_exists_busemann_eq_add`: if `X` is complete, the converse holds as well. So the
  points of the ideal boundary correspond to the classes of Busemann functions of rays up to
  constants.
* `infDist_horoball`: if `X` is complete, the distance of a point `p` from a horoball that does not
  contain it is the difference of the values of the Busemann function. In particular the horospheres
  of a ray are equidistant.
* `closure_openHoroball`: in a complete space the closed horoball is the closure of the open one.
* `exists_busemann_map_eq_add`: an isometry that preserves the class of a ray changes its Busemann
  function by a constant, so it permutes the horospheres.

The constant is found from the inequality `d(p, r)² + d(q, s)² ≤ d(p, q)² + d(q, r)² + d(r, s)² +
d(s, p)²` for quadrangles (`dist_sq_add_dist_sq_le_of_quadrangle`), applied to the points
`σ 0, γ 0, γ t, σ t`.

Compare Section II.8 of M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999),
where the space is complete.
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces
open scoped Topology NNReal

namespace TopComb.IdealBoundary

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {γ σ : ℝ≥0 → X}

/-- In a CAT(0) space the sum of the squares of the diagonals of a quadrangle is at most the sum of
the squares of its sides. -/
theorem dist_sq_add_dist_sq_le_of_quadrangle (p q r s : X) :
    dist p r ^ 2 + dist q s ^ 2 ≤
      dist p q ^ 2 + dist q r ^ 2 + dist r s ^ 2 + dist s p ^ 2 := by
  obtain ⟨m, hm⟩ := exists_midpoint p r
  have h1 := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hm.1 hm.2 q
  have h2 := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hm.1 hm.2 s
  have h3 := dist_triangle_right q s m
  rw [dist_comm q p] at h1
  rw [dist_comm s r] at h2
  nlinarith [sq_nonneg (dist q m - dist s m), dist_nonneg (x := q) (y := s),
    dist_nonneg (x := q) (y := m), dist_nonneg (x := s) (y := m)]

/-! ### Convexity -/

/-- **Busemann functions are convex** along the geodesics of a CAT(0) space. -/
theorem isGeodConvexFun_busemann (hγ : Isometry γ) : IsGeodConvexFun 0 (busemann γ) := by
  rw [isGeodConvexFun_zero_iff]
  intro x y τ hτ s hs
  refine le_of_tendsto_of_tendsto' (tendsto_busemann hγ (τ s))
    (((tendsto_busemann hγ x).const_mul (1 - s)).add ((tendsto_busemann hγ y).const_mul s))
    fun t => ?_
  have h := isGeodConvexFun_zero_iff.1 (isGeodConvexFun_dist (γ t)) hτ s hs
  rw [dist_comm _ (γ t), dist_comm x, dist_comm y]
  linarith

theorem isGeodConvex_horoball (hγ : Isometry γ) (r : ℝ) : IsGeodConvex (horoball γ r) :=
  (isGeodConvexFun_busemann hγ).isGeodConvex_le r

theorem isGeodConvex_openHoroball (hγ : Isometry γ) (r : ℝ) : IsGeodConvex (openHoroball γ r) :=
  (isGeodConvexFun_busemann hγ).isGeodConvex_lt r

/-! ### Asymptotic rays -/

/-- **The Busemann function of `γ` along a ray `σ` that is asymptotic to `γ`** decreases with speed
`1`. -/
theorem busemann_asymptotic_ray (hγ : Isometry γ) (hσ : Isometry σ) (h : AtBoundedDist γ σ)
    (s : ℝ≥0) : busemann γ (σ s) = busemann γ (σ 0) - s := by
  obtain ⟨C, hC⟩ := h
  refine le_antisymm ?_ ?_
  · have h1 := (isGeodConvexFun_zero_iff_convexOn.1 (isGeodConvexFun_busemann hγ)) ordConnected_Ici
      (isConstSpeedGeodesicOn_ray hσ)
    have h2 := antitoneOn_of_convexOn_of_bddAbove (h1.add (convexOn_id (convex_Ici 0))) (C := C)
      fun t ht => by
        have h3 := busemann_le hγ (σ t.toNNReal) t.toNNReal
        have h4 := hC t.toNNReal
        rw [dist_comm] at h4
        rw [Real.coe_toNNReal t ht] at h3
        simp only [Pi.add_apply, id]
        linarith
    have h5 := h2 (mem_Ici.2 le_rfl) (mem_Ici.2 s.coe_nonneg) s.coe_nonneg
    simp only [Pi.add_apply, id, Real.toNNReal_zero, add_zero] at h5
    rw [Real.toNNReal_coe] at h5
    linarith
  · have h1 := busemann_le_add_dist hγ (σ 0) (σ s)
    rw [dist_ray_eq hσ zero_le, NNReal.coe_zero, sub_zero] at h1
    linarith

/-- One half of the comparison of the Busemann functions of asymptotic rays. -/
theorem busemann_le_add_of_atBoundedDist (hγ : Isometry γ) (hσ : Isometry σ)
    (h : AtBoundedDist γ σ) (p : X) : busemann γ p ≤ busemann σ p + busemann γ (σ 0) := by
  refine ge_of_tendsto' ((tendsto_busemann hσ p).add_const _) fun t => ?_
  have h1 := busemann_le_add_dist hγ p (σ t)
  rw [busemann_asymptotic_ray hγ hσ h] at h1
  linarith

private theorem busemann_add_busemann_le (hγ : Isometry γ) (hσ : Isometry σ)
    (h : AtBoundedDist γ σ) : busemann γ (σ 0) + busemann σ (γ 0) ≤ 0 := by
  obtain ⟨C, hC⟩ := h
  by_contra! hS
  set S := busemann γ (σ 0) + busemann σ (γ 0) with hSdef
  obtain ⟨n, hn⟩ : ∃ n : ℝ≥0, 2 * C ^ 2 / S < n :=
    ⟨⟨2 * C ^ 2 / S + 1, by positivity⟩, lt_add_one (2 * C ^ 2 / S)⟩
  rw [div_lt_iff₀ hS] at hn
  have h1 := busemann_le hγ (σ 0) n
  have h2 := busemann_le hσ (γ 0) n
  have h3 := dist_sq_add_dist_sq_le_of_quadrangle (σ 0) (γ 0) (γ n) (σ n)
  have h4 : dist (σ 0) (γ 0) ≤ C := by rw [dist_comm]; exact hC 0
  have h5 := hC n
  rw [dist_ray_eq hγ zero_le, dist_comm (σ n) (σ 0), dist_ray_eq hσ zero_le, NNReal.coe_zero,
    sub_zero] at h3
  have h6 : dist (σ 0) (γ 0) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ dist_nonneg h4 2
  have h7 : dist (γ n) (σ n) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ dist_nonneg h5 2
  have h8 : (0 : ℝ) ≤ n := NNReal.coe_nonneg _
  have h10 : 2 * (n : ℝ) + S ≤ dist (σ 0) (γ n) + dist (γ 0) (σ n) := by linarith
  have h11 : (2 * (n : ℝ) + S) ^ 2 ≤ (dist (σ 0) (γ n) + dist (γ 0) (σ n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h10 2
  nlinarith [sq_nonneg (dist (σ 0) (γ n) - dist (γ 0) (σ n)), mul_nonneg h8 hS.le, sq_nonneg S]

/-- The values of the Busemann functions of two asymptotic rays at the starting points are opposite
to each other. -/
theorem busemann_add_busemann_eq_zero (hγ : Isometry γ) (hσ : Isometry σ)
    (h : AtBoundedDist γ σ) : busemann γ (σ 0) + busemann σ (γ 0) = 0 := by
  refine le_antisymm (busemann_add_busemann_le hγ hσ h) ?_
  have h1 := busemann_le_add_of_atBoundedDist hγ hσ h (γ 0)
  rw [busemann_ray_zero hγ] at h1
  linarith

/-- **The Busemann functions of asymptotic rays differ by a constant.** -/
theorem busemann_eq_add_of_atBoundedDist (hγ : Isometry γ) (hσ : Isometry σ)
    (h : AtBoundedDist γ σ) (p : X) : busemann γ p = busemann σ p + busemann γ (σ 0) := by
  refine le_antisymm (busemann_le_add_of_atBoundedDist hγ hσ h p) ?_
  have h1 := busemann_le_add_of_atBoundedDist hσ hγ h.symm p
  linarith [busemann_add_busemann_eq_zero hγ hσ h]

/-- The differences of the values of the Busemann function depend only on the class of the ray. -/
theorem busemann_sub_eq_of_atBoundedDist (hγ : Isometry γ) (hσ : Isometry σ)
    (h : AtBoundedDist γ σ) (p q : X) :
    busemann γ p - busemann γ q = busemann σ p - busemann σ q := by
  rw [busemann_eq_add_of_atBoundedDist hγ hσ h p, busemann_eq_add_of_atBoundedDist hγ hσ h q]
  ring

/-- Asymptotic rays have the same horoballs. -/
theorem horoball_eq_of_atBoundedDist (hγ : Isometry γ) (hσ : Isometry σ) (h : AtBoundedDist γ σ)
    (r : ℝ) : horoball γ r = horoball σ (r - busemann γ (σ 0)) := by
  ext p
  rw [mem_horoball, mem_horoball, busemann_eq_add_of_atBoundedDist hγ hσ h, le_sub_iff_add_le]

/-- Asymptotic rays have the same horospheres. -/
theorem horosphere_eq_of_atBoundedDist (hγ : Isometry γ) (hσ : Isometry σ) (h : AtBoundedDist γ σ)
    (r : ℝ) : horosphere γ r = horosphere σ (r - busemann γ (σ 0)) := by
  ext p
  rw [mem_horosphere, mem_horosphere, busemann_eq_add_of_atBoundedDist hγ hσ h, eq_sub_iff_add_eq]

/-- **Isometries that fix a point at infinity**: if `i` carries a ray `γ` to an asymptotic one, then
`i` changes the Busemann function of `γ` by a constant. -/
theorem exists_busemann_map_eq_add {i : X → X} (hi : Isometry i) (hγ : Isometry γ)
    (h : AtBoundedDist γ (i ∘ γ)) : ∃ c, ∀ p, busemann γ (i p) = busemann γ p + c :=
  ⟨busemann γ (i (γ 0)), fun p => by
    rw [busemann_eq_add_of_atBoundedDist hγ (hi.comp hγ) h, busemann_comp_isometry hi]
    rfl⟩

/-! ### Complete spaces -/

section Complete

variable [CompleteSpace X]

/-- The Busemann function of `γ` along the ray from `p` to the end point of `γ`. -/
theorem busemann_idealRay (hγ : Isometry γ) (p : X) (s : ℝ≥0) :
    busemann γ (idealRay p (rayEnd hγ) s) = busemann γ p - s := by
  have h : AtBoundedDist γ (idealRay p (rayEnd hγ)) :=
    (rayEnd_eq_iff hγ (isometry_idealRay _ _)).1 (rayEnd_idealRay _ _).symm
  simpa using busemann_asymptotic_ray hγ (isometry_idealRay p (rayEnd hγ)) h s

/-- **Rays are asymptotic if and only if their Busemann functions differ by a constant**, in a
Hadamard space. -/
theorem atBoundedDist_iff_exists_busemann_eq_add (hγ : Isometry γ) (hσ : Isometry σ) :
    AtBoundedDist γ σ ↔ ∃ c, ∀ p, busemann γ p = busemann σ p + c := by
  refine ⟨fun h => ⟨_, busemann_eq_add_of_atBoundedDist hγ hσ h⟩, ?_⟩
  rintro ⟨c, hc⟩
  -- the ray `α` from `γ 0` to the end of `σ` has the same Busemann function as `γ`
  obtain ⟨α, hα, h0, h⟩ := exists_ray hσ (γ 0)
  have h1 (p : X) : busemann γ p = busemann α p := by
    have h2 := busemann_eq_add_of_atBoundedDist hσ hα h
    have h3 := hc (γ 0)
    rw [busemann_ray_zero hγ, h2, ← h0, busemann_ray_zero hα] at h3
    rw [hc, h2]
    linarith
  have h2 : γ = α := by
    funext s
    obtain ⟨m, hm1, hm2⟩ := exists_midpoint (γ s) (α s)
    have h3 := (isGeodConvexFun_busemann hγ).le_of_midpoint hm1 hm2
    rw [busemann_ray hγ, h1 (α s), busemann_ray hα] at h3
    have h4 := neg_dist_le_busemann hγ m
    have h5 := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hm1 hm2 (γ 0)
    rw [dist_ray_eq hγ zero_le, ← h0, dist_ray_eq hα zero_le, h0, dist_comm _ m,
      NNReal.coe_zero] at h5
    have h6 : (s : ℝ) ≤ dist m (γ 0) := by linarith
    have h7 := pow_le_pow_left₀ s.coe_nonneg h6 2
    have h8 : dist (γ s) (α s) ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h8 (sq_nonneg _)))
  rw [h2]
  exact h.symm

/-- **The distance from a horoball**: for a point outside the horoball it is the difference of the
values of the Busemann function. In particular the horospheres `horosphere γ r` and
`horosphere γ r'` are equidistant. -/
theorem infDist_horoball (hγ : Isometry γ) {r : ℝ} {p : X} (h : r ≤ busemann γ p) :
    infDist p (horoball γ r) = busemann γ p - r := by
  set s : ℝ≥0 := (busemann γ p - r).toNNReal with hs
  have hs' : (s : ℝ) = busemann γ p - r := Real.coe_toNNReal _ (sub_nonneg.2 h)
  have h1 : idealRay p (rayEnd hγ) s ∈ horoball γ r := by
    rw [mem_horoball, busemann_idealRay, hs']
    linarith
  refine le_antisymm ?_ ?_
  · refine (infDist_le_dist_of_mem h1).trans_eq ?_
    conv_lhs => rw [← idealRay_zero p (rayEnd hγ)]
    rw [idealRay_zero, ← hs', show dist p _ = dist (idealRay p (rayEnd hγ) 0) _ by
      rw [idealRay_zero], dist_ray_eq (isometry_idealRay _ _) zero_le, NNReal.coe_zero, sub_zero]
  · refine (le_infDist ⟨_, h1⟩).2 fun q hq => ?_
    linarith [busemann_le_add_dist hγ p q, mem_horoball.1 hq]

/-- **A closed horoball is the closure of the open one** in a Hadamard space. -/
theorem closure_openHoroball (hγ : Isometry γ) (r : ℝ) :
    closure (openHoroball γ r) = horoball γ r := by
  refine subset_antisymm (closure_minimal (fun p hp => (mem_openHoroball.1 hp).le)
    (isClosed_horoball hγ r)) fun p hp => ?_
  have h1 : Tendsto (idealRay p (rayEnd hγ)) (𝓝[>] 0) (𝓝 p) := by
    have h2 := (isometry_idealRay p (rayEnd hγ)).continuous.tendsto 0
    rw [idealRay_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h3 : (0 : ℝ) < s := hs
  rw [mem_openHoroball, busemann_idealRay]
  linarith [mem_horoball.1 hp]

end Complete

end TopComb.IdealBoundary

module

public import TopComb.GromovHyperbolic.Invariance
public import TopComb.HyperbolicPlane.ModelBridge
public import TopComb.HyperbolicPlane.Trigonometry
public import TopComb.LengthSpaces.UpperBounds
public import TopComb.MetricConvergence.ScaledGeometry
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Spaces of negative curvature are hyperbolic

## Main results

* `min_gromovProduct_le_of_isCATSpace`, `hasThinTriangles_of_isCATSpace`: **a CAT(κ) space with
  `κ < 0` has `δ`-thin triangles** for `δ = (3 / 2) log 2 / √(-κ)`, which is less than `2 / √(-κ)`.
  For a point `m` of a side `[bc]` one of the products `(a | b)_m`, `(a | c)_m` is at most
  `log 2 / (2 √(-κ))`.
* `isGromovHyperbolicWith_upperHalfPlane`: the hyperbolic plane satisfies the condition on four
  points with `δ = log 2`; `isGromovHyperbolicWith_scaledSpace_upperHalfPlane`: the hyperbolic plane
  of curvature `κ` with `δ = log 2 / √(-κ)`. The proof applies Ptolemy's inequality in `ℂ` to points
  and conjugates of points.
* `add_le_dist_geodesicLine`: two rays of the hyperbolic plane that are orthogonal to a segment of
  length `ℓ` with `cosh ℓ ≥ 3` satisfy `dist (γ₁ T₁) (γ₂ T₂) ≥ T₁ + T₂`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercises 8.4.7, 8.4.8 and
  8.4.23
-/

@[expose] public section

open Set Metric Real TauCeti TauCeti.UpperHalfPlane
open TopComb.MetricConvergence TopComb.LengthSpaces TopComb.HyperbolicPlane
open scoped UpperHalfPlane MatrixGroups

namespace TopComb.GromovHyperbolic

variable {X : Type*} [PseudoMetricSpace X]

/-- If `(cosh s + 1) / 2 ≤ cosh t`, then `s ≤ t + log 2`. -/
theorem le_add_log_two_of_cosh_le {s t : ℝ} (ht : 0 ≤ t) (h : cosh s + 1 ≤ 2 * cosh t) :
    s ≤ t + log 2 := by
  by_contra! hlt
  have h1 : exp t * 2 < exp s := by
    rw [← exp_log (exp_pos t), ← exp_log two_pos, log_exp, ← exp_add]
    exact exp_lt_exp.2 hlt
  have h2 : 1 ≤ exp t := one_le_exp ht
  have h3 : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h4 := exp_pos (-s)
  rw [cosh_eq, cosh_eq] at h
  have h5 : exp (-t) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 ht)
  linarith

/-! ### CAT(κ) spaces -/

/-- **One of the triangles is almost degenerate**, for the curvature bound `-1`: if `m` is a point
between `b` and `c`, then `(a | b)_m` or `(a | c)_m` is at most `(log 2) / 2`. -/
theorem min_gromovProduct_le_of_isCATSpace_neg_one [IsCATSpace (-1) X] {a b c m : X}
    (hm : dist b m + dist m c = dist b c) :
    min (gromovProduct m a b) (gromovProduct m a c) ≤ log 2 / 2 := by
  have hper : √(-1 : ℝ) * (dist b c + dist c a + dist a b) < 2 * π := by
    rw [sqrt_eq_zero_of_nonpos (by norm_num), zero_mul]
    positivity
  set x := dist a m
  set p := dist b m
  set q := dist m c
  have hx : 0 ≤ x := dist_nonneg
  have hp : 0 ≤ p := dist_nonneg
  have hq : 0 ≤ q := dist_nonneg
  have hcat : x ≤ cevianDist (-1) (dist a b) (dist a c) p q :=
    (IsCATSpace.isCATOn (κ := -1) (univ : Set X)).dist_le (mem_univ b) (mem_univ c) (mem_univ a) hm
      hper
  have hT : IsModelTriangle (-1) (dist a b) (p + q) (dist a c) := isModelTriangle_dist_add hm hper
  -- Stewart's theorem.
  have hst : sinh (p + q) * cosh x ≤ sinh q * cosh (dist a b) + sinh p * cosh (dist a c) := by
    have h1 := hT.stewart hp hq
    have h2 := mul_hav (-1) (cevianDist (-1) (dist a b) (dist a c) p q)
    have h3 := mul_hav (-1) (dist a b)
    have h4 := mul_hav (-1) (dist a c)
    have h5 := mul_two_mul_sn_half (-1) p q
    simp only [curvatureCosine_neg_one, curvatureSine_neg_one] at h1 h2 h3 h4 h5
    have h6 : cosh x ≤ cosh (cevianDist (-1) (dist a b) (dist a c) p q) :=
      cosh_le_cosh.2 (by rwa [abs_of_nonneg hx, abs_of_nonneg (cevianDist_nonneg _ _ _ _ _)])
    have h7 := mul_le_mul_of_nonneg_left h6 (sinh_nonneg_iff.2 (add_nonneg hp hq))
    refine h7.trans (le_of_eq ?_)
    linear_combination 2 * h1 + 2 * sinh (p + q) * h2 - 2 * sinh q * h3 - 2 * sinh p * h4 + 2 * h5
  -- One of the angles at `m` is at least a right angle.
  have key : cosh x * cosh p ≤ cosh (dist a b) ∨ cosh x * cosh q ≤ cosh (dist a c) := by
    by_contra! h
    have h1 := sinh_nonneg_iff.2 hp
    have h2 := sinh_nonneg_iff.2 hq
    have h3 := mul_le_mul_of_nonneg_left h.1.le h2
    have h4 := mul_le_mul_of_nonneg_left h.2.le h1
    rw [sinh_add] at hst
    rcases hp.eq_or_lt with h0 | h0
    · have h5 : dist a b = x := by
        have h6 : dist b m = 0 := h0.symm
        exact le_antisymm (by linarith [dist_triangle_right a b m])
          (by linarith [dist_triangle a b m])
      rw [h5, ← h0, cosh_zero, mul_one] at h
      exact lt_irrefl _ h.1
    · have h5 := mul_lt_mul_of_pos_left h.2 (sinh_pos_iff.2 h0)
      nlinarith
  have hfin {r y : ℝ} (hy : 0 ≤ y) (h : cosh x * cosh r ≤ cosh y) :
      (x + r - y) / 2 ≤ log 2 / 2 := by
    have h1 : cosh (x + r) + 1 ≤ 2 * cosh y := by
      have h2 := one_le_cosh (x - r)
      rw [cosh_sub] at h2
      rw [cosh_add]
      linarith
    linarith [le_add_log_two_of_cosh_le hy h1]
  rcases key with h | h
  · refine (min_le_left _ _).trans ?_
    rw [gromovProduct_eq, dist_comm m a, dist_comm m b]
    exact hfin dist_nonneg h
  · refine (min_le_right _ _).trans ?_
    rw [gromovProduct_eq, dist_comm m a]
    exact hfin dist_nonneg h

/-- **One of the triangles is almost degenerate**, for a curvature bound `κ < 0`: if `m` is a point
between `b` and `c`, then `(a | b)_m` or `(a | c)_m` is at most `(log 2) / (2 √(-κ))`. -/
theorem min_gromovProduct_le_of_isCATSpace {κ : ℝ} (hκ : κ < 0) [IsCATSpace κ X] {a b c m : X}
    (hm : dist b m + dist m c = dist b c) :
    min (gromovProduct m a b) (gromovProduct m a c) ≤ log 2 / 2 / √(-κ) := by
  have h0 : 0 < √(-κ) := sqrt_pos.2 (neg_pos.2 hκ)
  have : IsCATSpace (-1) (ScaledSpace (√(-κ)) X) := by
    have := isCATSpace_scaledSpace (X := X) (κ := κ) h0.ne'
    rwa [sq_sqrt (neg_pos.2 hκ).le, div_neg, div_self hκ.ne] at this
  have hd (x y : X) : dist (toScaled √(-κ) x) (toScaled √(-κ) y) = √(-κ) * dist x y := by
    rw [dist_toScaled, abs_of_pos h0]
  have h1 := min_gromovProduct_le_of_isCATSpace_neg_one (a := toScaled √(-κ) a)
    (b := toScaled √(-κ) b) (c := toScaled √(-κ) c) (m := toScaled √(-κ) m)
    (by rw [hd, hd, hd, ← mul_add, hm])
  rw [gromovProduct_eq_mul_of_dist_eq hd, gromovProduct_eq_mul_of_dist_eq hd,
    ← mul_min_of_nonneg _ _ h0.le] at h1
  rwa [le_div_iff₀' h0]

/-- **Spaces of negative curvature have thin triangles**: a CAT(κ) space with `κ < 0` has `δ`-thin
triangles for `δ = (3 / 2) log 2 / √(-κ)`. -/
theorem hasThinTriangles_of_isCATSpace {κ : ℝ} (hκ : κ < 0) [IsCATSpace κ X] :
    HasThinTriangles (3 / 2 * log 2 / √(-κ)) X := by
  have h := hasThinTriangles_of_min_gromovProduct_le (X := X) (δ := log 2 / 2 / √(-κ))
    (by positivity) fun a b c A hA p hp ↦
      min_gromovProduct_le_of_isCATSpace hκ (hA.dist_add_dist hp)
  convert h using 1
  ring

/-- A CAT(κ) space with `κ < 0` has `δ`-thin triangles for all `δ ≥ 2 / √(-κ)`. -/
theorem hasThinTriangles_of_isCATSpace_of_le {κ δ : ℝ} (hκ : κ < 0) [IsCATSpace κ X]
    (hδ : 2 / √(-κ) ≤ δ) : HasThinTriangles δ X := by
  refine (hasThinTriangles_of_isCATSpace hκ).mono (le_trans ?_ hδ)
  have := log_le_sub_one_of_pos two_pos
  gcongr
  linarith

/-- **CAT(κ) spaces with `κ < 0` are hyperbolic.** -/
theorem isGromovHyperbolic_of_isCATSpace {κ : ℝ} (hκ : κ < 0) [IsCATSpace κ X] :
    IsGromovHyperbolic X := by
  have : IsGeodesicSpace X := ⟨fun x y ↦
    (IsCATSpace.isCATOn (κ := κ) (univ : Set X)).exists_isGeodesicSegment (mem_univ x) (mem_univ y)
      (by rw [sqrt_eq_zero_of_nonpos hκ.le, zero_mul]; exact pi_pos)⟩
  exact (hasThinTriangles_of_isCATSpace hκ).isGromovHyperbolicWith.isGromovHyperbolic

/-! ### The hyperbolic plane -/

/-- Ptolemy's inequality in the hyperbolic plane, for `x`, `y`, `z`, `w` and the reflections of `y`
and `w` in the real line. -/
theorem cosh_mul_cosh_le (x y z w : ℍ) :
    cosh (dist x y / 2) * cosh (dist z w / 2) ≤
      sinh (dist x z / 2) * sinh (dist y w / 2) + cosh (dist x w / 2) * cosh (dist y z / 2) := by
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (x : ℂ) (z : ℂ)
    (starRingEnd ℂ (y : ℂ)) (starRingEnd ℂ (w : ℂ))
  have hp (u : ℍ) : 0 < √u.im := sqrt_pos.2 u.im_pos
  have h1 : dist (starRingEnd ℂ (y : ℂ)) (starRingEnd ℂ (w : ℂ)) = dist (y : ℂ) w :=
    Complex.dist_conj_conj _ _
  have h2 : dist (z : ℂ) (starRingEnd ℂ (y : ℂ)) = dist (y : ℂ) (starRingEnd ℂ (z : ℂ)) := by
    rw [← Complex.dist_conj_comm, dist_comm]
  rw [h1, h2] at h
  simp only [UpperHalfPlane.cosh_half_dist, UpperHalfPlane.sinh_half_dist,
    sqrt_mul (UpperHalfPlane.im_pos _).le]
  have := hp x
  have := hp y
  have := hp z
  have := hp w
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    show 2 * (√x.im * √z.im) * (2 * (√y.im * √w.im)) =
        2 * (√x.im * √y.im) * (2 * (√z.im * √w.im)) by
      ring,
    show 2 * (√x.im * √w.im) * (2 * (√y.im * √z.im)) =
        2 * (√x.im * √y.im) * (2 * (√z.im * √w.im)) by
      ring, ← add_div]
  gcongr
  linarith

/-- **The hyperbolic plane is `log 2`-hyperbolic**, for the condition on four points. -/
theorem isGromovHyperbolicWith_upperHalfPlane : IsGromovHyperbolicWith (log 2) ℍ := by
  refine isGromovHyperbolicWith_iff_four_point.2 ⟨log_nonneg one_le_two, fun x y z w ↦ ?_⟩
  have h1 := cosh_mul_cosh_le x y z w
  have h2 := cosh_mul_cosh_le x y w z
  rw [dist_comm w z] at h2
  have h3 : dist x y / 2 + dist z w / 2 ≤
      max (dist x z + dist y w) (dist x w + dist y z) / 2 + log 2 := by
    refine le_add_log_two_of_cosh_le (by positivity) ?_
    have h4 : cosh ((dist x z + dist y w) / 2) ≤
        cosh (max (dist x z + dist y w) (dist x w + dist y z) / 2) := by
      rw [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
      exact le_max_left _ _
    have h5 : cosh ((dist x w + dist y z) / 2) ≤
        cosh (max (dist x z + dist y w) (dist x w + dist y z) / 2) := by
      rw [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
      exact le_max_right _ _
    have h6 := one_le_cosh (dist x y / 2 - dist z w / 2)
    rw [add_div, cosh_add] at h4 h5
    rw [cosh_sub] at h6
    rw [cosh_add]
    linarith
  linarith

/-- **The hyperbolic plane of curvature `κ < 0`**, that is, the upper half-plane with the distance
multiplied by `1 / √(-κ)`, is `log 2 / √(-κ)`-hyperbolic, for the condition on four points. -/
theorem isGromovHyperbolicWith_scaledSpace_upperHalfPlane (κ : ℝ) :
    IsGromovHyperbolicWith (log 2 / √(-κ)) (ScaledSpace (√(-κ))⁻¹ ℍ) := by
  have h := isGromovHyperbolicWith_upperHalfPlane.scaledSpace (√(-κ))⁻¹
  rwa [abs_of_nonneg (by positivity), inv_mul_eq_div] at h

/-- The hyperbolic plane of curvature `κ < 0` has `δ`-thin triangles for
`δ = (3 / 2) log 2 / √(-κ)`. -/
theorem hasThinTriangles_scaledSpace_upperHalfPlane {κ : ℝ} (hκ : κ < 0) :
    HasThinTriangles (3 / 2 * log 2 / √(-κ)) (ScaledSpace (√(-κ))⁻¹ ℍ) := by
  have h0 : 0 < √(-κ) := sqrt_pos.2 (neg_pos.2 hκ)
  have : IsCATSpace κ (ScaledSpace (√(-κ))⁻¹ ℍ) := by
    have := isCATSpace_scaledSpace (X := ℍ) (κ := -1) (inv_pos.2 h0).ne'
    rwa [inv_pow, sq_sqrt (neg_pos.2 hκ).le, div_inv_eq_mul, neg_one_mul, neg_neg] at this
  exact hasThinTriangles_of_isCATSpace hκ

/-! ### Rays orthogonal to a segment -/

/-- **Rays orthogonal to a segment of the hyperbolic plane**: if the geodesics `γ₁` and `γ₂` start
at the endpoints of a segment of length `ℓ`, are orthogonal to it, and `cosh ℓ ≥ 3`, then
`dist (γ₁ T₁) (γ₂ T₂) ≥ T₁ + T₂` for `T₁, T₂ ≥ 0`. The rays need not lie on the same side. -/
theorem add_le_dist_geodesicLine {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : geodesicAngle g₁ (geodesicBetween (geodesicLine g₁ 0) (geodesicLine g₂ 0)) = π / 2)
    (h₂ : geodesicAngle (geodesicBetween (geodesicLine g₂ 0) (geodesicLine g₁ 0)) g₂ = π / 2)
    (hℓ : 3 ≤ cosh (dist (geodesicLine g₁ 0) (geodesicLine g₂ 0))) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (hT₂ : 0 ≤ T₂) : T₁ + T₂ ≤ dist (geodesicLine g₁ T₁) (geodesicLine g₂ T₂) := by
  set A := geodesicLine g₁ 0 with hA
  set B := geodesicLine g₂ 0 with hB
  set P := geodesicLine g₁ T₁ with hP
  set Q := geodesicLine g₂ T₂ with hQ
  have hAP : dist A P = T₁ := by
    rw [hA, hP, dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hT₁]
  have hBQ : dist B Q = T₂ := by
    rw [hB, hQ, dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hT₂]
  -- The right angle at `A`.
  have h3 : cosh (dist P B) = cosh T₁ * cosh (dist A B) := by
    have h := cosh_dist_geodesicLine (g₁ := g₁) (g₂ := geodesicBetween A B)
      (by rw [geodesicLine_geodesicBetween_zero]) T₁ (dist A B)
    rwa [geodesicLine_geodesicBetween_dist, h₁, cos_pi_div_two, mul_zero, sub_zero] at h
  -- The angles at `B`.
  let g := geodesicBetween B P
  have hg0 : geodesicLine g 0 = B := geodesicLine_geodesicBetween_zero _ _
  let k := geodesicBetween B A
  have hk0 : geodesicLine k 0 = B := geodesicLine_geodesicBetween_zero _ _
  have h4 : cosh (dist P Q) = cosh (dist B P) * cosh T₂ -
      sinh (dist B P) * sinh T₂ * cos (geodesicAngle g g₂) := by
    have h := cosh_dist_geodesicLine (g₁ := g) (g₂ := g₂) hg0 (dist B P) T₂
    rwa [geodesicLine_geodesicBetween_dist] at h
  have h5 : cosh T₁ = cosh (dist A B) * cosh (dist B P) -
      sinh (dist A B) * sinh (dist B P) * cos (geodesicAngle k g) := by
    have h := cosh_dist_geodesicLine (g₁ := k) (g₂ := g) (hk0.trans hg0.symm) (dist B A) (dist B P)
    rwa [geodesicLine_geodesicBetween_dist, geodesicLine_geodesicBetween_dist, hAP,
      dist_comm B A] at h
  have hs (g : PSL(2, ℝ)) : IsShortestOn (geodesicLine g) (Icc 0 1) := fun u _ v _ ↦
    dist_geodesicLine g u v
  have h6 : π / 2 ≤ geodesicAngle k g + geodesicAngle g g₂ := by
    have h := upperAngle_le_add one_pos one_pos one_pos (hs k) (hs g) (hs g₂)
      (hk0.trans hg0.symm) hg0
    rwa [(hasAngle_geodesicLine (hk0.trans hg0.symm)).upperAngle_eq,
      (hasAngle_geodesicLine (g₁ := g) (g₂ := g₂) hg0).upperAngle_eq,
      (hasAngle_geodesicLine (g₁ := k) (g₂ := g₂) hk0).upperAngle_eq, h₂] at h
  -- It follows that `cosh PQ` is large.
  set α := geodesicAngle k g
  set β := geodesicAngle g g₂
  have hα : α ∈ Icc 0 π := (hasAngle_geodesicLine (hk0.trans hg0.symm)).mem_Icc
  have hβ : β ∈ Icc 0 π := (hasAngle_geodesicLine (g₁ := g) (g₂ := g₂) hg0).mem_Icc
  have hBP : 0 ≤ sinh (dist B P) := sinh_nonneg_iff.2 dist_nonneg
  have hAB : 0 < sinh (dist A B) := by
    refine sinh_pos_iff.2 (dist_nonneg.lt_of_ne fun h ↦ ?_)
    rw [← h, cosh_zero] at hℓ
    norm_num at hℓ
  rw [dist_comm P B] at h3
  have hcosα : sinh (dist B P) * cos α = cosh T₁ * sinh (dist A B) := by
    refine mul_left_cancel₀ hAB.ne' ?_
    rw [h3] at h5
    linear_combination h5 + cosh T₁ * cosh_sq (dist A B)
  have hα' : α ≤ π / 2 := by
    by_contra! h
    have h8 := mul_nonpos_of_nonneg_of_nonpos hBP
      (cos_nonpos_of_pi_div_two_le_of_le h.le (hα.2.trans (by linarith [pi_pos])))
    rw [hcosα] at h8
    exact h8.not_gt (mul_pos (cosh_pos _) hAB)
  have hcos : cos β ≤ sin α := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) hβ.2 (by linarith)
  have hsin : sinh (dist B P) * sin α = sinh T₁ := by
    refine (pow_left_inj₀ (mul_nonneg hBP (sin_nonneg_of_mem_Icc hα)) (sinh_nonneg_iff.2 hT₁)
      two_ne_zero).1 ?_
    have h8 := cosh_sq (dist B P)
    rw [h3] at h8
    linear_combination -(sinh (dist B P) * cos α + cosh T₁ * sinh (dist A B)) * hcosα +
      sinh (dist B P) ^ 2 * sin_sq_add_cos_sq α - h8 + cosh T₁ ^ 2 * cosh_sq (dist A B) +
      cosh_sq T₁
  have hT₂' := sinh_nonneg_iff.2 hT₂
  have hT₁' := sinh_nonneg_iff.2 hT₁
  have h7 : cosh (T₁ + T₂) ≤ cosh (dist P Q) := by
    have h8 : sinh (dist B P) * sinh T₂ * cos β ≤ sinh T₁ * sinh T₂ := by
      calc sinh (dist B P) * sinh T₂ * cos β ≤ sinh (dist B P) * sinh T₂ * sin α := by gcongr
        _ = sinh T₁ * sinh T₂ := by rw [← hsin]; ring
    have h9 : sinh T₁ * sinh T₂ ≤ cosh T₁ * cosh T₂ :=
      mul_le_mul (sinh_lt_cosh _).le (sinh_lt_cosh _).le hT₂' (cosh_pos _).le
    have h10 : cosh T₁ * cosh T₂ * 3 ≤ cosh T₁ * cosh T₂ * cosh (dist A B) := by gcongr
    rw [h4, h3, cosh_add]
    linarith
  rwa [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg dist_nonneg] at h7

end TopComb.GromovHyperbolic

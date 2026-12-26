module

public import TopComb.CurvatureComparison.BarrierInequality
public import TopComb.LengthSpaces.CurvatureBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Comparison triangles and the differential inequality for distances

Let `γ` be a shortest path, parametrized by arc length, and let `z` be a point. Put
`f t = 2 * hav κ (dist z (γ t))`; this is `(1 - cos (√κ r)) / κ` for `κ > 0`, `r ^ 2` for `κ = 0`
and `(cosh (√-κ r) - 1) / (-κ)` for `κ < 0`, where `r = dist z (γ t)`. The comparison of the
triangle with the vertex `z` and the opposite side `γ` with a triangle in the plane of curvature `κ`
is equivalent to a differential inequality in the barrier sense:

* `f'' + κ f ≤ 1` for curvature at least `κ` (`IsCBBOn.barrierLE_two_mul_hav_dist`,
  `cevianDist_le_dist_of_barrierLE`);
* `f'' + κ f ≥ 1` for curvature at most `κ` (`IsCATOn.barrierGE_two_mul_hav_dist`,
  `dist_le_cevianDist_of_barrierGE`).

This is the form of the distance condition that is used in Riemannian geometry and for the
globalization theorem; compare D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Sections 4.3 and 10.3.
-/

public section

open Filter Set Real TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.CurvatureComparison

variable {X : Type*} [PseudoMetricSpace X] {κ a b t : ℝ} {γ : ℝ → X} {z : X} {U : Set X}

/-- The upper bound for the length of a cevian in the plane of curvature `κ`, written with the
solution of `h'' + κ h = 1`. -/
theorem cevianDist_le_iff_threePoint {x y A B r : ℝ} (h : IsModelTriangle κ A (y - x) B)
    (hx : x ≤ t) (hy : t ≤ y) (hxy : x < y) (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    cevianDist κ A B (t - x) (y - t) ≤ r ↔
      threePoint κ 1 x y (2 * hav κ A) (2 * hav κ B) t ≤
        curvatureSine κ (y - x) * (2 * hav κ r) := by
  have h1 : t - x + (y - t) = y - x := by ring
  rw [cevianDist_le_iff_stewart (h1.symm ▸ h) (sub_nonneg.2 hx) (sub_nonneg.2 hy)
    (by linarith) hr hr', h1, threePoint]
  constructor <;> intro H <;> linarith

/-- The lower bound for the length of a cevian in the plane of curvature `κ`, written with the
solution of `h'' + κ h = 1`. -/
theorem le_cevianDist_iff_threePoint {x y A B r : ℝ} (h : IsModelTriangle κ A (y - x) B)
    (hx : x ≤ t) (hy : t ≤ y) (hxy : x < y) (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    r ≤ cevianDist κ A B (t - x) (y - t) ↔
      curvatureSine κ (y - x) * (2 * hav κ r) ≤
        threePoint κ 1 x y (2 * hav κ A) (2 * hav κ B) t := by
  have h1 : t - x + (y - t) = y - x := by ring
  rw [le_cevianDist_iff_stewart (h1.symm ▸ h) (sub_nonneg.2 hx) (sub_nonneg.2 hy)
    (by linarith) hr hr', h1, threePoint]
  constructor <;> intro H <;> linarith

private theorem dist_eq_sub {s : Set ℝ} (hγ : IsShortestOn γ s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≤ y) : dist (γ x) (γ y) = y - x := by
  rw [hγ x hx y hy, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]

private theorem continuousOn_two_mul_hav_dist {s : Set ℝ} (hγ : IsShortestOn γ s) (κ : ℝ) (z : X) :
    ContinuousOn (fun s => 2 * hav κ (dist z (γ s))) s := by
  have h1 : ContinuousOn γ s :=
    LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [hγ x hx y hy, NNReal.coe_one, one_mul, Real.dist_eq])
  exact ((continuous_hav κ).comp_continuousOn
    ((continuous_const.dist continuous_id).comp_continuousOn h1)).const_mul 2

/-- Triangles over short pieces of `γ` have perimeter less than `2π / √κ`. -/
private theorem exists_perimeter_lt {s : Set ℝ} (hγ : IsShortestOn γ s) (hs : s ∈ 𝓝 t)
    (ht : √κ * dist z (γ t) < π) : ∃ δ > 0, Ioo (t - δ) (t + δ) ⊆ s ∧
      ∀ x ∈ Ioo (t - δ) (t + δ), ∀ y ∈ Ioo (t - δ) (t + δ),
        √κ * (dist (γ x) (γ y) + dist (γ y) z + dist z (γ x)) < 2 * π := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.1 hs
  rw [Real.ball_eq_Ioo] at hsub
  set η := π - √κ * dist z (γ t)
  have hη : 0 < η := sub_pos.2 ht
  have hK : 0 < 4 * (√κ + 1) := by positivity
  refine ⟨min δ₁ (η / (4 * (√κ + 1))), lt_min hδ₁ (div_pos hη hK), ?_, ?_⟩
  · exact (Ioo_subset_Ioo (by linarith [min_le_left δ₁ (η / (4 * (√κ + 1)))])
      (by linarith [min_le_left δ₁ (η / (4 * (√κ + 1)))])).trans hsub
  · set δ := min δ₁ (η / (4 * (√κ + 1)))
    have hδ : δ * (4 * (√κ + 1)) ≤ η := (le_div_iff₀ hK).1 (min_le_right _ _)
    have hδ0 : 0 < δ := lt_min hδ₁ (div_pos hη hK)
    have hts : t ∈ s := mem_of_mem_nhds hs
    have hsub' : Ioo (t - δ) (t + δ) ⊆ s :=
      (Ioo_subset_Ioo (by linarith [min_le_left δ₁ (η / (4 * (√κ + 1)))])
        (by linarith [min_le_left δ₁ (η / (4 * (√κ + 1)))])).trans hsub
    intro x hx y hy
    have h1 : dist (γ x) (γ t) < δ := by
      rw [hγ x (hsub' hx) t hts, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h2 : dist (γ y) (γ t) < δ := by
      rw [hγ y (hsub' hy) t hts, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have h3 := dist_triangle_right (γ x) (γ y) (γ t)
    have h4 := dist_triangle (γ y) (γ t) z
    have h5 := dist_triangle_right z (γ x) (γ t)
    rw [dist_comm (γ t) z] at h4
    have h6 : dist (γ x) (γ y) + dist (γ y) z + dist z (γ x) ≤ 2 * dist z (γ t) + 4 * δ := by
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (sqrt_nonneg κ)
    have h8 : η = π - √κ * dist z (γ t) := rfl
    nlinarith

section Local

variable {s : Set ℝ}

/-- **The differential inequality for distances in spaces of curvature at least `κ`.** Let `γ` be a
shortest path in `U`, parametrized by arc length, and let `z ∈ U`. Then
`f t = 2 * hav κ (dist z (γ t))` satisfies `f'' + κ f ≤ 1` in the barrier sense at every interior
parameter `t` with `dist z (γ t) < π / √κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.barrierLE_two_mul_hav_dist (h : IsCBBOn κ U)
    (hγ : IsShortestOn γ s) (hs : s ∈ 𝓝 t) (hU : MapsTo γ s U) (hz : z ∈ U)
    (ht : √κ * dist z (γ t) < π) :
    BarrierLE (fun r => 2 * hav κ (dist z (γ r))) t
      (1 - κ * (2 * hav κ (dist z (γ t)))) := by
  obtain ⟨δ, hδ, hsub, hper⟩ := exists_perimeter_lt hγ hs ht
  refine barrierLE_of_threePoint hδ fun x hx y hy => ?_
  have hx' : x ∈ Ioo (t - δ) (t + δ) := ⟨hx.1, by linarith [hx.2]⟩
  have hy' : y ∈ Ioo (t - δ) (t + δ) := ⟨by linarith [hy.1], hy.2⟩
  have hts : t ∈ s := mem_of_mem_nhds hs
  have h1 := dist_eq_sub hγ (hsub hx') hts hx.2.le
  have h2 := dist_eq_sub hγ hts (hsub hy') hy.1.le
  have h3 := dist_eq_sub hγ (hsub hx') (hsub hy') (hx.2.trans hy.1).le
  have h4 := isModelTriangle_dist (hper x hx' y hy')
  rw [h3] at h4
  have h5 := h.le_dist (hU (hsub hx')) (hU (hsub hy')) hz (m := γ t) (by rw [h1, h2, h3]; ring)
    (hper x hx' y hy')
  rw [h1, h2] at h5
  exact (cevianDist_le_iff_threePoint h4 hx.2.le hy.1.le (hx.2.trans hy.1) dist_nonneg ht.le).1 h5

/-- **The differential inequality for distances in spaces of curvature at most `κ`.** Let `γ` be a
shortest path in `U`, parametrized by arc length, and let `z ∈ U`. Then
`f t = 2 * hav κ (dist z (γ t))` satisfies `f'' + κ f ≥ 1` in the barrier sense at every interior
parameter `t` with `dist z (γ t) < π / √κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.barrierGE_two_mul_hav_dist (h : IsCATOn κ U)
    (hγ : IsShortestOn γ s) (hs : s ∈ 𝓝 t) (hU : MapsTo γ s U) (hz : z ∈ U)
    (ht : √κ * dist z (γ t) < π) :
    BarrierGE (fun r => 2 * hav κ (dist z (γ r))) t
      (1 - κ * (2 * hav κ (dist z (γ t)))) := by
  obtain ⟨δ, hδ, hsub, hper⟩ := exists_perimeter_lt hγ hs ht
  refine barrierGE_of_threePoint hδ fun x hx y hy => ?_
  have hx' : x ∈ Ioo (t - δ) (t + δ) := ⟨hx.1, by linarith [hx.2]⟩
  have hy' : y ∈ Ioo (t - δ) (t + δ) := ⟨by linarith [hy.1], hy.2⟩
  have hts : t ∈ s := mem_of_mem_nhds hs
  have h1 := dist_eq_sub hγ (hsub hx') hts hx.2.le
  have h2 := dist_eq_sub hγ hts (hsub hy') hy.1.le
  have h3 := dist_eq_sub hγ (hsub hx') (hsub hy') (hx.2.trans hy.1).le
  have h4 := isModelTriangle_dist (hper x hx' y hy')
  rw [h3] at h4
  have h5 := h.dist_le (hU (hsub hx')) (hU (hsub hy')) hz (m := γ t) (by rw [h1, h2, h3]; ring)
    (hper x hx' y hy')
  rw [h1, h2] at h5
  exact (le_cevianDist_iff_threePoint h4 hx.2.le hy.1.le (hx.2.trans hy.1) dist_nonneg ht.le).1 h5

end Local

/-- In a triangle of perimeter less than `2π / √κ` the points of a side have distance less than
`π / √κ` from the opposite vertex. -/
theorem sqrt_mul_dist_lt_of_perimeter (hγ : IsShortestOn γ (Icc a b)) (ht : t ∈ Icc a b)
    (hper : √κ * (dist (γ a) (γ b) + dist (γ b) z + dist z (γ a)) < 2 * π) :
    √κ * dist z (γ t) < π := by
  have hab := ht.1.trans ht.2
  have h1 := dist_eq_sub hγ (left_mem_Icc.2 hab) ht ht.1
  have h2 := dist_eq_sub hγ ht (right_mem_Icc.2 hab) ht.2
  have h3 := dist_eq_sub hγ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h4 := dist_triangle z (γ a) (γ t)
  have h5 := dist_triangle_right z (γ t) (γ b)
  rw [dist_comm z (γ b)] at h5
  have h6 : 2 * dist z (γ t) ≤ dist (γ a) (γ b) + dist (γ b) z + dist z (γ a) := by linarith
  have := mul_le_mul_of_nonneg_left h6 (sqrt_nonneg κ)
  linarith

/-- **From the differential inequality to comparison triangles, lower bound.** Let `γ` be a shortest
path on `[a, b]`, parametrized by arc length, and let `z` be a point such that the triangle
`z, γ a, γ b` has perimeter less than `2π / √κ`. If `f t = 2 * hav κ (dist z (γ t))` satisfies
`f'' + κ f ≤ 1` in the barrier sense in `(a, b)`, then every point of the side `γ` is at least as
far from `z` as the corresponding point in the plane of curvature `κ`. -/
theorem cevianDist_le_dist_of_barrierLE (hγ : IsShortestOn γ (Icc a b))
    (hper : √κ * (dist (γ a) (γ b) + dist (γ b) z + dist z (γ a)) < 2 * π)
    (H : ∀ t ∈ Ioo a b, BarrierLE (fun r => 2 * hav κ (dist z (γ r))) t
      (1 - κ * (2 * hav κ (dist z (γ t))))) (ht : t ∈ Icc a b) :
    cevianDist κ (dist z (γ a)) (dist z (γ b)) (t - a) (b - t) ≤ dist z (γ t) := by
  have hab := ht.1.trans ht.2
  have h3 := dist_eq_sub hγ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h4 := isModelTriangle_dist hper
  rw [h3] at h4
  rcases hab.eq_or_lt with rfl | hab'
  · obtain rfl : a = t := le_antisymm ht.1 ht.2
    refine ((dist_eq_cevianDist_of_left (κ := κ) (x := γ a) (y := γ a) (z := z) (m := γ a)
      (by simp) hper (by simp)).symm.le).trans' (le_of_eq ?_)
    simp
  · refine (cevianDist_le_iff_threePoint h4 ht.1 ht.2 hab' dist_nonneg
      (sqrt_mul_dist_lt_of_perimeter hγ ht hper).le).2 ?_
    exact threePoint_le_of_barrierLE hab' h4.lt₂ (continuousOn_two_mul_hav_dist hγ κ z) H t ht

/-- **From the differential inequality to comparison triangles, upper bound.** Let `γ` be a shortest
path on `[a, b]`, parametrized by arc length, and let `z` be a point such that the triangle
`z, γ a, γ b` has perimeter less than `2π / √κ`. If `f t = 2 * hav κ (dist z (γ t))` satisfies
`f'' + κ f ≥ 1` in the barrier sense in `(a, b)`, then every point of the side `γ` is at most as
far from `z` as the corresponding point in the plane of curvature `κ`. -/
theorem dist_le_cevianDist_of_barrierGE (hγ : IsShortestOn γ (Icc a b))
    (hper : √κ * (dist (γ a) (γ b) + dist (γ b) z + dist z (γ a)) < 2 * π)
    (H : ∀ t ∈ Ioo a b, BarrierGE (fun r => 2 * hav κ (dist z (γ r))) t
      (1 - κ * (2 * hav κ (dist z (γ t))))) (ht : t ∈ Icc a b) :
    dist z (γ t) ≤ cevianDist κ (dist z (γ a)) (dist z (γ b)) (t - a) (b - t) := by
  have hab := ht.1.trans ht.2
  have h3 := dist_eq_sub hγ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h4 := isModelTriangle_dist hper
  rw [h3] at h4
  rcases hab.eq_or_lt with rfl | hab'
  · obtain rfl : a = t := le_antisymm ht.1 ht.2
    refine ((dist_eq_cevianDist_of_left (κ := κ) (x := γ a) (y := γ a) (z := z) (m := γ a)
      (by simp) hper (by simp)).le).trans (le_of_eq ?_)
    simp
  · refine (le_cevianDist_iff_threePoint h4 ht.1 ht.2 hab' dist_nonneg
      (sqrt_mul_dist_lt_of_perimeter hγ ht hper).le).2 ?_
    exact le_threePoint_of_barrierGE hab' h4.lt₂ (continuousOn_two_mul_hav_dist hγ κ z) H t ht

end TopComb.CurvatureComparison

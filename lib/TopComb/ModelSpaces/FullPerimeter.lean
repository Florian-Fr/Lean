module

public import TopComb.LengthSpaces.Geodesics
public import TopComb.LengthSpaces.CurvatureBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Triangles whose perimeter is the length of a great circle

Let `κ > 0`. The spaces of curvature at most `κ` or at least `κ` in the large, `IsCATSpace κ` and
`IsCBBSpace κ`, are defined by triangles of perimeter less than `2π / √κ`. If the sides of a
triangle are shorter than `π / √κ` and the perimeter is equal to `2π / √κ`, then the comparison
triangle is a great circle with three points. The comparison holds for these triangles also.

* `cevianDist_of_perimeter_eq`: the distance of a vertex of a great circle with three marked points
  from a point of the opposite side.
* `IsCATSpace.dist_le_of_perimeter_le`, `IsCBBSpace.le_dist_of_perimeter_le`: **the comparison for
  all triangles with sides shorter than `π / √κ` and perimeter at most `2π / √κ`** (D. Burago,
  Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.6.7).

For the lower bound let `m` be a point of the side `[x, y]`, and let `x'` run from `x` to `m`. As
long as `dist z x' = dist z x + dist x x'` the perimeter of `z, x', y` does not change. If this
holds until `m`, then `dist z m = dist z x + dist x m`. Otherwise there is a last such point, and
the comparison for the points after it gives the inequality in the limit.
-/

public section

open Real Set Filter TauCeti
open scoped Topology

namespace TopComb.ModelSpaces

open TopComb.LengthSpaces

variable {κ a b p q : ℝ}

private theorem sn_half_period_sub (hκ : 0 < κ) {r t : ℝ} (h : √κ * (r + t) = π) :
    curvatureSine κ r = curvatureSine κ t := by
  rw [curvatureSine_of_pos hκ, curvatureSine_of_pos hκ,
    show √κ * r = π - √κ * t by linarith, sin_pi_sub]

private theorem cs_period_sub (hκ : 0 < κ) {r t : ℝ} (h : √κ * (r + t) = 2 * π) :
    curvatureCosine κ r = curvatureCosine κ t := by
  rw [curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ,
    show √κ * r = 2 * π - √κ * t by linarith, cos_two_pi_sub]

private theorem hav_period_sub (hκ : 0 < κ) {r t : ℝ} (h : √κ * (r + t) = 2 * π) :
    hav κ r = hav κ t := by
  rw [hav_eq_div hκ.ne', hav_eq_div hκ.ne', cs_period_sub hκ h]

/-- **Three points on a great circle** of the sphere of curvature `κ > 0`, not in a half circle: the
distance of a vertex from a point of the opposite side is the length of the shorter arc. -/
theorem cevianDist_of_perimeter_eq (hκ : 0 < κ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : √κ * a < π)
    (hb : √κ * b < π) (hpq : √κ * (p + q) < π) (h : √κ * (a + (p + q) + b) = 2 * π) :
    cevianDist κ a b p q = min (a + p) (b + q) := by
  have hs := sqrt_pos.2 hκ
  have ha0 : 0 < a := by
    by_contra! h0
    nlinarith
  have hl0 : 0 < p + q := by
    by_contra! h0
    nlinarith
  have hb0 : 0 < b := by
    by_contra! h0
    nlinarith
  have e1 : curvatureSine κ ((b + a - (p + q)) / 2) = curvatureSine κ (p + q) :=
    sn_half_period_sub hκ (by linarith)
  have e2 : curvatureSine κ ((b - a + (p + q)) / 2) = curvatureSine κ a :=
    sn_half_period_sub hκ (by linarith)
  have s1 := sn_pos ha0 ha
  have s2 := sn_pos hl0 hpq
  have hav_eq : hav κ (a - p) + curvatureSine κ a * curvatureSine κ p * compHav κ a (p + q) b =
      hav κ (a + p) := by
    rw [compHav, e1, e2, mul_comm (curvatureSine κ (p + q)), div_self (mul_pos s1 s2).ne', mul_one,
      ← hav_add_sub_hav_sub]
    ring
  rw [cevianDist, hav_eq]
  rcases le_total (√κ * (a + p)) π with h1 | h1
  · rw [havInv_hav (by positivity) h1, min_eq_left]
    nlinarith
  · rw [hav_period_sub hκ (t := b + q) (by linarith), havInv_hav (by positivity) (by linarith),
      min_eq_right]
    nlinarith

variable {X : Type*} [PseudoMetricSpace X] {x y z m : X}

/-- **The comparison in a CAT(κ) space**, `κ > 0`, for all triangles with sides shorter than
`π / √κ` and perimeter at most `2π / √κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCATSpace.dist_le_of_perimeter_le [IsCATSpace κ X]
    (hκ : 0 < κ) (hm : dist x m + dist m y = dist x y) (hxy : √κ * dist x y < π)
    (hyz : √κ * dist y z < π) (hzx : √κ * dist z x < π)
    (h : √κ * (dist x y + dist y z + dist z x) ≤ 2 * π) :
    dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  rcases h.lt_or_eq with h | h
  · exact (IsCATSpace.isCATOn (κ := κ) univ).dist_le (mem_univ _) (mem_univ _) (mem_univ _) hm h
  · rw [cevianDist_of_perimeter_eq hκ dist_nonneg dist_nonneg hzx (by rwa [dist_comm]) (by rwa [hm])
      (by rw [hm, dist_comm z y, ← h]; ring)]
    refine le_min (dist_triangle z x m) ?_
    rw [dist_comm m y]
    exact dist_triangle z y m

/-- **The comparison in a CBB(κ) space**, `κ > 0`, for all triangles with sides shorter than
`π / √κ` and perimeter at most `2π / √κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCBBSpace.le_dist_of_perimeter_le [IsCBBSpace κ X]
    (hκ : 0 < κ) (hm : dist x m + dist m y = dist x y) (hxy : √κ * dist x y < π)
    (hyz : √κ * dist y z < π) (hzx : √κ * dist z x < π)
    (h : √κ * (dist x y + dist y z + dist z x) ≤ 2 * π) :
    cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) ≤ dist z m := by
  have hB := IsCBBSpace.isCBBOn (κ := κ) (univ : Set X)
  rcases h.lt_or_eq with h | h
  · exact hB.le_dist (mem_univ _) (mem_univ _) (mem_univ _) hm h
  rw [cevianDist_of_perimeter_eq hκ dist_nonneg dist_nonneg hzx (by rwa [dist_comm]) (by rwa [hm])
    (by rw [hm, dist_comm z y, ← h]; ring)]
  have hs := sqrt_pos.2 hκ
  have hxm : √κ * dist x m < π :=
    (mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := m) (y := y)]) hs.le).trans_lt hxy
  obtain ⟨τ, hτ⟩ := hB.exists_isGeodesicSegment (mem_univ x) (mem_univ m) hxm
  obtain ⟨γ, hγ, h0, h1⟩ : ∃ γ : ℝ → X, IsShortestOn γ (Icc 0 (dist x m)) ∧ γ 0 = x ∧
      dist (γ (dist x m)) m = 0 := by
    refine ⟨_, hτ.isShortestOn, by simp [hτ.source], ?_⟩
    rcases (dist_nonneg (x := x) (y := m)).eq_or_lt with h2 | h2
    · simp only [← h2, div_zero, hτ.source]
    · simp only [div_self h2.ne', hτ.target, dist_self]
  generalize hP : dist x m = P at *
  have hP0 : 0 ≤ P := by rw [← hP]; exact dist_nonneg
  have dxt {t : ℝ} (ht : t ∈ Icc 0 P) : dist x (γ t) = t := by
    rw [← h0, hγ 0 ⟨le_rfl, hP0⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have dtm {t : ℝ} (ht : t ∈ Icc 0 P) : dist (γ t) m = P - t := by
    have h2 := hγ t ht P ⟨hP0, le_rfl⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h2
    have h3 := dist_triangle (γ t) (γ P) m
    have h4 := dist_triangle (γ t) m (γ P)
    rw [dist_comm m] at h4
    linarith
  have dty {t : ℝ} (ht : t ∈ Icc 0 P) : dist (γ t) y = P - t + dist m y := by
    have h2 := dist_triangle (γ t) m y
    have h3 := dist_triangle x (γ t) y
    rw [dtm ht] at h2
    rw [dxt ht] at h3
    linarith
  rw [min_le_iff]
  by_contra! hlt
  have hzm : √κ * dist z m < π := by
    rw [← hm, dist_comm y z] at h
    nlinarith
  -- The decrease of the perimeter.
  let F (t : ℝ) : ℝ := dist z x + t - dist z (γ t)
  have hγc : ContinuousOn γ (Icc 0 P) := by
    refine LipschitzOnWith.continuousOn (K := 1)
      (LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_)
    rw [hγ t ht u hu, NNReal.coe_one, one_mul, Real.dist_eq]
  have hdc : ContinuousOn (fun t => dist z (γ t)) (Icc 0 P) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγc
  have hF : ContinuousOn F (Icc 0 P) :=
    (by fun_prop : ContinuousOn (fun t => dist z x + t) _).sub hdc
  have hF0 {t : ℝ} (ht : t ∈ Icc 0 P) : 0 ≤ F t := by
    have := dist_triangle z x (γ t)
    rw [dxt ht] at this
    simp only [F]
    linarith
  have hS : IsCompact (Icc 0 P ∩ F ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t₀, ⟨ht₀, hFt⟩, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, hP0⟩, by simp [F, h0]⟩
  have hd₀ : dist z (γ t₀) = dist z x + t₀ := by
    have : dist z x + t₀ - dist z (γ t₀) = 0 := hFt
    linarith
  rcases ht₀.2.eq_or_lt with rfl | hlt₀
  · have := dist_triangle z m (γ t₀)
    rw [dist_comm m, h1] at this
    linarith [hlt.1]
  -- The comparison for the points after the last one.
  have key : ∀ᶠ t in 𝓝[>] t₀, curvatureSine κ (P - t + dist m y) * curvatureCosine κ (dist z m) ≤
      curvatureSine κ (dist m y) * curvatureCosine κ (dist z (γ t)) +
        curvatureSine κ (P - t) * curvatureCosine κ (dist z y) := by
    filter_upwards [Ioo_mem_nhdsGT hlt₀] with t ht
    have ht' : t ∈ Icc 0 P := ⟨ht₀.1.trans ht.1.le, ht.2.le⟩
    have hFp : 0 < F t := (hF0 ht').lt_of_ne fun h2 => (hmax ⟨ht', h2.symm⟩).not_gt ht.1
    have hm' : dist (γ t) m + dist m y = dist (γ t) y := by rw [dtm ht', dty ht']
    have hper : √κ * (dist (γ t) y + dist y z + dist z (γ t)) < 2 * π := by
      rw [← h, ← hm, dty ht']
      refine mul_lt_mul_of_pos_left ?_ hs
      simp only [F] at hFp
      linarith
    have hT := isModelTriangle_dist_add hm' hper
    have hc := hB.le_dist (mem_univ _) (mem_univ _) (mem_univ z) hm' hper
    have h2 := hav_le_hav (cevianDist_nonneg _ _ _ _ _) hc hzm.le
    have h3 := hT.stewart_cs dist_nonneg dist_nonneg
    rw [dtm ht'] at h2 h3 hT
    rw [← h3]
    have h4 : 0 ≤ curvatureSine κ (P - t + dist m y) := sn_nonneg hT.nonneg₂ hT.lt₂.le
    refine mul_le_mul_of_nonneg_left ?_ h4
    have h5 := mul_le_mul_of_nonneg_left h2 hκ.le
    rw [mul_hav, mul_hav] at h5
    linarith
  have hlim : curvatureSine κ (P - t₀ + dist m y) * curvatureCosine κ (dist z m) ≤
      curvatureSine κ (dist m y) * curvatureCosine κ (dist z (γ t₀)) +
        curvatureSine κ (P - t₀) * curvatureCosine κ (dist z y) := by
    have hsn := (contDiff_curvatureSine κ).continuous
    have hcs := (contDiff_curvatureCosine κ).continuous
    have hd : Tendsto (fun t => dist z (γ t)) (𝓝[>] t₀) (𝓝 (dist z (γ t₀))) :=
      (hdc t₀ ht₀).mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hlt₀)
        fun t ht => ⟨ht₀.1.trans ht.1.le, ht.2.le⟩))
    have hc1 : Continuous fun t : ℝ =>
        curvatureSine κ (P - t + dist m y) * curvatureCosine κ (dist z m) := by fun_prop
    have hc2 : Continuous fun t : ℝ => curvatureSine κ (P - t) * curvatureCosine κ (dist z y) := by
      fun_prop
    exact le_of_tendsto_of_tendsto ((hc1.tendsto t₀).mono_left nhdsWithin_le_nhds)
      ((((hcs.tendsto _).comp hd).const_mul _).add
        ((hc2.tendsto t₀).mono_left nhdsWithin_le_nhds)) key
  rw [hd₀, cs_period_sub hκ (r := dist z y) (t := dist z x + t₀ + (P - t₀ + dist m y))
    (by rw [← h, ← hm, dist_comm y z]; ring)] at hlim
  have hid : curvatureSine κ (dist m y) * curvatureCosine κ (dist z x + t₀) +
      curvatureSine κ (P - t₀) * curvatureCosine κ (dist z x + t₀ + (P - t₀ + dist m y)) =
      curvatureSine κ (P - t₀ + dist m y) * curvatureCosine κ (dist z x + P) := by
    rw [show dist z x + P = dist z x + t₀ + (P - t₀) by ring]
    generalize dist z x + t₀ = A
    generalize P - t₀ = r
    simp only [cs_add, sn_add]
    linear_combination (-(curvatureSine κ (dist m y) * curvatureCosine κ A)) *
      curvatureCosine_sq_add_mul_curvatureSine_sq κ r
  rw [hid] at hlim
  have hpos : 0 < curvatureSine κ (P - t₀ + dist m y) := by
    refine sn_pos (by linarith [dist_nonneg (x := m) (y := y)]) ?_
    refine (mul_le_mul_of_nonneg_left ?_ hs.le).trans_lt hxy
    rw [← hm]
    linarith [ht₀.1]
  have hcos := le_of_mul_le_mul_left hlim hpos
  have hcontra {r : ℝ} (h1 : dist z m < r) (h2 : √κ * r ≤ π)
      (h3 : curvatureCosine κ (dist z m) ≤ curvatureCosine κ r) : False := by
    have h4 := mul_lt_mul_of_pos_left (hav_lt_hav dist_nonneg h1 h2) hκ
    rw [mul_hav, mul_hav] at h4
    linarith
  have hsum : √κ * (dist z x + P + (dist z y + dist m y)) = 2 * π := by
    rw [← h, ← hm, dist_comm y z]; ring
  rcases le_total (√κ * (dist z x + P)) π with h2 | h2
  · exact hcontra hlt.1 h2 hcos
  · rw [cs_period_sub hκ hsum] at hcos
    exact hcontra hlt.2 (by linarith) hcos

end TopComb.ModelSpaces

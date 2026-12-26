module

public import TopComb.Strainers.LinearApproximation
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A pair of almost opposite points replaces a shortest path

Let `(a, b)` be a pair of points of an Alexandrov space whose comparison angle at `p` is larger than
`π - ε`. For points `x ≠ y` near `p` the comparison angles at `x` for `a`, `y` and for `b`, `y` have
a sum in `(π - ε, π + ε)`, as for adjacent angles (`eventually_abs_pointAngle_add_sub_pi_lt_of_lt`).
Hence the angles between shortest paths are close to the comparison angles
(`upperAngle_sub_pointAngle_lt`). If `(u, v)` is a second such pair near `p`, and `u`, `v` have
almost the same distance from `a`, then the two pairs are almost orthogonal (`eventually_isCross`).

These are Lemmas 10.8.13 and 10.8.14 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, in a neighbourhood of a point and for all bounds `κ`. For `κ = 0` the module
`TopComb.Strainers.PlaneEstimates` contains the explicit forms.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Strainers

variable {X : Type*} [MetricSpace X] {κ ε : ℝ} [H : IsAlexandrov κ X]

/-- The upper bound for the sum of two angles in the presence of a pair of almost opposite points:
the quadruple condition. -/
theorem pointAngle_add_lt {p a b : X} (h : π - ε < pointAngle κ p a b) (q : X) :
    pointAngle κ p a q + pointAngle κ p b q < π + ε := by
  linarith [pointAngle_add_add_le (κ := κ) p a b q]

/-- **Adjacent comparison angles.** If the comparison angle at `p` for `a` and `b` is larger than
`π - ε`, then for all points `x ≠ y` near `p` the comparison angles at `x` for `a`, `y` and for `b`,
`y` have a sum in `(π - ε, π + ε)`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Lemma 10.8.13.) -/
theorem eventually_abs_pointAngle_add_sub_pi_lt_of_lt {p a b : X} (hε : ε ≤ π)
    (h : π - ε < pointAngle κ p a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, x ≠ y →
      |pointAngle κ x a y + pointAngle κ x b y - π| < ε := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between h
  have h1 : 0 < pointAngle κ p a b := by linarith
  have h2 : 0 < pointAngle κ p b a := by rwa [pointAngle_comm]
  have hη : 0 < (δ - (π - ε)) / 3 := by linarith
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 (eventually_lt_pointAngle tendsto_id
    tendsto_const_nhds tendsto_const_nhds hδ')
  filter_upwards [eventually_abs_pointAngle_add_sub_pi_lt (pos_of_pointAngle_pos h1)
    (lt_pi_of_pointAngle_pos h1) hη, eventually_abs_pointAngle_add_sub_pi_lt
    (pos_of_pointAngle_pos h2) (lt_pi_of_pointAngle_pos h2) hη, Ioo_mem_nhdsGT hρ]
    with r ha hb hr x hx y hy hxy
  have ka := abs_lt.1 (ha x hx y hy hxy)
  have kb := abs_lt.1 (hb x hx y hy hxy)
  have kx := hρ' ((Metric.mem_ball.1 hx).trans hr.2)
  have ky := hρ' ((Metric.mem_ball.1 hy).trans hr.2)
  simp only [id] at kx ky
  have qx := pointAngle_add_add_le (κ := κ) x a b y
  have qy := pointAngle_add_add_le (κ := κ) y a b x
  rw [pointAngle_comm κ x a y, pointAngle_comm κ x b y] at *
  rw [pointAngle_comm κ y a x, pointAngle_comm κ y b x] at *
  rw [abs_lt]
  constructor <;> linarith

/-- **Angles are close to comparison angles** in the presence of a pair of almost opposite points
`a`, `b`: if the comparison angles at `p` for `a`, `q` and `b`, `q` have a sum larger than `π - ε`,
then the angle between shortest paths from `p` to `a` and to `q` exceeds the comparison angle by
less than `2 ε`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma
10.8.13, second part.) -/
theorem upperAngle_sub_pointAngle_lt {p a b q : X} (hab : π - ε < pointAngle κ p a b)
    (hq : π - ε < pointAngle κ p a q + pointAngle κ p b q) (hpa : a ≠ p) (hpb : b ≠ p) (hpq : q ≠ p)
    {α β σ : ℝ → X} (hα : IsShortestOn α (Icc 0 (dist p a)))
    (hβ : IsShortestOn β (Icc 0 (dist p b))) (hσ : IsShortestOn σ (Icc 0 (dist p q)))
    (hα0 : α 0 = p) (hβ0 : β 0 = p) (hσ0 : σ 0 = p) (hαa : α (dist p a) = a)
    (hβb : β (dist p b) = b) (hσq : σ (dist p q) = q) :
    upperAngle α σ - pointAngle κ p a q ∈ Ico 0 (2 * ε) := by
  have h1 := H.compAngle_le_upperAngle dist_nonneg dist_nonneg hα hβ (hα0.trans hβ0.symm)
  have h2 := H.compAngle_le_upperAngle dist_nonneg dist_nonneg hα hσ (hα0.trans hσ0.symm)
  have h3 := H.compAngle_le_upperAngle dist_nonneg dist_nonneg hβ hσ (hβ0.trans hσ0.symm)
  rw [hαa, hβb] at h1
  rw [hαa, hσq] at h2
  rw [hβb, hσq] at h3
  have h4 := CurvatureGE.upperAngle_add_add_le (κ := κ) (dist_pos.2 hpa.symm) (dist_pos.2 hpb.symm)
    (dist_pos.2 hpq.symm) hα hβ hσ (hα0.trans hβ0.symm) (hα0.trans hσ0.symm)
  have h5 : upperAngle σ α = upperAngle α σ := upperAngle_comm _ _
  constructor <;> linarith

/-- The angular part of the criterion for two almost orthogonal pairs: it is enough to exclude the
configurations in which one of `u`, `v` has a small angle with `a` and the other one a large
angle. -/
theorem isCross_of_not {p a b u v : X} (hab : π - ε < pointAngle κ p a b)
    (huv : π - ε < pointAngle κ p u v) (hu : π - ε < pointAngle κ p a u + pointAngle κ p b u)
    (hv : π - ε < pointAngle κ p a v + pointAngle κ p b v)
    (h : ¬ (pointAngle κ p a u ≤ π / 2 - 8 * ε ∧ π / 2 + 5 * ε ≤ pointAngle κ p a v))
    (h' : ¬ (pointAngle κ p a v ≤ π / 2 - 8 * ε ∧ π / 2 + 5 * ε ≤ pointAngle κ p a u)) :
    IsCross κ ε p a b u v := by
  have h1 := pointAngle_add_lt hab u
  have h2 := pointAngle_add_lt hab v
  have h3 := pointAngle_add_add_le (κ := κ) p a u v
  have h4 := pointAngle_add_add_le (κ := κ) p b u v
  have hε : 0 < ε := by linarith [compAngle_le_pi κ (dist p a) (dist p b) (dist a b)]
  have h5 : π / 2 - 8 * ε < pointAngle κ p a u := by
    by_contra! h5
    exact h ⟨h5, by linarith⟩
  have h6 : π / 2 - 8 * ε < pointAngle κ p a v := by
    by_contra! h6
    exact h' ⟨h6, by linarith⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

omit H in
/-- `sin (5 ε) ≥ 3 ε` for `ε ≤ π / 10`. -/
theorem three_mul_le_sin {ε : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ π / 10) : 3 * ε ≤ sin (5 * ε) := by
  refine le_trans ?_ (mul_le_sin (by linarith) (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
  nlinarith [pi_lt_d2]

/-- **Two almost orthogonal pairs.** Let the comparison angle at `p` for `a` and `b` be larger than
`π - ε`. For points `x`, `u`, `v` near `p` such that the comparison angle at `x` for `u` and `v` is
larger than `π - ε`, and the distances of `u` and `v` from `a` differ by at most `2 ε * dist u v`,
the pairs `(a, b)` and `(u, v)` are almost orthogonal at `x`. (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Lemma 10.8.14.) -/
theorem eventually_isCross {p a b : X} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (h : π - ε < pointAngle κ p a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ u ∈ Metric.ball p r, ∀ v ∈ Metric.ball p r,
      π - ε < pointAngle κ x u v → |dist u a - dist v a| ≤ 2 * ε * dist u v →
        IsCross κ ε x a b u v := by
  have hπ := two_le_pi
  have h1 : 0 < pointAngle κ p a b := by linarith
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 (eventually_lt_pointAngle tendsto_id
    tendsto_const_nhds tendsto_const_nhds h)
  filter_upwards [eventually_abs_pointAngle_add_sub_pi_lt_of_lt (by linarith) h,
    eventually_abs_dist_sub_le (pos_of_pointAngle_pos h1) (lt_pi_of_pointAngle_pos h1)
    (half_pos hε0), Ioo_mem_nhdsGT hρ] with r hr hr' hrρ x hx u hu v hv huv hd
  have h0 : 0 < pointAngle κ x u v := by linarith
  have hxu : x ≠ u := dist_pos.1 (pos_of_pointAngle_pos h0)
  have hxv : x ≠ v := dist_pos.1 (pos_of_pointAngle_pos (a := v) (b := u)
    (by rw [pointAngle_comm]; exact h0))
  have key {u v : X} (hu : u ∈ Metric.ball p r) (hv : v ∈ Metric.ball p r) (hxu : x ≠ u)
      (hxv : x ≠ v) (hd : |dist u a - dist v a| ≤ 2 * ε * dist u v) :
      ¬ (pointAngle κ x a u ≤ π / 2 - 8 * ε ∧ π / 2 + 5 * ε ≤ pointAngle κ x a v) := by
    rintro ⟨k1, k2⟩
    have m1 := (abs_le.1 (hr' x hx u hu hxu)).2
    have m2 := (abs_le.1 (hr' x hx v hv hxv)).1
    have hs := three_mul_le_sin hε0.le (by linarith)
    have c1 : sin (5 * ε) ≤ cos (pointAngle κ x u a) := by
      rw [← cos_pi_div_two_sub, pointAngle_comm]
      exact cos_le_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _) (by linarith) (by linarith)
    have c2 : cos (pointAngle κ x v a) ≤ -sin (5 * ε) := by
      rw [← cos_add_pi_div_two, pointAngle_comm]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (compAngle_le_pi _ _ _ _) (by linarith)
    have d1 := dist_pos.2 hxu
    have d2 := dist_pos.2 hxv
    have d3 := dist_triangle_left u v x
    have e1 := mul_le_mul_of_nonneg_left (hs.trans c1) d1.le
    have e2 := mul_le_mul_of_nonneg_left (c2.trans (neg_le_neg hs)) d2.le
    have e3 := (abs_le.1 hd).1
    have e4 := mul_le_mul_of_nonneg_left d3 hε0.le
    have e5 := mul_pos hε0 (add_pos d1 d2)
    linarith
  have hab : π - ε < pointAngle κ x a b := hρ' ((Metric.mem_ball.1 hx).trans hrρ.2)
  have s1 := (abs_lt.1 (hr x hx u hu hxu)).1
  have s2 := (abs_lt.1 (hr x hx v hv hxv)).1
  exact isCross_of_not hab huv (by linarith) (by linarith) (key hu hv hxu hxv hd)
    (key hv hu hxv hxu (by rwa [abs_sub_comm, dist_comm v u]))

end TopComb.Strainers

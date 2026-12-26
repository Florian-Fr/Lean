module

public import TopComb.AlexandrovSpaces.Conditions
public import TopComb.MetricCones.ShortestPaths
import TopComb.AlexandrovSpaces.Submetries

/-!
# The quadruple condition and configurations in the model plane

Let `p`, `a`, `b`, `c` be points of a metric space such that the three comparison angles at `p` have
sum at most `2π`. Then there are points `p'`, `a'`, `b'`, `c'` of the plane of curvature `κ` with
the same distances from `p'` and with `d(a, b) ≤ d(a', b')`, `d(b, c) ≤ d(b', c')` and
`d(c, a) ≤ d(c', a')` (`exists_comparison_configuration`): increase the angles until the sum is
`2π`. Conversely, such a configuration in any space with the quadruple condition implies the
quadruple condition for `p`, `a`, `b`, `c` (`quadruple_of_configuration`). In this form the
condition contains no angles, and is inherited by constructions in which distances depend
monotonically on other distances, for example cones.

The plane of curvature `κ` is `KCone κ (AngSphere ℂ)`, with `p'` as origin.

`le_sideDist_of_compAngle_le` bounds a distance by the third side of a model triangle; there the
perimeter may be equal to `2π / √κ`.
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.AlexandrovSpaces TopComb.Discontinuity

namespace TopComb.AlexandrovCones

variable {κ a b c θ : ℝ}

/-- If the comparison angle between the sides `a` and `b` is at most `θ`, then the opposite side `c`
is at most the third side of the model triangle with the angle `θ`. The perimeter may be equal to
`2π / √κ`, and the sides `a` and `b` may have length `0` or `π / √κ`. -/
theorem le_sideDist_of_compAngle_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : √κ * a ≤ π)
    (hb' : √κ * b ≤ π) (hc' : √κ * c ≤ π) (h₃ : c ≤ a + b)
    (hp : √κ * (a + b + c) ≤ 2 * π) (h0 : 0 ≤ θ) (hθ : θ ≤ π) (h : compAngle κ a b c ≤ θ) :
    c ≤ sideDist κ a b θ := by
  -- the case of the angle `π`
  have hπ : c ≤ sideDist κ a b π := by
    rcases le_total (√κ * (a + b)) π with h4 | h4
    · rwa [sideDist_pi ha ha' hb hb' h4]
    · have hκ : 0 < κ := by
        by_contra! hκ
        rw [sqrt_eq_zero_of_nonpos hκ, zero_mul] at h4
        linarith [pi_pos]
      have hs := sqrt_pos.2 hκ
      rw [sideDist_pi_of_pi_le hκ ha' hb' h4, le_sub_iff_add_le, ← mul_div_assoc,
        le_div_iff₀' hs]
      linarith
  rcases hθ.eq_or_lt with rfl | hlt
  · exact hπ
  rw [← hav_le_hav_iff hc (sideDist_nonneg _ _ _ _) hc' (sqrt_mul_sideDist_le _ _ _ _),
    hav_sideDist ha ha' hb hb']
  rw [← hav_le_hav_iff hc (sideDist_nonneg _ _ _ _) hc' (sqrt_mul_sideDist_le _ _ _ _),
    hav_sideDist ha ha' hb hb'] at hπ
  rcases (sn_nonneg ha ha').eq_or_lt with hsa | hsa
  · simpa [← hsa] using hπ
  rcases (sn_nonneg hb hb').eq_or_lt with hsb | hsb
  · simpa [← hsb] using hπ
  have h1 := compHav_mul (c := c) hsa.ne' hsb.ne'
  have h2 : cos θ ≤ 1 - 2 * compHav κ a b c := by
    rw [compAngle] at h
    by_contra! hcon
    rcases le_total (-1) (1 - 2 * compHav κ a b c) with h5 | h5
    · have h6 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hθ h
      rw [cos_arccos h5 (hcon.le.trans (cos_le_one _))] at h6
      linarith
    · rw [arccos_of_le_neg_one h5] at h
      linarith
  have h3 : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
    have h4 := cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h4
    linarith [sin_sq_add_cos_sq (θ / 2)]
  rw [h3]
  nlinarith [mul_pos hsa hsb]

/-- Three angles with sum at most `2π` can be increased to angles with sum `2π`. -/
private theorem exists_angles {α β γ : ℝ} (hγ : 0 ≤ γ) (hα' : α ≤ π)
    (hβ' : β ≤ π) (hγ' : γ ≤ π) (h : α + β + γ ≤ 2 * π) :
    ∃ α' β' γ', α ≤ α' ∧ α' ≤ π ∧ β ≤ β' ∧ β' ≤ π ∧ γ ≤ γ' ∧ γ' ≤ π ∧ α' + β' + γ' = 2 * π := by
  rcases le_total (2 * π - β - γ) π with h1 | h1
  · exact ⟨2 * π - β - γ, β, γ, by linarith, h1, le_rfl, hβ', le_rfl, hγ', by ring⟩
  · exact ⟨π, π - γ, γ, hα', le_rfl, by linarith, by linarith, le_rfl, hγ', by ring⟩

private theorem circlePoint_sub_two_pi (u : ℝ) : circlePoint (u - 2 * π) = circlePoint u := by
  refine Subtype.ext ?_
  rw [coe_circlePoint, coe_circlePoint, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

/-- Three points of the unit circle with given distances of sum `2π`. -/
private theorem exists_circlePoints {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : α ≤ π)
    (hβ' : β ≤ π) (hγ' : γ ≤ π) (h : α + β + γ = 2 * π) :
    ∃ x y z : AngSphere ℂ, dist x y = α ∧ dist y z = β ∧ dist z x = γ := by
  refine ⟨circlePoint 0, circlePoint α, circlePoint (α + β), ?_, ?_, ?_⟩
  · have : |0 - α| = α := by rw [zero_sub, abs_neg, abs_of_nonneg hα]
    rw [dist_circlePoint, this]
    rwa [this]
  · have : |α - (α + β)| = β := by rw [abs_of_nonpos] <;> linarith
    rw [dist_circlePoint, this]
    rwa [this]
  · have : |α + β - 2 * π - 0| = γ := by rw [abs_of_nonpos] <;> linarith
    rw [← circlePoint_sub_two_pi, dist_circlePoint, this]
    rwa [this]

section Space

variable {X : Type*} [MetricSpace X]

/-- **Comparison configurations in the model plane.** Let the three comparison angles at `p` for the
points `a`, `b`, `c` have sum at most `2π`; for `κ > 0` let the distances be at most `π / √κ` and
the perimeters of the three triangles at `p` be at most `2π / √κ`. Then there are points of the
plane of curvature `κ` with the same distances from the first point, and with mutual distances at
least as large as those of `a`, `b`, `c`. -/
theorem exists_comparison_configuration {p a b c : X} (hd : ∀ x y : X, √κ * dist x y ≤ π)
    (hab : √κ * (dist p a + dist p b + dist a b) ≤ 2 * π)
    (hbc : √κ * (dist p b + dist p c + dist b c) ≤ 2 * π)
    (hca : √κ * (dist p c + dist p a + dist c a) ≤ 2 * π)
    (h : compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c)
      (dist b c) + compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π) :
    ∃ p' a' b' c' : KCone κ (AngSphere ℂ), dist p' a' = dist p a ∧ dist p' b' = dist p b ∧
      dist p' c' = dist p c ∧ dist a b ≤ dist a' b' ∧ dist b c ≤ dist b' c' ∧
      dist c a ≤ dist c' a' := by
  obtain ⟨α, β, γ, h1, h1', h2, h2', h3, h3', hs⟩ := exists_angles (compAngle_nonneg _ _ _ _)
    (compAngle_le_pi _ _ _ _) (compAngle_le_pi _ _ _ _) (compAngle_le_pi _ _ _ _) h
  have h1o := (compAngle_nonneg _ _ _ _).trans h1
  have h2o := (compAngle_nonneg _ _ _ _).trans h2
  obtain ⟨x, y, z, hxy, hyz, hzx⟩ := exists_circlePoints h1o h2o h1' h2' h3' hs
  have key {u v : X} {ξ η : AngSphere ℂ} (hp : √κ * (dist p u + dist p v + dist u v) ≤ 2 * π)
      (hle : compAngle κ (dist p u) (dist p v) (dist u v) ≤ dist ξ η) (hπ : dist ξ η ≤ π) :
      dist u v ≤ dist (mk κ (dist p u) ξ) (mk κ (dist p v) η) := by
    rw [dist_mk_mk dist_nonneg (hd _ _) dist_nonneg (hd _ _), angDist_angSphere]
    exact le_sideDist_of_compAngle_le dist_nonneg dist_nonneg dist_nonneg (hd _ _) (hd _ _)
      (hd _ _) (dist_triangle_left _ _ _) hp dist_nonneg hπ hle
  exact ⟨apex, mk κ (dist p a) x, mk κ (dist p b) y, mk κ (dist p c) z,
    radius_mk dist_nonneg (hd _ _) _, radius_mk dist_nonneg (hd _ _) _,
    radius_mk dist_nonneg (hd _ _) _, key hab (by rwa [hxy]) (by rwa [hxy]),
    key hbc (by rwa [hyz]) (by rwa [hyz]), key hca (by rwa [hzx]) (by rwa [hzx])⟩

/-- **The quadruple condition from a configuration in another space.** If a space `M`, for example
an Alexandrov space, satisfies the quadruple condition at the point `p'` for `a'`, `b'`, `c'`, and
the points `p`, `a`, `b`, `c` of `X` have the same distances from `p` and mutual distances that are
not larger, then they satisfy the quadruple condition. -/
theorem quadruple_of_configuration {M : Type*} [MetricSpace M] {p a b c : X} {p' a' b' c' : M}
    (hd : ∀ x y : M, √κ * dist x y ≤ π) (ha : dist p' a' = dist p a) (hb : dist p' b' = dist p b)
    (hc : dist p' c' = dist p c) (hab : dist a b ≤ dist a' b') (hbc : dist b c ≤ dist b' c')
    (hca : dist c a ≤ dist c' a')
    (h : compAngle κ (dist p' a') (dist p' b') (dist a' b') + compAngle κ (dist p' b') (dist p' c')
      (dist b' c') + compAngle κ (dist p' c') (dist p' a') (dist c' a') ≤ 2 * π) :
    compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
      compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π := by
  have key {u v : X} {u' v' : M} (hu : dist p' u' = dist p u) (hv : dist p' v' = dist p v)
      (huv : dist u v ≤ dist u' v') : compAngle κ (dist p u) (dist p v) (dist u v) ≤
        compAngle κ (dist p' u') (dist p' v') (dist u' v') := by
    rw [hu, hv]
    rcases (sn_nonneg dist_nonneg (hu ▸ hd p' u')).eq_or_lt with h1 | h1
    · simp [compAngle, compHav_of_sn_eq_zero_left h1.symm]
    rcases (sn_nonneg dist_nonneg (hv ▸ hd p' v')).eq_or_lt with h2 | h2
    · simp [compAngle, compHav_of_sn_eq_zero_right h2.symm]
    exact compAngle_le_compAngle_of_le h1 h2 dist_nonneg huv (hd _ _)
  linarith [key ha hb hab, key hb hc hbc, key hc ha hca]

end Space

end TopComb.AlexandrovCones

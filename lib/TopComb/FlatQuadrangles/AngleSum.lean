module

public import TopComb.NormalBalls.AngleInequalities

/-!
# The sum of the angles of a quadrangle in nonpositive curvature

The angles of triangles at a common vertex satisfy the triangle inequality
(`IsNormalRegion.vertexAngle_le_add`). Together with the inequality for the sum of the angles of a
triangle this shows that the sum of the angles of a quadrangle in a CAT(0) space is at most `2π`
(`IsNormalRegion.angle_sum_quadrangle_le`). In the case of equality the diagonal `a c` divides the
angles at `a` and `c`, and the angles of the triangles `a b c` and `a d c` are equal to the
comparison angles (`IsNormalRegion.angle_eq_of_angle_sum_quadrangle`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), the first part
of the proof of Lemma 9.2.30.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.NormalBalls

namespace TopComb.FlatQuadrangles

variable {X : Type*} [MetricSpace X] {κ : ℝ} {U : Set X} {a b c d : X}

/-- **The triangle inequality for the angles at a vertex** `a` of a normal region. -/
theorem _root_.TopComb.NormalBalls.IsNormalRegion.vertexAngle_le_add (hU : IsNormalRegion κ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    vertexAngle a b d ≤ vertexAngle a b c + vertexAngle a c d := by
  obtain ⟨γ, hγ⟩ := hU.exists_isGeodesicSegment ha hb
  obtain ⟨η, hη⟩ := hU.exists_isGeodesicSegment ha hc
  obtain ⟨σ, hσ⟩ := hU.exists_isGeodesicSegment ha hd
  obtain ⟨γ, g1, g2, g3, -⟩ := exists_isShortestOn hγ
  obtain ⟨η, e1, e2, e3, -⟩ := exists_isShortestOn hη
  obtain ⟨σ, s1, s2, s3, -⟩ := exists_isShortestOn hσ
  have hab := dist_pos.2 hab
  have hac := dist_pos.2 hac
  have had := dist_pos.2 had
  rw [hU.vertexAngle_eq_upperAngle ha hb hd g1 hab g2 g3 s1 had s2 s3,
    hU.vertexAngle_eq_upperAngle ha hb hc g1 hab g2 g3 e1 hac e2 e3,
    hU.vertexAngle_eq_upperAngle ha hc hd e1 hac e2 e3 s1 had s2 s3]
  exact upperAngle_le_add hab hac had g1 e1 s1 (g2.trans e2.symm) (e2.trans s2.symm)

/-- The angle between a shortest path and itself is zero. -/
theorem _root_.TopComb.NormalBalls.IsNormalRegion.vertexAngle_self (hU : IsNormalRegion κ U)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) : vertexAngle a b b = 0 := by
  refine le_antisymm ?_ (hU.vertexAngle_mem_Icc ha hb hb hab hab).1
  refine (hU.vertexAngle_le ha hb hb hab hab ?_).trans_eq ?_
  · have := hU.sqrt_mul_dist_lt ha hb
    rw [dist_self, dist_comm b a]
    linarith
  · have := compAngle_abs_sub (κ := κ) (s := dist a b) (t := dist a b)
    rw [sub_self, abs_zero] at this
    rw [dist_self, this]

/-- **The sum of the angles of a quadrangle in nonpositive curvature is at most `2π`** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 9.2.30). Consecutive vertices are
different; opposite vertices may coincide. -/
theorem _root_.TopComb.NormalBalls.IsNormalRegion.angle_sum_quadrangle_le (hU : IsNormalRegion 0 U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hda : d ≠ a) :
    vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c ≤ 2 * π := by
  by_cases hac : a = c
  · subst hac
    rw [hU.vertexAngle_self hb ha hbc, hU.vertexAngle_self hd ha hda]
    linarith [(hU.vertexAngle_mem_Icc ha hb hd hab hda.symm).2]
  · have h1 := hU.vertexAngle_le_add ha hb hc hd hab hac hda.symm
    have h2 := hU.vertexAngle_le_add hc hb ha hd hbc.symm (Ne.symm hac) hcd
    have h3 := hU.angle_sum_le ha hb hc hab hbc hac
    have h4 := hU.angle_sum_le ha hd hc hda.symm hcd.symm hac
    rw [vertexAngle_comm c b a] at h2
    rw [vertexAngle_comm a d c] at h4
    linarith

/-- If the sum of the angles of a quadrangle is at least `2π`, and `a ≠ c`, then the angles at `a`
and `c` are the sums of the angles of the triangles `a b c` and `a d c`, and the angles of these
triangles are equal to the comparison angles. -/
theorem _root_.TopComb.NormalBalls.IsNormalRegion.angle_eq_of_angle_sum_quadrangle
    (hU : IsNormalRegion 0 U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (hab : a ≠ b)
    (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c)
    (h : 2 * π ≤ vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c) :
    vertexAngle a b d = vertexAngle a b c + vertexAngle a d c ∧
    vertexAngle c b d = vertexAngle c a b + vertexAngle c a d ∧
    (vertexAngle a b c = compAngle 0 (dist a b) (dist a c) (dist b c) ∧
      vertexAngle b a c = compAngle 0 (dist b a) (dist b c) (dist a c) ∧
      vertexAngle c a b = compAngle 0 (dist c a) (dist c b) (dist a b)) ∧
    vertexAngle a d c = compAngle 0 (dist a d) (dist a c) (dist d c) ∧
      vertexAngle d a c = compAngle 0 (dist d a) (dist d c) (dist a c) ∧
      vertexAngle c a d = compAngle 0 (dist c a) (dist c d) (dist a d) := by
  have h1 := hU.vertexAngle_le_add ha hb hc hd hab hac hda.symm
  have h2 := hU.vertexAngle_le_add hc hb ha hd hbc.symm hac.symm hcd
  have h3 := hU.angle_sum_le ha hb hc hab hbc hac
  have h4 := hU.angle_sum_le ha hd hc hda.symm hcd.symm hac
  rw [vertexAngle_comm c b a] at h2
  rw [vertexAngle_comm a c d] at h1
  exact ⟨by linarith, by linarith,
    ((hU.angle_equality_tfae ha hb hc hab hbc hac).out 1 4).1 (by linarith),
    ((hU.angle_equality_tfae ha hd hc hda.symm hcd.symm hac).out 1 4).1 (by linarith)⟩

end TopComb.FlatQuadrangles

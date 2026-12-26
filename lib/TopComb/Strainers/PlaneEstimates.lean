module

public import TopComb.Strainers.NearPoints

/-!
# Strainers for nonnegative curvature: explicit distances

For Alexandrov spaces of nonnegative curvature the two lemmas on pairs of almost opposite points
hold with explicit bounds for the distances: D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 10.8.13 (`abs_pointAngle_add_sub_pi_lt`) and Lemma 10.8.14
(`isCross_of_dist_lt`, `isStrainer_pair_of_dist_lt`). The comparison angles are those of the
Euclidean plane; the proofs use the law of cosines and the sum of the angles of plane triangles. For
the other bounds see `TopComb.Strainers.NearPoints`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces

namespace TopComb.Strainers

/-! ### Plane triangles -/

section Plane

variable {X : Type*} [MetricSpace X] {ε : ℝ}

/-- The law of cosines for comparison angles in the Euclidean plane. -/
theorem dist_sq_eq_sub_mul_cos (p a b : X) : dist a b ^ 2 = dist p a ^ 2 + dist p b ^ 2 -
    2 * dist p a * dist p b * cos (pointAngle 0 p a b) := by
  rcases eq_or_ne p a with rfl | ha
  · simp
  rcases eq_or_ne p b with rfl | hb
  · simp [dist_comm]
  have h1 := dist_pos.2 ha
  have h2 := dist_pos.2 hb
  have hT : IsModelTriangle 0 (dist p a) (dist p b) (dist a b) :=
    .of_nonpos le_rfl (by linarith [dist_triangle_right p a b])
      (by linarith [dist_triangle p a b]) (dist_triangle_left a b p)
  rw [pointAngle, hT.cos_compAngle_zero h1 h2]
  field_simp
  ring

/-- **A side of a plane triangle is at least the difference of a second side and the projection of
the third one**: `|x z| ≥ |x y| + |y z| sin (θ - π / 2)` for the angle `θ` at `y`. (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, formula (10.7).) -/
theorem sub_mul_cos_le_dist (p a b : X) :
    dist p a - dist p b * cos (pointAngle 0 p a b) ≤ dist a b := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_sub_mul_cos p a b]
  nlinarith [mul_nonneg (sq_nonneg (dist p b)) (sub_nonneg.2 (cos_sq_le_one (pointAngle 0 p a b)))]

private theorem pointAngle_mem (p a b : X) : pointAngle 0 p a b ∈ Icc 0 π :=
  ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩

/-- The two angles at a side `p q`: projections of the other sides. -/
private theorem mul_cos_add_mul_cos (p a q : X) (hpq : p ≠ q) :
    dist p a * cos (pointAngle 0 p a q) + dist q a * cos (pointAngle 0 q a p) = dist p q := by
  have h1 := dist_sq_eq_sub_mul_cos p a q
  have h2 := dist_sq_eq_sub_mul_cos q a p
  rw [dist_comm a q] at h1
  rw [dist_comm a p, dist_comm q p] at h2
  have h3 := dist_pos.2 hpq
  refine mul_left_cancel₀ (mul_pos two_pos h3).ne' ?_
  linear_combination h1 + h2

/-- The two angles at a side `p q`: the height of the triangle. -/
private theorem mul_sin_eq_mul_sin (p a q : X) (hpq : p ≠ q) :
    dist p a * sin (pointAngle 0 p a q) = dist q a * sin (pointAngle 0 q a p) := by
  have s1 := sin_nonneg_of_nonneg_of_le_pi (pointAngle_mem p a q).1 (pointAngle_mem p a q).2
  have s2 := sin_nonneg_of_nonneg_of_le_pi (pointAngle_mem q a p).1 (pointAngle_mem q a p).2
  refine (pow_left_inj₀ (mul_nonneg dist_nonneg s1) (mul_nonneg dist_nonneg s2) two_ne_zero).1 ?_
  have h1 := dist_sq_eq_sub_mul_cos p a q
  rw [dist_comm a q] at h1
  have h2 := mul_cos_add_mul_cos p a q hpq
  have t1 := sin_sq_add_cos_sq (pointAngle 0 p a q)
  have t2 := sin_sq_add_cos_sq (pointAngle 0 q a p)
  have h3 : dist q a * cos (pointAngle 0 q a p) =
      dist p q - dist p a * cos (pointAngle 0 p a q) := by linarith
  have h4 := congrArg (· ^ 2) h3
  linear_combination dist p a ^ 2 * t1 - dist q a ^ 2 * t2 - h1 + h4

/-- **A plane triangle with one short side**: if `|p q| < (ε / 4) |p a|`, then the angles at `p` and
`q` have a sum larger than `π - ε / 2`. -/
theorem pi_sub_lt_pointAngle_add {p a q : X} (hε : ε ≤ π) (hpq : p ≠ q)
    (h : dist p q < ε / 4 * dist p a) :
    π - ε / 2 < pointAngle 0 p a q + pointAngle 0 q a p := by
  by_contra! hle
  have hs := dist_pos.2 hpq
  have hd : 0 < dist p a := by
    by_contra! h0
    rw [le_antisymm h0 dist_nonneg, mul_zero] at h
    linarith
  have hε0 : 0 < ε := by
    by_contra! h0
    linarith [mul_nonpos_of_nonpos_of_nonneg (show ε / 4 ≤ 0 by linarith) hd.le]
  have hsd : dist p q < dist p a := h.trans_le (by nlinarith [pi_le_four])
  have he : 0 < dist q a := by linarith [dist_triangle p q a]
  have m1 := pointAngle_mem p a q
  have m2 := pointAngle_mem q a p
  have h1 := mul_cos_add_mul_cos p a q hpq
  have h2 := mul_sin_eq_mul_sin p a q hpq
  set α := pointAngle 0 p a q
  set α' := pointAngle 0 q a p
  -- the third angle of the triangle is acute, and its sine is small
  have h3 : dist q a * cos (α + α') = dist p q * cos α - dist p a := by
    rw [cos_add]
    linear_combination cos α * h1 + sin α * h2 - dist p a * sin_sq_add_cos_sq α
  have h4 : dist p a * sin (α + α') = dist p q * sin α' := by
    rw [sin_add]
    linear_combination sin α' * h1 + cos α' * h2
  have h5 : cos (α + α') < 0 := by
    have : dist p q * cos α ≤ dist p q := mul_le_of_le_one_right hs.le (cos_le_one _)
    by_contra! h0
    linarith [mul_nonneg he.le h0]
  have h6 : π / 2 < α + α' := by
    by_contra! h0
    exact h5.not_ge (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [m1.1, m2.1, pi_pos]) h0)
  have h7 : ε / 4 ≤ sin (α + α') := by
    rw [← sin_pi_sub]
    refine le_trans ?_ (mul_le_sin (by linarith) (by linarith))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) pi_pos]
    nlinarith [pi_le_four]
  have h8 : dist p q * sin α' ≤ dist p q := mul_le_of_le_one_right hs.le (sin_le_one _)
  have h9 := mul_le_mul_of_nonneg_left h7 hd.le
  linarith

end Plane

/-! ### Alexandrov spaces of nonnegative curvature -/

section Nonnegative

variable {X : Type*} [MetricSpace X] {ε : ℝ} [H : IsAlexandrov 0 X] {p a b q : X}

/-- **Adjacent comparison angles for nonnegative curvature** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Lemma 10.8.13): if the comparison angle at `p` for `a` and `b` is
larger than `π - ε`, and `0 < |p q| < (ε / 4) min (|p a|, |p b|)`, then the comparison angles at `p`
for `a`, `q` and for `b`, `q` have a sum in `(π - ε, π + ε)`. -/
theorem abs_pointAngle_add_sub_pi_lt (hab : π - ε < pointAngle 0 p a b) (hpq : q ≠ p)
    (h : dist p q < ε / 4 * min (dist p a) (dist p b)) :
    |pointAngle 0 p a q + pointAngle 0 p b q - π| < ε := by
  have hup := pointAngle_add_lt hab q
  rw [abs_lt]
  refine ⟨?_, by linarith⟩
  by_contra! hle
  have m1 := pointAngle_mem p a q
  have m2 := pointAngle_mem p b q
  have m3 := pointAngle_mem q a p
  have m4 := pointAngle_mem q b p
  have m5 := pointAngle_mem q a b
  have hε : ε ≤ π := by linarith [m1.1, m2.1]
  have hε0 : 0 < ε := by linarith [(pointAngle_mem p a b).2]
  have ha : dist p q < ε / 4 * dist p a := h.trans_le (by gcongr; exact min_le_left _ _)
  have hb : dist p q < ε / 4 * dist p b := h.trans_le (by gcongr; exact min_le_right _ _)
  have k1 := pi_sub_lt_pointAngle_add hε hpq.symm ha
  have k2 := pi_sub_lt_pointAngle_add hε hpq.symm hb
  have hs := dist_pos.2 hpq.symm
  have hda : 0 < dist p a := by nlinarith [dist_nonneg (x := p) (y := a)]
  have hdb : 0 < dist p b := by nlinarith [dist_nonneg (x := p) (y := b)]
  have hqa : 0 < dist q a := by
    nlinarith [dist_triangle p q a, pi_le_four]
  have hqb : 0 < dist q b := by
    nlinarith [dist_triangle p q b, pi_le_four]
  -- the quadrangle `a p b q` in the plane, with an angle larger than `π` at `q`
  have c1 := mul_cos_add_mul_cos p a q hpq.symm
  have c2 := mul_cos_add_mul_cos p b q hpq.symm
  have s1 := mul_sin_eq_mul_sin p a q hpq.symm
  have s2 := mul_sin_eq_mul_sin p b q hpq.symm
  have q1 := dist_sq_eq_sub_mul_cos p a b
  have q2 := dist_sq_eq_sub_mul_cos q a b
  have q3 := pointAngle_add_add_le (κ := 0) q a b p
  set α := pointAngle 0 p a q
  set β := pointAngle 0 p b q
  set α' := pointAngle 0 q a p
  set β' := pointAngle 0 q b p
  have c3 : cos (pointAngle 0 p a b) < cos (α + β) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [m1.1, m2.1]) (pointAngle_mem p a b).2 (by linarith)
  have c4 : dist p a ^ 2 + dist p b ^ 2 - 2 * dist p a * dist p b * cos (α + β) =
      dist q a ^ 2 + dist q b ^ 2 - 2 * dist q a * dist q b * cos (α' + β') := by
    rw [cos_add, cos_add]
    have t1 := sin_sq_add_cos_sq α
    have t2 := sin_sq_add_cos_sq β
    have t3 := sin_sq_add_cos_sq α'
    have t4 := sin_sq_add_cos_sq β'
    have u1 : dist p a * cos α = dist p q - dist q a * cos α' := by linarith
    have u2 : dist p b * cos β = dist p q - dist q b * cos β' := by linarith
    have v : (dist p a * cos α - dist p b * cos β) ^ 2 +
        (dist p a * sin α + dist p b * sin β) ^ 2 =
        (dist q a * cos α' - dist q b * cos β') ^ 2 +
        (dist q a * sin α' + dist q b * sin β') ^ 2 := by
      rw [u1, u2, s1, s2]; ring
    linear_combination v - dist p a ^ 2 * t1 - dist p b ^ 2 * t2 + dist q a ^ 2 * t3 +
      dist q b ^ 2 * t4
  have c5 : cos (pointAngle 0 q a b) < cos (α' + β') := by
    have h1 := mul_lt_mul_of_pos_left c3 (mul_pos hda hdb)
    have h2 := mul_pos hqa hqb
    refine lt_of_mul_lt_mul_left ?_ h2.le
    linarith
  by_contra
  have c6 : pointAngle 0 q a b ≤ 2 * π - (α' + β') := by linarith
  have c7 := cos_le_cos_of_nonneg_of_le_pi m5.1 (by linarith : 2 * π - (α' + β') ≤ π) c6
  rw [cos_two_pi_sub] at c7
  linarith

/-- **Two almost orthogonal pairs for nonnegative curvature** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Lemma 10.8.14): if `(a, b)` and `(u, v)` are pairs with comparison
angles larger than `π - ε` at `p`, `|u v| < (ε / 4) min (|p a|, |p b|)` and `||a u| - |a v|| < ε |u
v|`, then the four mixed comparison angles are larger than `π / 2 - 10 ε`. -/
theorem isCross_of_dist_lt {u v : X} (hab : π - ε < pointAngle 0 p a b)
    (huv : π - ε < pointAngle 0 p u v) (h : dist u v < ε / 4 * min (dist p a) (dist p b))
    (hd : |dist a u - dist a v| < ε * dist u v) : IsCross 0 ε p a b u v := by
  have hε0 : 0 < ε := by linarith [(pointAngle_mem p a b).2]
  rcases lt_or_ge (π / 20) ε with hε | hε
  · have h0 (x y : X) : π / 2 - 10 * ε < pointAngle 0 p x y :=
      lt_of_lt_of_le (by linarith) (pointAngle_mem p x y).1
    exact ⟨h0 _ _, h0 _ _, h0 _ _, h0 _ _⟩
  have hπ := pi_pos
  have huv0 : 0 < pointAngle 0 p u v := by linarith
  have hu := pos_of_pointAngle_pos huv0
  have hv : 0 < dist p v := pos_of_pointAngle_pos (b := u) (by rwa [pointAngle_comm])
  have hcos : cos (pointAngle 0 p u v) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [(pointAngle_mem p u v).2])
  have hlaw := dist_sq_eq_sub_mul_cos p u v
  have hprod := mul_nonneg (mul_pos hu hv).le (neg_nonneg.2 hcos)
  have hu' : dist p u < dist u v := lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by nlinarith)
  have hv' : dist p v < dist u v := lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by nlinarith)
  have hsum := dist_triangle_left u v p
  have hs := three_mul_le_sin hε0.le (by linarith)
  have key {u v : X} (hu : 0 < dist p u) (hv : 0 < dist p v) (hu' : dist p u < ε / 4 * dist p a)
      (hsum : dist u v ≤ dist p u + dist p v) (hd : |dist a u - dist a v| < ε * dist u v) :
      ¬ (pointAngle 0 p a u ≤ π / 2 - 8 * ε ∧ π / 2 + 5 * ε ≤ pointAngle 0 p a v) := by
    rintro ⟨k1, k2⟩
    have k3 := pi_sub_lt_pointAngle_add (by linarith) (dist_pos.1 hu) hu'
    have c1 : cos (pointAngle 0 u a p) ≤ -sin (5 * ε) := by
      rw [← cos_add_pi_div_two]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (pointAngle_mem _ _ _).2 (by linarith)
    have c2 : cos (pointAngle 0 p a v) ≤ -sin (5 * ε) := by
      rw [← cos_add_pi_div_two]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (pointAngle_mem _ _ _).2 (by linarith)
    have e1 := sub_mul_cos_le_dist u a p
    have e2 := sub_mul_cos_le_dist p a v
    rw [dist_comm u a, dist_comm u p, dist_comm a p] at e1
    have e3 := mul_le_mul_of_nonneg_left (c1.trans (neg_le_neg hs)) hu.le
    have e4 := mul_le_mul_of_nonneg_left (c2.trans (neg_le_neg hs)) hv.le
    have e5 := (abs_lt.1 hd).1
    have e6 := mul_le_mul_of_nonneg_left hsum hε0.le
    have e7 := mul_pos hε0 (add_pos hu hv)
    linarith
  have hmin := min_le_left (dist p a) (dist p b)
  have hle : ε / 4 * min (dist p a) (dist p b) ≤ ε / 4 * dist p a := by gcongr
  have g1 := (abs_lt.1 (abs_pointAngle_add_sub_pi_lt hab (dist_pos.1 hu).symm (hu'.trans h))).1
  have g2 := (abs_lt.1 (abs_pointAngle_add_sub_pi_lt hab (dist_pos.1 hv).symm (hv'.trans h))).1
  exact isCross_of_not hab huv (by linarith) (by linarith)
    (key hu hv (hu'.trans (h.trans_le hle)) hsum hd)
    (key hv hu (hv'.trans (h.trans_le hle)) (by rwa [dist_comm, add_comm])
      (by rwa [abs_sub_comm, dist_comm v u]))

/-- **The criterion for `(2, ε)`-strainers for nonnegative curvature** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Lemma 10.8.14). -/
theorem isStrainer_pair_of_dist_lt {a₁ b₁ a₂ b₂ : X} (h₁ : π - ε < pointAngle 0 p a₁ b₁)
    (h₂ : π - ε < pointAngle 0 p a₂ b₂)
    (h : dist a₂ b₂ < ε / 4 * min (dist p a₁) (dist p b₁))
    (hd : |dist a₁ a₂ - dist a₁ b₂| < ε * dist a₂ b₂) :
    IsStrainer 0 ε p ![a₁, a₂] ![b₁, b₂] := by
  have hc := isCross_of_dist_lt h₁ h₂ h hd
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact h₁
    · exact h₂
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hc
    · exact hc.symm
    · exact (hij rfl).elim

end Nonnegative

end TopComb.Strainers

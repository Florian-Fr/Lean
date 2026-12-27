module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Angles and circumradii in a convex quadrilateral

Let `P, R, Q, S` be the vertices of a convex quadrilateral with the diagonals `PQ` and `RS`, and let
`Q` lie outside of the circle through `P, R, S`. The vectors `u`, `v`, `w` lead from `P` to `R`,
`S`, `Q`. The condition on the quadrilateral is that `w = α u + β v` with `α, β > 0`, and the
condition on the circle is that `α ‖u‖ ^ 2 + β ‖v‖ ^ 2 < ‖w‖ ^ 2`.

The triangle `PRS` is compared with the two triangles `PQR` and `PQS` of the other triangulation.

## Main results

* `angle_diagonal_le`: the angle `RPQ` is at most the angle `RPS`.
* `angle_apex_le`: the angle `PQR` is at most the angle `PSR`.
* `exists_circumcenter`: three points in general position lie on a circle.
* `four_mul_sq_circumradius`: the circumradius in terms of the sides and the Gram determinant.
* `circumradius_le_or_le`: **the circumradius of `PRS` is at most one of the circumradii of `PQR`
  and `PQS`**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7, Bibliography and remarks.
-/

public section

open InnerProductGeometry Module
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v w c c' x y x' y' : E}
  {α β ρ ρ' : ℝ}

/-- The function `a / √(a² + g)` is monotone. -/
private theorem div_sqrt_le_div_sqrt {a b g : ℝ} (hg : 0 < g) (hab : a ≤ b) :
    a / √(a ^ 2 + g) ≤ b / √(b ^ 2 + g) := by
  have ha0 : 0 < √(a ^ 2 + g) := Real.sqrt_pos.2 (by positivity)
  have hb0 : 0 < √(b ^ 2 + g) := Real.sqrt_pos.2 (by positivity)
  have ha1 : √(a ^ 2 + g) ^ 2 = a ^ 2 + g := Real.sq_sqrt (by positivity)
  have hb1 : √(b ^ 2 + g) ^ 2 = b ^ 2 + g := Real.sq_sqrt (by positivity)
  rw [div_le_div_iff₀ ha0 hb0]
  rcases le_or_gt 0 a with ha | ha
  · have hb := ha.trans hab
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, ha1, hb1]
    nlinarith [mul_self_le_mul_self ha hab]
  · rcases le_or_gt 0 b with hb | hb
    · exact (mul_nonpos_of_nonpos_of_nonneg ha.le hb0.le).trans (by positivity)
    · rw [← neg_le_neg_iff, ← neg_mul, ← neg_mul]
      refine (sq_le_sq₀ (mul_nonneg (by linarith) ha0.le) (mul_nonneg (by linarith) hb0.le)).1 ?_
      rw [mul_pow, mul_pow, ha1, hb1]
      nlinarith [mul_self_le_mul_self (show 0 ≤ -b by linarith) (neg_le_neg hab)]

/-- Angles are compared by their cotangents: `⟪x, y⟫` is the cosine and the square root of the Gram
determinant is the sine, up to the same positive factor. -/
private theorem angle_le_angle_of_gram (hg : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) (hβ : 0 < β)
    (hg' : ‖x'‖ ^ 2 * ‖y'‖ ^ 2 - ⟪x', y'⟫ ^ 2 = β ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2))
    (h : β * ⟪x, y⟫ ≤ ⟪x', y'⟫) : angle x' y' ≤ angle x y := by
  obtain ⟨g, hgdef⟩ : ∃ g, ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 = g := ⟨_, rfl⟩
  rw [hgdef] at hg hg'
  have h1 : ‖x‖ * ‖y‖ = √(⟪x, y⟫ ^ 2 + g) := by
    rw [← hgdef, add_sub_cancel, ← mul_pow, Real.sqrt_sq (by positivity)]
  have h2 : ‖x'‖ * ‖y'‖ = √(⟪x', y'⟫ ^ 2 + β ^ 2 * g) := by
    rw [← hg', add_sub_cancel, ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [angle, angle, h1, h2]
  refine Real.arccos_le_arccos (le_trans (le_of_eq ?_) (div_sqrt_le_div_sqrt (by positivity) h))
  rw [mul_pow, ← mul_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le,
    mul_div_mul_left _ _ hβ.ne']

private theorem norm_sq_comb (hw : w = α • u + β • v) :
    ‖w‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + 2 * (α * β * ⟪u, v⟫) + β ^ 2 * ‖v‖ ^ 2 := by
  rw [hw, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  ring

private theorem inner_comb (hw : w = α • u + β • v) :
    ⟪u, w⟫ = α * ‖u‖ ^ 2 + β * ⟪u, v⟫ := by
  rw [hw, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]

/-- The angle between a side and the diagonal is at most the whole angle. -/
theorem angle_diagonal_le (hg : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) (hα : 0 < α) (hβ : 0 < β)
    (hw : w = α • u + β • v) : angle u w ≤ angle u v := by
  refine angle_le_angle_of_gram hg hβ ?_ ?_
  · rw [norm_sq_comb hw, inner_comb hw]
    ring
  · rw [inner_comb hw]
    have : 0 ≤ α * ‖u‖ ^ 2 := by positivity
    linarith

private theorem gram_neg_sub (x y : E) :
    ‖-y‖ ^ 2 * ‖x - y‖ ^ 2 - ⟪-y, x - y⟫ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [norm_neg, norm_sub_sq_real, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm x y]
  ring

private theorem inner_neg_sub (x y : E) : ⟪-y, x - y⟫ = ‖y‖ ^ 2 - ⟪x, y⟫ := by
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

private theorem mul_inner_apex_le (hw : w = α • u + β • v)
    (h : α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 < ‖w‖ ^ 2) : β * ⟪-v, u - v⟫ ≤ ⟪-w, u - w⟫ := by
  rw [inner_neg_sub, inner_neg_sub, inner_comb hw]
  linarith

private theorem gram_apex (hw : w = α • u + β • v) :
    ‖-w‖ ^ 2 * ‖u - w‖ ^ 2 - ⟪-w, u - w⟫ ^ 2 =
      β ^ 2 * (‖-v‖ ^ 2 * ‖u - v‖ ^ 2 - ⟪-v, u - v⟫ ^ 2) := by
  rw [gram_neg_sub, gram_neg_sub, norm_sq_comb hw, inner_comb hw]
  ring

/-- The angle over the side `PR` at the vertex `Q`, which lies outside of the circle through `P`,
`R`, `S`, is at most the angle at `S`. -/
theorem angle_apex_le (hg : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) (hβ : 0 < β)
    (hw : w = α • u + β • v) (h : α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 < ‖w‖ ^ 2) :
    angle (-w) (u - w) ≤ angle (-v) (u - v) :=
  angle_le_angle_of_gram (by rwa [gram_neg_sub]) hβ (gram_apex hw) (mul_inner_apex_le hw h)

/-! ### Circumradii -/

/-- Three points in general position lie on a circle; one of the points is the origin. -/
theorem exists_circumcenter (hg : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) :
    ∃ c : E, ‖u - c‖ = ‖c‖ ∧ ‖v - c‖ = ‖c‖ := by
  obtain ⟨g, hgdef⟩ : ∃ g, ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = g := ⟨_, rfl⟩
  rw [hgdef] at hg
  let c := ((‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ * ‖v‖ ^ 2) / (2 * g)) • u +
    ((‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ * ‖u‖ ^ 2) / (2 * g)) • v
  have key : ∀ x : E, 2 * ⟪x, c⟫ = ‖x‖ ^ 2 → ‖x - c‖ = ‖c‖ := fun x hx => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sub_sq_real, hx]
    ring
  refine ⟨c, key u ?_, key v ?_⟩
  · simp only [c, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    rw [← hgdef]
    ring
  · simp only [c, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm u v]
    field_simp
    rw [← hgdef]
    ring

/-- **The circumradius**: if `0`, `u`, `v` have the distance `ρ` from a point `c` of the plane, then
`4 ρ²` times the Gram determinant of `u` and `v` is the product of the squares of the sides. -/
theorem four_mul_sq_circumradius (hd : finrank ℝ E = 2)
    (hg : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) (h0 : ‖c‖ = ρ) (hu : ‖u - c‖ = ρ)
    (hv : ‖v - c‖ = ρ) :
    4 * ρ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) = ‖u‖ ^ 2 * (‖v‖ ^ 2 * ‖u - v‖ ^ 2) := by
  have hli : LinearIndependent ℝ ![u, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h1 : s * ‖u‖ ^ 2 + t * ⟪u, v⟫ = 0 := by
      have := congrArg (fun y => ⟪u, y⟫) hst
      simpa [inner_add_right, inner_smul_right] using this
    have h2 : s * ⟪u, v⟫ + t * ‖v‖ ^ 2 = 0 := by
      have := congrArg (fun y => ⟪v, y⟫) hst
      simpa [inner_add_right, inner_smul_right, real_inner_comm u v] using this
    constructor
    · refine (mul_eq_zero.1 (show s * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) = 0 by
        linear_combination ‖v‖ ^ 2 * h1 - ⟪u, v⟫ * h2)).resolve_right hg.ne'
    · refine (mul_eq_zero.1 (show t * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) = 0 by
        linear_combination ‖u‖ ^ 2 * h2 - ⟪u, v⟫ * h1)).resolve_right hg.ne'
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hd])
  have hc : c ∈ Submodule.span ℝ {u, v} := by
    rw [show ({u, v} : Set E) = Set.range ![u, v] by simp [Matrix.range_cons, Set.pair_comm],
      hspan]
    trivial
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hc
  have hu' : 2 * ⟪u, c⟫ = ‖u‖ ^ 2 := by
    have h1 := norm_sub_sq_real u c
    rw [hu, h0] at h1
    linarith
  have hv' : 2 * ⟪v, c⟫ = ‖v‖ ^ 2 := by
    have h1 := norm_sub_sq_real v c
    rw [hv, h0] at h1
    linarith
  have h1 : ρ ^ 2 = s * ⟪u, c⟫ + t * ⟪v, c⟫ := by
    rw [← h0, ← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← hst]
    rw [inner_add_left, inner_smul_left, inner_smul_left, hst]
    simp
  have h2 : ⟪u, c⟫ = s * ‖u‖ ^ 2 + t * ⟪u, v⟫ := by
    rw [← hst, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h3 : ⟪v, c⟫ = s * ⟪u, v⟫ + t * ‖v‖ ^ 2 := by
    rw [← hst, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm u v]
  rw [norm_sub_sq_real]
  have h4 : 2 * (s * ‖u‖ ^ 2 + t * ⟪u, v⟫) = ‖u‖ ^ 2 := by rw [← h2, hu']
  have h5 : 2 * (s * ⟪u, v⟫ + t * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by rw [← h3, hv']
  have h6 : 2 * ρ ^ 2 = s * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 := by
    rw [h1]
    linear_combination s * hu' + t * hv'
  linear_combination 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) * h6 +
    (‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖v‖ ^ 2 * ⟪u, v⟫) * h4 + (‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2 * ⟪u, v⟫) * h5

/-- If the angle at `S` is at most a right angle, then the circle through `P`, `R`, `Q` is at least
as large as the circle through `P`, `R`, `S`. -/
private theorem circumradius_le_of_inner_nonneg (hd : finrank ℝ E = 2)
    (hg : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) (hβ : 0 < β) (hw : w = α • u + β • v)
    (h : α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 < ‖w‖ ^ 2) (hs : 0 ≤ ⟪-v, u - v⟫)
    (h0 : ‖c‖ = ρ) (hu : ‖u - c‖ = ρ) (hv : ‖v - c‖ = ρ)
    (h0' : ‖c'‖ = ρ') (hu' : ‖u - c'‖ = ρ') (hw' : ‖w - c'‖ = ρ') : ρ ≤ ρ' := by
  have h1 := gram_apex hw
  have h2 := mul_inner_apex_le hw h
  have h3 := gram_neg_sub u v
  have h4 := gram_neg_sub u w
  have hgw : 0 < ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
    rw [← h4, h1, h3]
    positivity
  have h5 := four_mul_sq_circumradius hd hg h0 hu hv
  have h6 := four_mul_sq_circumradius hd hgw h0' hu' hw'
  rw [← h4, h1, h3] at h6
  rw [h3] at h1
  rw [norm_neg] at h1 h3
  obtain ⟨g, hgdef⟩ : ∃ g, ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = g := ⟨_, rfl⟩
  rw [hgdef] at h1 h3 h5 h6 hg
  have h7 : ‖v‖ ^ 2 * ‖u - v‖ ^ 2 = ⟪-v, u - v⟫ ^ 2 + g := by linarith
  have h8 : ‖w‖ ^ 2 * ‖u - w‖ ^ 2 = ⟪-w, u - w⟫ ^ 2 + β ^ 2 * g := by linarith
  rw [h7] at h5
  rw [h8] at h6
  have h9 : (β * ⟪-v, u - v⟫) ^ 2 ≤ ⟪-w, u - w⟫ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h10 : (4 * β ^ 2 * g) * ρ ^ 2 ≤ (4 * β ^ 2 * g) * ρ' ^ 2 := by
    calc (4 * β ^ 2 * g) * ρ ^ 2 = β ^ 2 * (4 * ρ ^ 2 * g) := by ring
      _ = ‖u‖ ^ 2 * ((β * ⟪-v, u - v⟫) ^ 2 + β ^ 2 * g) := by rw [h5]; ring
      _ ≤ ‖u‖ ^ 2 * (⟪-w, u - w⟫ ^ 2 + β ^ 2 * g) := by gcongr
      _ = (4 * β ^ 2 * g) * ρ' ^ 2 := by rw [← h6]; ring
  refine (sq_le_sq₀ (h0 ▸ norm_nonneg _) (h0' ▸ norm_nonneg _)).1 ?_
  exact le_of_mul_le_mul_left h10 (by positivity)

/-- **The circumradius of `PRS` is at most the circumradius of `PQR` or the circumradius of `PQS`.**
Here `ρ`, `ρ₁`, `ρ₂` are the radii, and `c`, `c₁`, `c₂` are the centres. -/
theorem circumradius_le_or_le {c₁ c₂ : E} {ρ₁ ρ₂ : ℝ} (hd : finrank ℝ E = 2)
    (hg : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) (hα : 0 < α) (hβ : 0 < β) (hw : w = α • u + β • v)
    (h : α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 < ‖w‖ ^ 2)
    (h0 : ‖c‖ = ρ) (hu : ‖u - c‖ = ρ) (hv : ‖v - c‖ = ρ)
    (h1 : ‖c₁‖ = ρ₁) (hu1 : ‖u - c₁‖ = ρ₁) (hw1 : ‖w - c₁‖ = ρ₁)
    (h2 : ‖c₂‖ = ρ₂) (hv2 : ‖v - c₂‖ = ρ₂) (hw2 : ‖w - c₂‖ = ρ₂) : ρ ≤ ρ₁ ∨ ρ ≤ ρ₂ := by
  rcases le_or_gt 0 ⟪-v, u - v⟫ with hs | hs
  · exact .inl (circumradius_le_of_inner_nonneg hd hg hβ hw h hs h0 hu hv h1 hu1 hw1)
  · have hr : 0 ≤ ⟪-u, v - u⟫ := by
      rw [inner_neg_sub] at hs ⊢
      have h3 := norm_sub_sq_real u v
      rw [real_inner_comm]
      nlinarith [sq_nonneg ‖u - v‖]
    refine .inr (circumradius_le_of_inner_nonneg hd (α := β) (β := α) (u := v) (v := u) ?_ hα
      (by rw [hw, add_comm]) (by linarith) hr h0 hv hu h2 hv2 hw2)
    rw [real_inner_comm]
    linarith

end TopComb.VoronoiDiagrams

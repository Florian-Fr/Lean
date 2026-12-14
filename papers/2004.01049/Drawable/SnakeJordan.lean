module

public import Drawable.SnakeBounds
public import Drawable.SnakeCurve

/-! # The snake is a Jordan curve

The snake of arXiv:2004.01049 is injective on a period, hence a Jordan loop. Along the first half
of the unit snake, each piece is injective; two consecutive pieces meet only at their common
endpoint, since a line or a circle tangent to a circle at a point meets it only there; two other
pieces are separated by a line (`SnakeBounds`), or by one of the circles of the arcs `a7`, `a8`
and `a2`. The first half lies in the closed upper half-plane and meets the horizontal axis only
on the negative side, except at its final point, so it is disjoint from the second half, its image
under the half-turn about the origin.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Drawable

/-! ### Lines and circles tangent at a point -/

/-- A point of a line through the origin with direction `θ` that lies on a circle of radius `R`
tangent to the line at the point of angle `φJ` of the circle is that point of tangency. -/
theorem cos_eq_one_of_smul_eq_add_smul {ρ θ φ φJ R : ℝ} {c : P} (hR : R ≠ 0)
    (hθ : Real.cos (θ - φJ) = 0) (hc : coordAt φJ c = -R)
    (h : ρ • angleDirection θ = c + R • angleDirection φ) : Real.cos (φ - φJ) = 1 := by
  have h' := congrArg (coordAt φJ) h
  rw [coordAt_smul, coordAt_angleDirection, hθ, mul_zero, coordAt_add, hc, coordAt_smul,
    coordAt_angleDirection] at h'
  have h2 : R * (Real.cos (φ - φJ) - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hR
  · linarith

theorem cos_eq_one_of_smul_eq_add {ρ θ φ φJ : ℝ} {c : P} (hθ : Real.cos (θ - φJ) = 0)
    (hc : coordAt φJ c = -1) (h : ρ • angleDirection θ = c + angleDirection φ) :
    Real.cos (φ - φJ) = 1 :=
  cos_eq_one_of_smul_eq_add_smul (ρ := ρ) one_ne_zero hθ hc (by rw [one_smul]; exact h)

/-- Two unit circles whose centers are at distance `2` meet only at the midpoint of the
centers. -/
theorem cos_eq_one_of_tangent {c c' : P} {β φ χ : ℝ} (hc : coordAt β c' = coordAt β c + 2)
    (h : c + angleDirection φ = c' + angleDirection χ) :
    Real.cos (φ - β) = 1 ∧ Real.cos (χ - (β - π)) = 1 := by
  have h' := congrArg (coordAt β) h
  rw [coordAt_add, coordAt_add, hc, coordAt_angleDirection, coordAt_angleDirection] at h'
  have h1 := Real.cos_le_one (φ - β)
  have h2 := Real.neg_one_le_cos (χ - β)
  rw [show χ - (β - π) = χ - β + π by ring, Real.cos_add_pi]
  constructor <;> linarith

theorem sq_add_sq_of_eq {a b a' b' φ χ R : ℝ}
    (h : pt a b + angleDirection φ = pt a' b' + R • angleDirection χ) :
    (a - a' + Real.cos φ) ^ 2 + (b - b' + Real.sin φ) ^ 2 = R ^ 2 := by
  have h0 := congrArg (coordAt 0) h
  have h1 := congrArg (coordAt (π / 2)) h
  simp only [coordAt_add, coordAt_smul, coordAt_pt, coordAt_angleDirection, Real.cos_zero,
    Real.sin_zero, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_sub_pi_div_two,
    mul_one, mul_zero, add_zero, zero_add] at h0 h1
  have e0 : a - a' + Real.cos φ = R * Real.cos χ := by linarith
  have e1 : b - b' + Real.sin φ = R * Real.sin χ := by linarith
  rw [e0, e1]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq χ

/-! ### The last piece -/

theorem snakeT13_div_mem {t : ℝ} (ht : t ∈ Icc (snakeT 13) (snakeT 14)) :
    0 ≤ (t - snakeT 13) / snakeK ∧ (t - snakeT 13) / snakeK ≤ 3 * π / 2 := by
  have hK := snakeK_pos
  have hlen : snakeT 14 = snakeT 13 + 3 * π * snakeK / 2 := snakeT_succ 13
  refine ⟨div_nonneg (by linarith [ht.1]) hK.le, ?_⟩
  rw [div_le_iff₀ hK]
  linarith [ht.2]

theorem snakeUnit_on13_coordAt (ψ : ℝ) {t : ℝ} (ht : t ∈ Icc (snakeT 13) (snakeT 14)) :
    coordAt ψ (snakeUnit t) =
      coordAt ψ (pt snakeK snakeK) + snakeK * Real.cos (π - (t - snakeT 13) / snakeK - ψ) := by
  rw [snakeUnit_on13 ht, coordAt_add, coordAt_smul, coordAt_angleDirection]

/-! ### Injectivity along each piece -/

theorem snakeUnit_injOn0 : InjOn snakeUnit (Icc (snakeT 0) (snakeT 1)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on0 ht, snakeUnit_on0 ht'] at h
  have := eq_of_smul_angleDirection_eq h
  linarith

theorem snakeUnit_injOn1 : InjOn snakeUnit (Icc (snakeT 1) (snakeT 2)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on1 ht, snakeUnit_on1 ht'] at h
  have hlen : snakeT 2 = snakeT 1 + π / 6 := snakeT_succ 1
  have := eq_of_angleDirection_eq (add_left_cancel h)
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
  linarith

theorem snakeUnit_injOn2 : InjOn snakeUnit (Icc (snakeT 2) (snakeT 3)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on2 ht, snakeUnit_on2 ht'] at h
  have := eq_of_smul_angleDirection_eq h
  linarith

theorem snakeUnit_injOn3 : InjOn snakeUnit (Icc (snakeT 3) (snakeT 4)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on3 ht, snakeUnit_on3 ht'] at h
  have hlen : snakeT 4 = snakeT 3 + 7 * π / 6 := snakeT_succ 3
  have := eq_of_angleDirection_eq (add_left_cancel h)
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
  linarith

theorem snakeUnit_injOn4 : InjOn snakeUnit (Icc (snakeT 4) (snakeT 5)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on4 ht, snakeUnit_on4 ht'] at h
  have := eq_of_smul_angleDirection_eq h
  linarith

theorem snakeUnit_injOn5 : InjOn snakeUnit (Icc (snakeT 5) (snakeT 6)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on5 ht, snakeUnit_on5 ht'] at h
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have := eq_of_angleDirection_eq (add_left_cancel h)
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
  linarith

theorem snakeUnit_injOn6 : InjOn snakeUnit (Icc (snakeT 6) (snakeT 7)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on6 ht, snakeUnit_on6 ht'] at h
  have := eq_of_smul_angleDirection_eq h
  linarith

theorem snakeUnit_injOn7 : InjOn snakeUnit (Icc (snakeT 7) (snakeT 8)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on7 ht, snakeUnit_on7 ht'] at h
  have hlen : snakeT 8 = snakeT 7 + 7 * π / 6 := snakeT_succ 7
  have := eq_of_angleDirection_eq (add_left_cancel h)
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
  linarith

theorem snakeUnit_injOn8 : InjOn snakeUnit (Icc (snakeT 8) (snakeT 9)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on8 ht, snakeUnit_on8 ht'] at h
  have := eq_of_smul_angleDirection_eq h
  linarith

theorem snakeUnit_injOn9 : InjOn snakeUnit (Icc (snakeT 9) (snakeT 10)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on9 ht, snakeUnit_on9 ht'] at h
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have := eq_of_angleDirection_eq (add_left_cancel h)
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
  linarith

theorem snakeUnit_injOn10 : InjOn snakeUnit (Icc (snakeT 10) (snakeT 11)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on10 ht, snakeUnit_on10 ht'] at h
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have := eq_of_angleDirection_eq (add_left_cancel h)
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
  linarith

theorem snakeUnit_injOn11 : InjOn snakeUnit (Icc (snakeT 11) (snakeT 12)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on11 ht, snakeUnit_on11 ht'] at h
  have hlen : snakeT 12 = snakeT 11 + π / 4 := snakeT_succ 11
  have := eq_of_angleDirection_eq (add_left_cancel h)
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, ht'.1, ht'.2, hlen, Real.pi_pos])
  linarith

theorem snakeUnit_injOn12 : InjOn snakeUnit (Icc (snakeT 12) (snakeT 13)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on12 ht, snakeUnit_on12 ht'] at h
  have := eq_of_smul_angleDirection_eq h
  linarith

theorem snakeUnit_injOn13 : InjOn snakeUnit (Icc (snakeT 13) (snakeT 14)) := by
  intro t ht t' ht' h
  rw [snakeUnit_on13 ht, snakeUnit_on13 ht'] at h
  have hK := snakeK_pos
  have hu := snakeT13_div_mem ht
  have hu' := snakeT13_div_mem ht'
  have h1 := eq_of_angleDirection_eq (smul_right_injective P hK.ne' (add_left_cancel h))
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2 : (t - snakeT 13) / snakeK = (t' - snakeT 13) / snakeK := by linarith
  rw [div_left_inj₀ hK.ne'] at h2
  linarith

/-! ### Consecutive pieces -/

theorem snakeUnit_adj0 {t t' : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1))
    (ht' : t' ∈ Icc (snakeT 1) (snakeT 2)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (π - -(π / 2)) = cos12 18 := cos_eq_cos12 18 (0) (by push_cast; ring)
  have hθ : Real.cos (π - -(π / 2)) = 0 := by rw [hθ', cos12_18]
  have hc : coordAt (-(π / 2)) (pt (√3 - 2) 1) = -1 := by
    have hcψ : Real.cos (-(π / 2)) = cos12 18 := cos_eq_cos12 18 (-1) (by push_cast; ring)
    have hsψ : Real.sin (-(π / 2)) = cos12 12 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 12 (-1) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_18, cos12_12]
    sqrt_ring
  have hlen : snakeT 2 = snakeT 1 + π / 6 := snakeT_succ 1
  have h' := h
  rw [snakeUnit_on0 ht, snakeUnit_on1 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := -(π / 2)) hθ hc h'
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
  have ht1 : t' = snakeT 1 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn0 ht ⟨snakeT_le_succ 0, le_rfl⟩ h

theorem snakeUnit_adj1 {t t' : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2))
    (ht' : t' ∈ Icc (snakeT 2) (snakeT 3)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (π / 6 - -(π / 3)) = cos12 6 := cos_eq_cos12 6 (0) (by push_cast; ring)
  have hθ : Real.cos (π / 6 - -(π / 3)) = 0 := by rw [hθ', cos12_6]
  have hc : coordAt (-(π / 3)) (pt (√3 - 2) 1) = -1 := by
    have hcψ : Real.cos (-(π / 3)) = cos12 20 := cos_eq_cos12 20 (-1) (by push_cast; ring)
    have hsψ : Real.sin (-(π / 3)) = cos12 14 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 14 (-1) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_20, cos12_14]
    sqrt_ring
  have hlen : snakeT 2 = snakeT 1 + π / 6 := snakeT_succ 1
  have h' := h
  rw [snakeUnit_on1 ht, snakeUnit_on2 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := -(π / 3)) hθ hc h'.symm
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
  have ht1 : t = snakeT 2 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn2 ⟨le_rfl, snakeT_le_succ 2⟩ ht' h

theorem snakeUnit_adj2 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 3) (snakeT 4)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (π / 6 - -(π / 3)) = cos12 6 := cos_eq_cos12 6 (0) (by push_cast; ring)
  have hθ : Real.cos (π / 6 - -(π / 3)) = 0 := by rw [hθ', cos12_6]
  have hc : coordAt (-(π / 3)) (pt (1 + √3) (1 + √3)) = -1 := by
    have hcψ : Real.cos (-(π / 3)) = cos12 20 := cos_eq_cos12 20 (-1) (by push_cast; ring)
    have hsψ : Real.sin (-(π / 3)) = cos12 14 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 14 (-1) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_20, cos12_14]
    sqrt_ring
  have hlen : snakeT 4 = snakeT 3 + 7 * π / 6 := snakeT_succ 3
  have h' := h
  rw [snakeUnit_on2 ht, snakeUnit_on3 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := -(π / 3)) hθ hc h'
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
  have ht1 : t' = snakeT 3 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn2 ht ⟨snakeT_le_succ 2, le_rfl⟩ h

theorem snakeUnit_adj3 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 4) (snakeT 5)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (π / 3 - 5 * π / 6) = cos12 18 :=
    cos_eq_cos12 18 (-1) (by push_cast; ring)
  have hθ : Real.cos (π / 3 - 5 * π / 6) = 0 := by rw [hθ', cos12_18]
  have hc : coordAt (5 * π / 6) (pt (1 + √3) (1 + √3)) = -1 := by
    have hcψ : Real.cos (5 * π / 6) = cos12 10 := cos_eq_cos12 10 (0) (by push_cast; ring)
    have hsψ : Real.sin (5 * π / 6) = cos12 4 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 4 (0) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_10, cos12_4]
    sqrt_ring
  have hlen : snakeT 4 = snakeT 3 + 7 * π / 6 := snakeT_succ 3
  have h' := h
  rw [snakeUnit_on3 ht, snakeUnit_on4 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := 5 * π / 6) hθ hc h'.symm
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
  have ht1 : t = snakeT 4 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn4 ⟨le_rfl, snakeT_le_succ 4⟩ ht' h

theorem snakeUnit_adj4 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 5) (snakeT 6)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (π / 3 - 11 * π / 6) = cos12 6 := cos_eq_cos12 6 (-1) (by push_cast; ring)
  have hθ : Real.cos (π / 3 - 11 * π / 6) = 0 := by rw [hθ', cos12_6]
  have hc : coordAt (11 * π / 6) (pt ((1 - √3) / 2) ((1 + √3) / 2)) = -1 := by
    have hcψ : Real.cos (11 * π / 6) = cos12 22 := cos_eq_cos12 22 (0) (by push_cast; ring)
    have hsψ : Real.sin (11 * π / 6) = cos12 16 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 16 (0) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_22, cos12_16]
    sqrt_ring
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have h' := h
  rw [snakeUnit_on4 ht, snakeUnit_on5 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := 11 * π / 6) hθ hc h'
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
  have ht1 : t' = snakeT 5 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn4 ht ⟨snakeT_le_succ 4, le_rfl⟩ h

theorem snakeUnit_adj5 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 6) (snakeT 7)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (5 * π / 6 - 4 * π / 3) = cos12 18 :=
    cos_eq_cos12 18 (-1) (by push_cast; ring)
  have hθ : Real.cos (5 * π / 6 - 4 * π / 3) = 0 := by rw [hθ', cos12_18]
  have hc : coordAt (4 * π / 3) (pt ((1 - √3) / 2) ((1 + √3) / 2)) = -1 := by
    have hcψ : Real.cos (4 * π / 3) = cos12 16 := cos_eq_cos12 16 (0) (by push_cast; ring)
    have hsψ : Real.sin (4 * π / 3) = cos12 10 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 10 (0) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_16, cos12_10]
    sqrt_ring
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  have h' := h
  rw [snakeUnit_on5 ht, snakeUnit_on6 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := 4 * π / 3) hθ hc h'.symm
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
  have ht1 : t = snakeT 6 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn6 ⟨le_rfl, snakeT_le_succ 6⟩ ht' h

theorem snakeUnit_adj6 {t t' : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7))
    (ht' : t' ∈ Icc (snakeT 7) (snakeT 8)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (5 * π / 6 - 4 * π / 3) = cos12 18 :=
    cos_eq_cos12 18 (-1) (by push_cast; ring)
  have hθ : Real.cos (5 * π / 6 - 4 * π / 3) = 0 := by rw [hθ', cos12_18]
  have hc : coordAt (4 * π / 3) (pt (-1 - √3) (1 + √3)) = -1 := by
    have hcψ : Real.cos (4 * π / 3) = cos12 16 := cos_eq_cos12 16 (0) (by push_cast; ring)
    have hsψ : Real.sin (4 * π / 3) = cos12 10 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 10 (0) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_16, cos12_10]
    sqrt_ring
  have hlen : snakeT 8 = snakeT 7 + 7 * π / 6 := snakeT_succ 7
  have h' := h
  rw [snakeUnit_on6 ht, snakeUnit_on7 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := 4 * π / 3) hθ hc h'
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
  have ht1 : t' = snakeT 7 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn6 ht ⟨snakeT_le_succ 6, le_rfl⟩ h

theorem snakeUnit_adj7 {t t' : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8))
    (ht' : t' ∈ Icc (snakeT 8) (snakeT 9)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (2 * π / 3 - π / 6) = cos12 6 := cos_eq_cos12 6 (0) (by push_cast; ring)
  have hθ : Real.cos (2 * π / 3 - π / 6) = 0 := by rw [hθ', cos12_6]
  have hc : coordAt (π / 6) (pt (-1 - √3) (1 + √3)) = -1 := by
    have hcψ : Real.cos (π / 6) = cos12 2 := cos_eq_cos12 2 (0) (by push_cast; ring)
    have hsψ : Real.sin (π / 6) = cos12 20 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 20 (-1) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_2, cos12_20]
    sqrt_ring
  have hlen : snakeT 8 = snakeT 7 + 7 * π / 6 := snakeT_succ 7
  have h' := h
  rw [snakeUnit_on7 ht, snakeUnit_on8 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := π / 6) hθ hc h'.symm
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
  have ht1 : t = snakeT 8 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn8 ⟨le_rfl, snakeT_le_succ 8⟩ ht' h

theorem snakeUnit_adj8 {t t' : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9))
    (ht' : t' ∈ Icc (snakeT 9) (snakeT 10)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (2 * π / 3 - π / 6) = cos12 6 := cos_eq_cos12 6 (0) (by push_cast; ring)
  have hθ : Real.cos (2 * π / 3 - π / 6) = 0 := by rw [hθ', cos12_6]
  have hc : coordAt (π / 6) (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)) = -1 := by
    have hcψ : Real.cos (π / 6) = cos12 2 := cos_eq_cos12 2 (0) (by push_cast; ring)
    have hsψ : Real.sin (π / 6) = cos12 20 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 20 (-1) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_2, cos12_20]
    sqrt_ring
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have h' := h
  rw [snakeUnit_on8 ht, snakeUnit_on9 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := π / 6) hθ hc h'
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
    (by linarith [ht'.1, ht'.2, hlen, Real.pi_pos])
  have ht1 : t' = snakeT 9 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn8 ht ⟨snakeT_le_succ 8, le_rfl⟩ h

theorem snakeUnit_adj9 {t t' : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hc : coordAt (-(π / 12)) (pt (1 - √2) (snakeE - √2)) =
      coordAt (-(π / 12)) (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)) + 2 := by
    have hcψ : Real.cos (-(π / 12)) = cos12 23 := cos_eq_cos12 23 (-1) (by push_cast; ring)
    have hsψ : Real.sin (-(π / 12)) = cos12 17 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 17 (-1) (by push_cast; ring)
    rw [coordAt_pt, coordAt_pt, hcψ, hsψ, cos12_23, cos12_17]
    sqrt_ring
  have hlen : snakeT 10 = snakeT 9 + π / 4 := snakeT_succ 9
  have h' := h
  rw [snakeUnit_on9 ht, snakeUnit_on10 ht'] at h'
  have h1 := (cos_eq_one_of_tangent hc h').1
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
  have ht1 : t = snakeT 10 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn10 ⟨le_rfl, snakeT_le_succ 10⟩ ht' h

theorem snakeUnit_adj10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11))
    (ht' : t' ∈ Icc (snakeT 11) (snakeT 12)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hc : coordAt (π / 4) (pt 1 snakeE) =
      coordAt (π / 4) (pt (1 - √2) (snakeE - √2)) + 2 := by
    have hcψ : Real.cos (π / 4) = cos12 3 := cos_eq_cos12 3 (0) (by push_cast; ring)
    have hsψ : Real.sin (π / 4) = cos12 21 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 21 (-1) (by push_cast; ring)
    rw [coordAt_pt, coordAt_pt, hcψ, hsψ, cos12_3, cos12_21]
    sqrt_ring
  have hlen : snakeT 11 = snakeT 10 + 4 * π / 3 := snakeT_succ 10
  have h' := h
  rw [snakeUnit_on10 ht, snakeUnit_on11 ht'] at h'
  have h1 := (cos_eq_one_of_tangent hc h').1
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
  have ht1 : t = snakeT 11 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn11 ⟨le_rfl, snakeT_le_succ 11⟩ ht' h

theorem snakeUnit_adj11 {t t' : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12))
    (ht' : t' ∈ Icc (snakeT 12) (snakeT 13)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ' : Real.cos (π / 2 - π) = cos12 18 := cos_eq_cos12 18 (-1) (by push_cast; ring)
  have hθ : Real.cos (π / 2 - π) = 0 := by rw [hθ', cos12_18]
  have hc : coordAt (π) (pt 1 snakeE) = -1 := by
    have hcψ : Real.cos (π) = cos12 12 := cos_eq_cos12 12 (0) (by push_cast; ring)
    have hsψ : Real.sin (π) = cos12 6 := by
      rw [← Real.cos_sub_pi_div_two]; exact cos_eq_cos12 6 (0) (by push_cast; ring)
    rw [coordAt_pt, hcψ, hsψ, cos12_12, cos12_6]
    sqrt_ring
  have hlen : snakeT 12 = snakeT 11 + π / 4 := snakeT_succ 11
  have h' := h
  rw [snakeUnit_on11 ht, snakeUnit_on12 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add (φJ := π) hθ hc h'.symm
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
    (by linarith [ht.1, ht.2, hlen, Real.pi_pos])
  have ht1 : t = snakeT 12 := by linarith
  rw [ht1] at h ⊢
  exact snakeUnit_injOn12 ⟨le_rfl, snakeT_le_succ 12⟩ ht' h

theorem snakeUnit_adj12 {t t' : ℝ} (ht : t ∈ Icc (snakeT 12) (snakeT 13))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hθ : Real.cos (π / 2 - π) = 0 := by
    rw [show π / 2 - π = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hc : coordAt π (pt snakeK snakeK) = -snakeK := by simp [coordAt_pt]
  have h' := h
  rw [snakeUnit_on12 ht, snakeUnit_on13 ht'] at h'
  have h1 := cos_eq_one_of_smul_eq_add_smul snakeK_pos.ne' hθ hc h'
  obtain ⟨hu0, hu1⟩ := snakeT13_div_mem ht'
  have h2 := eq_of_cos_sub_eq_one h1 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h3 : (t' - snakeT 13) / snakeK = 0 := by linarith
  rw [div_eq_zero_iff, sub_eq_zero] at h3
  have ht1 : t' = snakeT 13 := h3.resolve_right snakeK_pos.ne'
  rw [ht1] at h ⊢
  exact snakeUnit_injOn12 ht ⟨snakeT_le_succ 12, le_rfl⟩ h

/-! ### Pieces separated by a circle -/

/-- The arc `a8` lies in the union of the half-planes `x ≥ K` and `y ≥ K`. -/
theorem snakeUnit_on13_far {t : ℝ} (ht : t ∈ Icc (snakeT 13) (snakeT 14)) :
    snakeK ≤ coordAt 0 (snakeUnit t) ∨ snakeK ≤ coordAt (π / 2) (snakeUnit t) := by
  obtain ⟨hu0, hu1⟩ := snakeT13_div_mem ht
  have hK := snakeK_pos
  rw [snakeUnit_on13_coordAt 0 ht, snakeUnit_on13_coordAt (π / 2) ht, coordAt_pt, coordAt_pt,
    sub_zero, Real.cos_sub_pi_div_two]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one,
    mul_zero, add_zero, zero_add]
  rcases le_total 0 (π - (t - snakeT 13) / snakeK) with h | h
  · right
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    nlinarith
  · left
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (x := π - (t - snakeT 13) / snakeK) (by linarith) (by linarith)
    nlinarith

theorem snakeUnit_ne_2_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on2_coordAt0_le ht
  have h2 := snakeUnit_on2_coordAt90_le ht
  rw [h] at h1 h2
  rcases snakeUnit_on13_far ht' with h3 | h3 <;> linarith [snakeK_eq, sqrt_three_gt']

theorem snakeUnit_ne_4_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have h1 := snakeUnit_on4_coordAt0_le ht
  have h2 := snakeUnit_on4_coordAt90_le ht
  rw [h] at h1 h2
  rcases snakeUnit_on13_far ht' with h3 | h3 <;> linarith [snakeK_eq, sqrt_three_gt']

/-- The arc `a7` lies inside the circle of the arc `a8`. -/
theorem snakeUnit_ne_3_13 {t t' : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4))
    (ht' : t' ∈ Icc (snakeT 13) (snakeT 14)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  rw [snakeUnit_on3 ht, snakeUnit_on13 ht'] at h
  have h1 := sq_add_sq_of_eq h
  have e : 1 + √3 - snakeK = -1 := by rw [snakeK_eq]; ring
  have hK2 : snakeK ^ 2 = 7 + 4 * √3 := by
    rw [snakeK_eq]
    ring_nf
    rw [sq_sqrt_three]
    ring
  rw [e, hK2] at h1
  have := Real.cos_le_one (-(π / 3) + (t - snakeT 3))
  have := Real.neg_one_le_cos (-(π / 3) + (t - snakeT 3))
  have := Real.sin_le_one (-(π / 3) + (t - snakeT 3))
  have := Real.neg_one_le_sin (-(π / 3) + (t - snakeT 3))
  nlinarith [sqrt_three_gt']

theorem circle_sep_aux {w₀ w₁ c s : ℝ} (h : (w₀ + c) ^ 2 + (w₁ + s) ^ 2 = 1 ^ 2)
    (hcs : s ^ 2 + c ^ 2 = 1) (hw₀ : 0 ≤ w₀) (hw₁ : w₁ ≤ 0) (hc : -(1 / 2) ≤ c)
    (hs : s ≤ -(1 / 2)) (hpos : 0 < w₀ ^ 2 + w₁ ^ 2 - w₀ - w₁) : False := by
  nlinarith [mul_le_mul_of_nonneg_left hc hw₀, mul_le_mul_of_nonpos_left hs hw₁]

/-- The arc `a4` lies outside the closed disk of the arc `a2`. -/
theorem snakeUnit_ne_5_10 {t t' : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6))
    (ht' : t' ∈ Icc (snakeT 10) (snakeT 11)) : snakeUnit t ≠ snakeUnit t' := by
  intro h
  have hlen : snakeT 6 = snakeT 5 + π / 2 := snakeT_succ 5
  rw [snakeUnit_on5 ht, snakeUnit_on10 ht', ← one_smul ℝ (angleDirection (-(13 * π / 12) +
    (t' - snakeT 10)))] at h
  have h1 := sq_add_sq_of_eq h
  have hc := neg_max_cos12_le_cos (θ := 11 * π / 6 - (t - snakeT 5)) (-1) (k₁ := 4) (k₂ := 10)
    (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen], by push_cast; linarith [ht.1, ht.2, hlen]⟩
  have hs := cos_le_max_cos12 (θ := 11 * π / 6 - (t - snakeT 5) - π / 2) 0 (k₁ := 10) (k₂ := 16)
    (by norm_num)
    ⟨by push_cast; linarith [ht.1, ht.2, hlen], by push_cast; linarith [ht.1, ht.2, hlen]⟩
  rw [cos12_4, cos12_10, max_eq_left (by linarith [sqrt_three_gt'])] at hc
  rw [cos12_10, cos12_16, max_eq_right (by linarith [sqrt_three_gt']),
    Real.cos_sub_pi_div_two] at hs
  have hw₀ : (0.04 : ℝ) ≤ (1 - √3) / 2 - (1 - √2) := by sqrt_linarith
  have hw₀' : (1 - √3) / 2 - (1 - √2) ≤ 0.06 := by sqrt_linarith
  have hw₁ : (1 + √3) / 2 - (snakeE - √2) ≤ -0.17 := by rw [snakeE_eq]; sqrt_linarith
  exact circle_sep_aux h1 (Real.sin_sq_add_cos_sq _) (by linarith) (by linarith) hc hs
    (by nlinarith [sq_nonneg ((1 - √3) / 2 - (1 - √2)), sq_nonneg ((1 + √3) / 2 - (snakeE - √2))])

/-! ### Distinct pieces -/

theorem snakeUnit_eq_of_lt0 {j : ℕ} (hij : 0 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 0) (snakeT 1)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj0 ht ht' h
  · exact (snakeUnit_ne_0_2 ht ht' h).elim
  · exact (snakeUnit_ne_0_3 ht ht' h).elim
  · exact (snakeUnit_ne_0_4 ht ht' h).elim
  · exact (snakeUnit_ne_0_5 ht ht' h).elim
  · exact (snakeUnit_ne_0_6 ht ht' h).elim
  · exact (snakeUnit_ne_0_7 ht ht' h).elim
  · exact (snakeUnit_ne_0_8 ht ht' h).elim
  · exact (snakeUnit_ne_0_9 ht ht' h).elim
  · exact (snakeUnit_ne_0_10 ht ht' h).elim
  · exact (snakeUnit_ne_0_11 ht ht' h).elim
  · exact (snakeUnit_ne_0_12 ht ht' h).elim
  · exact (snakeUnit_ne_0_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt1 {j : ℕ} (hij : 1 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 1) (snakeT 2)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj1 ht ht' h
  · exact (snakeUnit_ne_1_3 ht ht' h).elim
  · exact (snakeUnit_ne_1_4 ht ht' h).elim
  · exact (snakeUnit_ne_1_5 ht ht' h).elim
  · exact (snakeUnit_ne_1_6 ht ht' h).elim
  · exact (snakeUnit_ne_1_7 ht ht' h).elim
  · exact (snakeUnit_ne_1_8 ht ht' h).elim
  · exact (snakeUnit_ne_1_9 ht ht' h).elim
  · exact (snakeUnit_ne_1_10 ht ht' h).elim
  · exact (snakeUnit_ne_1_11 ht ht' h).elim
  · exact (snakeUnit_ne_1_12 ht ht' h).elim
  · exact (snakeUnit_ne_1_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt2 {j : ℕ} (hij : 2 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 2) (snakeT 3)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj2 ht ht' h
  · exact (snakeUnit_ne_2_4 ht ht' h).elim
  · exact (snakeUnit_ne_2_5 ht ht' h).elim
  · exact (snakeUnit_ne_2_6 ht ht' h).elim
  · exact (snakeUnit_ne_2_7 ht ht' h).elim
  · exact (snakeUnit_ne_2_8 ht ht' h).elim
  · exact (snakeUnit_ne_2_9 ht ht' h).elim
  · exact (snakeUnit_ne_2_10 ht ht' h).elim
  · exact (snakeUnit_ne_2_11 ht ht' h).elim
  · exact (snakeUnit_ne_2_12 ht ht' h).elim
  · exact (snakeUnit_ne_2_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt3 {j : ℕ} (hij : 3 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 3) (snakeT 4)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj3 ht ht' h
  · exact (snakeUnit_ne_3_5 ht ht' h).elim
  · exact (snakeUnit_ne_3_6 ht ht' h).elim
  · exact (snakeUnit_ne_3_7 ht ht' h).elim
  · exact (snakeUnit_ne_3_8 ht ht' h).elim
  · exact (snakeUnit_ne_3_9 ht ht' h).elim
  · exact (snakeUnit_ne_3_10 ht ht' h).elim
  · exact (snakeUnit_ne_3_11 ht ht' h).elim
  · exact (snakeUnit_ne_3_12 ht ht' h).elim
  · exact (snakeUnit_ne_3_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt4 {j : ℕ} (hij : 4 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 4) (snakeT 5)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj4 ht ht' h
  · exact (snakeUnit_ne_4_6 ht ht' h).elim
  · exact (snakeUnit_ne_4_7 ht ht' h).elim
  · exact (snakeUnit_ne_4_8 ht ht' h).elim
  · exact (snakeUnit_ne_4_9 ht ht' h).elim
  · exact (snakeUnit_ne_4_10 ht ht' h).elim
  · exact (snakeUnit_ne_4_11 ht ht' h).elim
  · exact (snakeUnit_ne_4_12 ht ht' h).elim
  · exact (snakeUnit_ne_4_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt5 {j : ℕ} (hij : 5 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 5) (snakeT 6)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj5 ht ht' h
  · exact (snakeUnit_ne_5_7 ht ht' h).elim
  · exact (snakeUnit_ne_5_8 ht ht' h).elim
  · exact (snakeUnit_ne_5_9 ht ht' h).elim
  · exact (snakeUnit_ne_5_10 ht ht' h).elim
  · exact (snakeUnit_ne_5_11 ht ht' h).elim
  · exact (snakeUnit_ne_5_12 ht ht' h).elim
  · exact (snakeUnit_ne_5_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt6 {j : ℕ} (hij : 6 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 6) (snakeT 7)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj6 ht ht' h
  · exact (snakeUnit_ne_6_8 ht ht' h).elim
  · exact (snakeUnit_ne_6_9 ht ht' h).elim
  · exact (snakeUnit_ne_6_10 ht ht' h).elim
  · exact (snakeUnit_ne_6_11 ht ht' h).elim
  · exact (snakeUnit_ne_6_12 ht ht' h).elim
  · exact (snakeUnit_ne_6_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt7 {j : ℕ} (hij : 7 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 7) (snakeT 8)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj7 ht ht' h
  · exact (snakeUnit_ne_7_9 ht ht' h).elim
  · exact (snakeUnit_ne_7_10 ht ht' h).elim
  · exact (snakeUnit_ne_7_11 ht ht' h).elim
  · exact (snakeUnit_ne_7_12 ht ht' h).elim
  · exact (snakeUnit_ne_7_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt8 {j : ℕ} (hij : 8 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 8) (snakeT 9)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj8 ht ht' h
  · exact (snakeUnit_ne_8_10 ht ht' h).elim
  · exact (snakeUnit_ne_8_11 ht ht' h).elim
  · exact (snakeUnit_ne_8_12 ht ht' h).elim
  · exact (snakeUnit_ne_8_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt9 {j : ℕ} (hij : 9 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 9) (snakeT 10)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj9 ht ht' h
  · exact (snakeUnit_ne_9_11 ht ht' h).elim
  · exact (snakeUnit_ne_9_12 ht ht' h).elim
  · exact (snakeUnit_ne_9_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt10 {j : ℕ} (hij : 10 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 10) (snakeT 11)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj10 ht ht' h
  · exact (snakeUnit_ne_10_12 ht ht' h).elim
  · exact (snakeUnit_ne_10_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt11 {j : ℕ} (hij : 11 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 11) (snakeT 12)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj11 ht ht' h
  · exact (snakeUnit_ne_11_13 ht ht' h).elim

theorem snakeUnit_eq_of_lt12 {j : ℕ} (hij : 12 < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT 12) (snakeT 13)) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  interval_cases j
  · exact snakeUnit_adj12 ht ht' h

theorem snakeUnit_piece_eq {i j : ℕ} (hij : i < j) (hj : j < 14) {t t' : ℝ}
    (ht : t ∈ Icc (snakeT i) (snakeT (i + 1))) (ht' : t' ∈ Icc (snakeT j) (snakeT (j + 1)))
    (h : snakeUnit t = snakeUnit t') : t = t' := by
  have hi : i < 13 := by omega
  interval_cases i
  · exact snakeUnit_eq_of_lt0 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt1 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt2 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt3 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt4 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt5 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt6 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt7 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt8 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt9 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt10 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt11 hij hj ht ht' h
  · exact snakeUnit_eq_of_lt12 hij hj ht ht' h

theorem snakeUnit_injOn_piece {i : ℕ} (hi : i < 14) :
    InjOn snakeUnit (Icc (snakeT i) (snakeT (i + 1))) := by
  interval_cases i
  · exact snakeUnit_injOn0
  · exact snakeUnit_injOn1
  · exact snakeUnit_injOn2
  · exact snakeUnit_injOn3
  · exact snakeUnit_injOn4
  · exact snakeUnit_injOn5
  · exact snakeUnit_injOn6
  · exact snakeUnit_injOn7
  · exact snakeUnit_injOn8
  · exact snakeUnit_injOn9
  · exact snakeUnit_injOn10
  · exact snakeUnit_injOn11
  · exact snakeUnit_injOn12
  · exact snakeUnit_injOn13

/-! ### The first half -/

theorem exists_piece_Icc {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ snakeHalf) :
    ∃ n < 14, v ∈ Icc (snakeT n) (snakeT (n + 1)) := by
  rcases h1.lt_or_eq with h1 | h1
  · obtain ⟨n, hn, h⟩ := exists_piece h0 h1
    exact ⟨n, hn, Ico_subset_Icc_self h⟩
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · rw [h1]
      exact snakeT_le_succ 13
    · rw [h1]
      rfl

theorem snakeUnit_injOn_half : InjOn snakeUnit (Icc 0 snakeHalf) := by
  intro t ht t' ht' h
  obtain ⟨i, hi, hti⟩ := exists_piece_Icc ht.1 ht.2
  obtain ⟨j, hj, htj⟩ := exists_piece_Icc ht'.1 ht'.2
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact snakeUnit_piece_eq hij hj hti htj h
  · exact snakeUnit_injOn_piece hi hti htj h
  · exact (snakeUnit_piece_eq hij hi htj hti h.symm).symm

theorem snakeUnit_upper0 {t : ℝ} (hc : t ∈ Icc (snakeT 0) (snakeT 1)) :
    0 ≤ coordAt (π / 2) (snakeUnit t) ∧
      (0 < coordAt (π / 2) (snakeUnit t) ∨ coordAt 0 (snakeUnit t) < 0) := by
  have hlen : snakeT 1 = snakeT 0 + 2 * √3 := snakeT_succ 0
  rw [snakeUnit_on0 hc, coordAt_smul, coordAt_smul, coordAt_angleDirection,
    coordAt_angleDirection, show π - π / 2 = π / 2 by ring, Real.cos_pi_div_two, sub_zero,
    Real.cos_pi, mul_neg_one]
  refine ⟨by simp, Or.inr ?_⟩
  have := hc.2
  rw [hlen, snakeT_zero] at this
  linarith [snakeK_eq, sqrt_three_lt']

/-- The first half of the unit snake lies in the closed upper half-plane, and its points on the
horizontal axis, other than its final point, have negative abscissa. -/
theorem snakeUnit_upper {t : ℝ} (ht : t ∈ Ico 0 snakeHalf) :
    0 ≤ coordAt (π / 2) (snakeUnit t) ∧
      (0 < coordAt (π / 2) (snakeUnit t) ∨ coordAt 0 (snakeUnit t) < 0) := by
  obtain ⟨n, hn, hnt⟩ := exists_piece ht.1 ht.2
  have hc : t ∈ Icc (snakeT n) (snakeT (n + 1)) := Ico_subset_Icc_self hnt
  interval_cases n
  · exact snakeUnit_upper0 hc
  · rcases hc.1.eq_or_lt with h1 | h1
    · rw [← h1]
      exact snakeUnit_upper0 ⟨snakeT_le_succ 0, le_rfl⟩
    have hlen : snakeT (1 + 1) = snakeT 1 + π / 6 := snakeT_succ 1
    rw [snakeUnit_on1 hc, coordAt_add, coordAt_angleDirection, coordAt_pt,
      Real.cos_sub_pi_div_two]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, zero_add]
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (le_refl (-(π / 2)))
      (by linarith [hc.2, Real.pi_pos])
      (show -(π / 2) < -(π / 2) + (t - snakeT 1) by linarith)
    rw [Real.sin_neg, Real.sin_pi_div_two] at this
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on2_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on3_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on4_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on5_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on6_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on7_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on8_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on9_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on10_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on11_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := snakeUnit_on12_coordAt90_ge hc
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · obtain ⟨hu0, hu1⟩ := snakeT13_div_mem hc
    have hK := snakeK_pos
    have hlt : (t - snakeT 13) / snakeK < 3 * π / 2 := by
      have hlen : snakeT 14 = snakeT 13 + 3 * π * snakeK / 2 := snakeT_succ 13
      rw [div_lt_iff₀ hK]
      linarith [hnt.2]
    rw [snakeUnit_on13_coordAt (π / 2) hc, coordAt_pt, Real.cos_sub_pi_div_two]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, zero_add]
    have hs : -1 < Real.sin (π - (t - snakeT 13) / snakeK) := by
      rcases le_total 0 (π - (t - snakeT 13) / snakeK) with h | h
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)]
      · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (le_refl (-(π / 2))) (by linarith)
          (show -(π / 2) < π - (t - snakeT 13) / snakeK by linarith)
        rwa [Real.sin_neg, Real.sin_pi_div_two] at this
    constructor
    · nlinarith
    · left
      nlinarith

theorem snakeUnit_cross {s s' : ℝ} (hs : s ∈ Ico 0 snakeHalf) (hs' : s' ∈ Ico 0 snakeHalf)
    (h : snakeUnit s = -snakeUnit s') : False := by
  obtain ⟨a1, a2⟩ := snakeUnit_upper hs
  obtain ⟨b1, b2⟩ := snakeUnit_upper hs'
  have e0 := congrArg (coordAt 0) h
  have e1 := congrArg (coordAt (π / 2)) h
  rw [coordAt_neg] at e0 e1
  rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> linarith

theorem snakeUnit_sub_half {t : ℝ} : snakeUnit t = -snakeUnit (t - snakeHalf) := by
  have := snakeUnit_antiperiodic (t - snakeHalf)
  rwa [sub_add_cancel] at this

/-! ### Injectivity on a period -/

theorem snakeUnit_injOn : InjOn snakeUnit (Ico 0 (2 * snakeHalf)) := by
  intro t ht t' ht' h
  have hh := snakeHalf_pos
  rcases lt_or_ge t snakeHalf with h1 | h1 <;> rcases lt_or_ge t' snakeHalf with h2 | h2
  · exact snakeUnit_injOn_half ⟨ht.1, h1.le⟩ ⟨ht'.1, h2.le⟩ h
  · rw [snakeUnit_sub_half (t := t')] at h
    exact (snakeUnit_cross (s' := t' - snakeHalf) ⟨ht.1, h1⟩ ⟨by linarith, by linarith [ht'.2]⟩
      h).elim
  · rw [snakeUnit_sub_half (t := t)] at h
    exact (snakeUnit_cross (s' := t - snakeHalf) ⟨ht'.1, h2⟩ ⟨by linarith, by linarith [ht.2]⟩
      h.symm).elim
  · rw [snakeUnit_sub_half (t := t), snakeUnit_sub_half (t := t'), neg_inj] at h
    have := snakeUnit_injOn_half ⟨by linarith, by linarith [ht.2]⟩
      ⟨by linarith, by linarith [ht'.2]⟩ h
    linarith

theorem snake_injOn : InjOn snake (Ico 0 snakePeriod) := by
  intro t ht t' ht' h
  have hr := snakeRadius_pos
  rw [snake_eq, snake_eq] at h
  have h' := smul_right_injective P hr.ne' h
  have hm : ∀ s ∈ Ico 0 snakePeriod, s / snakeRadius ∈ Ico 0 (2 * snakeHalf) := by
    intro s hs
    refine ⟨div_nonneg hs.1 hr.le, ?_⟩
    rw [div_lt_iff₀ hr]
    have := hs.2
    rw [snakePeriod] at this
    linarith
  have := snakeUnit_injOn (hm t ht) (hm t' ht') h'
  rwa [div_left_inj₀ hr.ne'] at this

/-- The snake is a Jordan curve. -/
theorem snake_isJordanLoop : IsJordanLoop snake :=
  ⟨continuous_snake, snakePeriod, snakePeriod_pos, snake_periodic, snake_injOn⟩

end Drawable

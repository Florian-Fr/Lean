module

public import UnitSphereFib.Construction

@[expose] public section

/-!
# The line `Q_y ∩ Q_z` and the chords of `S_y` and `S_z` on it

For distinct `y, z ∈ ℝ^{n+1}` the subspaces `Q_y` and `Q_z` of Example 3.1 meet in the line
`ℓ = ℝ v` with direction

  `v = (y - z, (⟪J_m y, z⟫)_m)`  (`Ex31.v`, `Ex31.mem_Q_inter_Q_iff`),

and `‖v‖² = ‖y - z‖² + ‖y‖² ‖z‖² - ⟪y, z⟫²` (`Ex31.norm_v_sq`, from Parseval). The point of `ℓ`
nearest to `(y, 0)` is `c_y = (⟪y, y - z⟫ / ‖v‖²) v` (`Ex31.c J y z`; `c_z = Ex31.c J z y`), at
distance `d_y` (`Ex31.dY`) with `d_y² = ‖y‖² - ⟪y, y - z⟫² / ‖v‖²`; with
`r_y = √(1 - d_y²)` (`Ex31.r`), for `‖y‖ < 1` the sphere `S_y` meets `ℓ` exactly in
`c_y ± r_y v / ‖v‖` (`Ex31.mem_S_inter_line_iff`), and `‖c_y - c_z‖ = ‖y - z‖² / ‖v‖`
(`Ex31.dist_c`).

The second component of `v` is `(⟪J_m y, z⟫)_m = (-⟪y, J_m z⟫)_m`; with this sign `v` lies in
both `Q_y` and `Q_z` for the vectors `u_m(y) = (J_m y, e_m)` spanning `P_y`.

The geometry of a line through the origin is in the section `Line`: `foot v Y` is the foot of
the perpendicular from `Y` to `ℝ v`, and `‖t v - Y‖² = (t - ⟪Y, v⟫ / ‖v‖²)² ‖v‖² + d²` with `d`
the distance from `Y` to the line (`norm_smul_sub_sq`).
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace UnitSphereFib

section Line

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The foot of the perpendicular from `Y` to the line `ℝ v`. -/
def foot (v Y : V) : V := (⟪Y, v⟫ / ‖v‖ ^ 2) • v

theorem foot_neg (v Y : V) : foot (-v) Y = foot v Y := by
  simp only [foot, inner_neg_right, norm_neg, neg_div, smul_neg, neg_smul, neg_neg]

theorem inner_sub_foot {v : V} (hv : v ≠ 0) (Y : V) : ⟪v, Y - foot v Y⟫ = 0 := by
  have hN : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [foot, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hN, real_inner_comm, sub_self]

theorem dist_foot_sq {v : V} (hv : v ≠ 0) (Y : V) :
    dist Y (foot v Y) ^ 2 = ‖Y‖ ^ 2 - ⟪Y, v⟫ ^ 2 / ‖v‖ ^ 2 := by
  have hN : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [dist_eq_norm, foot, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- `‖t v - Y‖² = (t - ⟪Y, v⟫ / ‖v‖²)² ‖v‖² + dist(Y, ℝ v)²`. -/
theorem norm_smul_sub_sq {v : V} (hv : v ≠ 0) (t : ℝ) (Y : V) :
    ‖t • v - Y‖ ^ 2 = (t - ⟪Y, v⟫ / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 + dist Y (foot v Y) ^ 2 := by
  have h : t • v - Y = (t - ⟪Y, v⟫ / ‖v‖ ^ 2) • v - (Y - foot v Y) := by
    rw [foot, sub_smul]
    abel
  rw [h, norm_sub_sq_real, real_inner_smul_left, inner_sub_foot hv, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, dist_eq_norm]
  ring

end Line

namespace Ex31

variable {n : ℕ} (J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1))

/-- The direction `v = (y - z, (⟪J_m y, z⟫)_m)` of the line `Q_y ∩ Q_z`. -/
def v (y z : Euc (n + 1)) : Euc (2 * n + 1) := pt (y - z) (WithLp.toLp 2 fun m => ⟪J m y, z⟫)

/-- The point `c_y` of the line `ℝ v(y, z)` nearest to `(y, 0)`; `c_z` is `c J z y`. -/
def c (y z : Euc (n + 1)) : Euc (2 * n + 1) := foot (v J y z) (pt y 0)

/-- The distance `d_y` from `(y, 0)` to the line `ℝ v(y, z)`. -/
def dY (y z : Euc (n + 1)) : ℝ := dist (pt y 0) (c J y z)

/-- The half-length `r_y = √(1 - d_y²)` of the chord of `S_y` on the line `ℝ v(y, z)`. -/
def r (y z : Euc (n + 1)) : ℝ := √(1 - dY J y z ^ 2)

variable {J}

theorem inner_pt_v (w y z : Euc (n + 1)) : ⟪pt w 0, v J y z⟫ = ⟪w, y - z⟫ := by
  rw [v, inner_pt_pt, inner_zero_left, add_zero]

theorem norm_v_sq_eq (y z : Euc (n + 1)) :
    ‖v J y z‖ ^ 2 = ‖y - z‖ ^ 2 + ∑ m, ⟪J m y, z⟫ ^ 2 := by
  rw [v, norm_pt_sq, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun m => ⟪J m y, z⟫)]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sub_sq_le_norm_v_sq (y z : Euc (n + 1)) : ‖y - z‖ ^ 2 ≤ ‖v J y z‖ ^ 2 := by
  rw [norm_v_sq_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_v_pos {y z : Euc (n + 1)} (hyz : y ≠ z) : 0 < ‖v J y z‖ := by
  have h1 : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
  have h2 := norm_sub_sq_le_norm_v_sq (J := J) y z
  nlinarith [norm_nonneg (v J y z)]

theorem v_ne_zero {y z : Euc (n + 1)} (hyz : y ≠ z) : v J y z ≠ 0 :=
  norm_pos_iff.1 (norm_v_pos hyz)

open TauCeti in
/-- `‖v‖² = ‖y - z‖² + ‖y‖² ‖z‖² - ⟪y, z⟫²` (equation (1) of arXiv:2210.13981). -/
theorem norm_v_sq (hJ : IsHurwitzRadonFamily n J) (y z : Euc (n + 1)) :
    ‖v J y z‖ ^ 2 = ‖y - z‖ ^ 2 + ‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫ ^ 2 := by
  rw [norm_v_sq_eq, parseval hJ y z]
  ring

open TauCeti in
theorem v_swap (hJ : IsHurwitzRadonFamily n J) (y z : Euc (n + 1)) : v J z y = -v J y z := by
  rw [v, v, ← pt_neg, neg_sub]
  congr 1
  ext m
  simp only [PiLp.neg_apply]
  rw [hJ.skew_adjoint, real_inner_comm]

open TauCeti in
/-- `c_z`, the point of `ℓ` nearest to `(z, 0)`, computed with the direction `v(y, z)`. -/
theorem c_swap (hJ : IsHurwitzRadonFamily n J) (y z : Euc (n + 1)) :
    c J z y = foot (v J y z) (pt z 0) := by
  rw [c, v_swap hJ, foot_neg]

open TauCeti in
theorem v_mem_Q_left (hJ : IsHurwitzRadonFamily n J) (y z : Euc (n + 1)) : v J y z ∈ Q J y := by
  rw [v, pt_mem_Q_iff]
  intro m
  simp only [inner_sub_right, inner_apply_self hJ]
  ring

open TauCeti in
theorem v_mem_Q_right (hJ : IsHurwitzRadonFamily n J) (y z : Euc (n + 1)) :
    v J y z ∈ Q J z := by
  rw [v, pt_mem_Q_iff]
  intro m
  simp only [inner_sub_right, inner_apply_self hJ]
  rw [hJ.skew_adjoint, real_inner_comm]
  ring

open TauCeti in
/-- For `y ≠ z`, `Q_y ∩ Q_z` is the line `ℝ v`. -/
theorem mem_Q_inter_Q_iff (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hyz : y ≠ z)
    {x : Euc (2 * n + 1)} : x ∈ Q J y ∧ x ∈ Q J z ↔ ∃ t : ℝ, x = t • v J y z := by
  constructor
  · rintro ⟨hy, hz⟩
    obtain ⟨a, b, rfl⟩ := exists_eq_pt x
    rw [pt_mem_Q_iff] at hy hz
    set w := y - z with hw
    have hw0 : w ≠ 0 := sub_ne_zero.2 hyz
    have hwpos : 0 < ‖w‖ ^ 2 := by positivity
    have horth : ∀ m, ⟪J m w, a⟫ = 0 := fun m => by
      have := (hy m).symm.trans (hz m)
      rw [hw, map_sub, inner_sub_left]
      linarith
    set t := ⟪w, a⟫ / ‖w‖ ^ 2 with ht
    have ha : a = t • w := by
      have hp := parseval hJ w (a - t • w)
      have h1 : ⟪w, a - t • w⟫ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ht,
          div_mul_cancel₀ _ hwpos.ne', sub_self]
      have h2 : ∀ m, ⟪J m w, a - t • w⟫ = 0 := fun m => by
        rw [inner_sub_right, real_inner_smul_right, horth m, real_inner_comm,
          hJ.inner_self_eq_zero, mul_zero, sub_zero]
      simp only [h1, h2] at hp
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        add_zero, mul_eq_zero, pow_eq_zero_iff, norm_eq_zero, hw0, false_or] at hp
      exact sub_eq_zero.1 hp
    refine ⟨t, ?_⟩
    rw [v, ← pt_smul, ← ha]
    congr 1
    ext m
    rw [hy m, ha, PiLp.smul_apply, smul_eq_mul, inner_smul_right, hw, inner_sub_right,
      inner_apply_self hJ]
    ring
  · rintro ⟨t, rfl⟩
    exact ⟨(Q J y).smul_mem t (v_mem_Q_left hJ y z), (Q J z).smul_mem t (v_mem_Q_right hJ y z)⟩

theorem dY_sq {y z : Euc (n + 1)} (hyz : y ≠ z) :
    dY J y z ^ 2 = ‖y‖ ^ 2 - ⟪y, y - z⟫ ^ 2 / ‖v J y z‖ ^ 2 := by
  rw [dY, c, dist_foot_sq (v_ne_zero hyz), inner_pt_v, norm_pt_sq]
  simp

theorem dY_sq_le {y z : Euc (n + 1)} (hyz : y ≠ z) : dY J y z ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [dY_sq hyz]
  have := norm_v_pos (J := J) hyz
  have : 0 ≤ ⟪y, y - z⟫ ^ 2 / ‖v J y z‖ ^ 2 := by positivity
  linarith

theorem r_sq {y z : Euc (n + 1)} (hyz : y ≠ z) (hy : ‖y‖ < 1) :
    r J y z ^ 2 = 1 - dY J y z ^ 2 := by
  have := dY_sq_le (J := J) hyz
  rw [r, Real.sq_sqrt]
  nlinarith [norm_nonneg y]

theorem r_pos {y z : Euc (n + 1)} (hyz : y ≠ z) (hy : ‖y‖ < 1) : 0 < r J y z := by
  have := dY_sq_le (J := J) hyz
  rw [r, Real.sqrt_pos]
  nlinarith [norm_nonneg y]

/-- `r_y = √(‖v‖² (1 - ‖y‖²) + ⟪y, y - z⟫²) / ‖v‖`. -/
theorem r_eq {y z : Euc (n + 1)} (hyz : y ≠ z) :
    r J y z = √(‖v J y z‖ ^ 2 * (1 - ‖y‖ ^ 2) + ⟪y, y - z⟫ ^ 2) / ‖v J y z‖ := by
  have hN := norm_v_pos (J := J) hyz
  have h : 1 - (‖y‖ ^ 2 - ⟪y, y - z⟫ ^ 2 / ‖v J y z‖ ^ 2) =
      (‖v J y z‖ ^ 2 * (1 - ‖y‖ ^ 2) + ⟪y, y - z⟫ ^ 2) / ‖v J y z‖ ^ 2 := by
    field_simp
    ring
  rw [r, dY_sq hyz, h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hN.le]

/-- The position of `(t v)` relative to `(y, 0)`:
`‖t v - (y, 0)‖² = (t - ⟪y, y - z⟫ / ‖v‖²)² ‖v‖² + d_y²`. -/
theorem norm_smul_v_sub_left {y z : Euc (n + 1)} (hyz : y ≠ z) (t : ℝ) :
    ‖t • v J y z - pt y 0‖ ^ 2 =
      (t - ⟪y, y - z⟫ / ‖v J y z‖ ^ 2) ^ 2 * ‖v J y z‖ ^ 2 + dY J y z ^ 2 := by
  rw [norm_smul_sub_sq (v_ne_zero hyz), inner_pt_v]
  rfl

open TauCeti in
/-- The position of `(t v)` relative to `(z, 0)`:
`‖t v - (z, 0)‖² = (t - ⟪z, y - z⟫ / ‖v‖²)² ‖v‖² + d_z²`. -/
theorem norm_smul_v_sub_right (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hyz : y ≠ z)
    (t : ℝ) : ‖t • v J y z - pt z 0‖ ^ 2 =
      (t - ⟪z, y - z⟫ / ‖v J y z‖ ^ 2) ^ 2 * ‖v J y z‖ ^ 2 + dY J z y ^ 2 := by
  rw [norm_smul_sub_sq (v_ne_zero hyz), inner_pt_v, dY, c_swap hJ]

open TauCeti in
/-- `d = ‖c_y - c_z‖ = ‖y - z‖² / ‖v‖`. -/
theorem dist_c (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hyz : y ≠ z) :
    dist (c J y z) (c J z y) = ‖y - z‖ ^ 2 / ‖v J y z‖ := by
  have hN := norm_v_pos (J := J) hyz
  rw [c_swap hJ y z, c, foot, foot, inner_pt_v, inner_pt_v, dist_eq_norm, ← sub_smul, norm_smul,
    ← sub_div, ← inner_sub_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  field_simp

open TauCeti in
/-- `S_y ∩ ℓ = {c_y ± r_y v / ‖v‖}` for `‖y‖ < 1`. -/
theorem mem_S_inter_line_iff (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hyz : y ≠ z)
    (hy : ‖y‖ < 1) {x : Euc (2 * n + 1)} (hx : x ∈ Q J y ∧ x ∈ Q J z) :
    x ∈ (S J y).carrier ↔
      x = c J y z + (r J y z / ‖v J y z‖) • v J y z ∨
        x = c J y z - (r J y z / ‖v J y z‖) • v J y z := by
  obtain ⟨t, rfl⟩ := (mem_Q_inter_Q_iff hJ hyz).1 hx
  have hN := norm_v_pos (J := J) hyz
  have hv := v_ne_zero (J := J) hyz
  set α := ⟪y, y - z⟫ / ‖v J y z‖ ^ 2 with hα
  have hc : c J y z = α • v J y z := by rw [c, foot, inner_pt_v]
  rw [mem_carrier_S_iff hJ, hc, ← add_smul, ← sub_smul]
  simp only [hx.1, true_and]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_smul_v_sub_left hyz,
    (smul_left_injective ℝ hv).eq_iff, (smul_left_injective ℝ hv).eq_iff, ← hα]
  have hr := r_sq (J := J) hyz hy
  constructor
  · intro h
    have h2 : ((t - α) * ‖v J y z‖) ^ 2 = r J y z ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3 <;> [left; right] <;>
      · field_simp
        linarith
  · rintro (h | h) <;>
    · rw [h]
      field_simp
      nlinarith

end Ex31

end UnitSphereFib

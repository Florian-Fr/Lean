import SphericalRips.RipsLift

/-!
# Determinants and cross products in `ℝ³`

Elementary linear algebra in `Eu 3` used in the proof of Katz's tiling lemma
(`SphericalRips.RipsKatzProof*`): the triple product `det3 x y z = ⟪x × y, z⟫`, its symmetries,
**Cramer's identity** `det(y,z,w) x - det(x,z,w) y + det(x,y,w) z - det(x,y,z) w = 0`, the Gram
identity for orthogonal triples, and the consequences used later (a vector in the kernel of
`det3 u v ·` lies in `span {u, v}`; two functionals vanishing on a plane are proportional).
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-- The triple product `⟪x × y, z⟫` in `ℝ³`. -/
def det3 (x y z : Eu 3) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) + x 2 * (y 0 * z 1 - y 1 * z 0)

/-- The cross product in `ℝ³`. -/
def cross3 (x y : Eu 3) : Eu 3 :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem inner_coords3 (x y : Eu 3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_cross3 (x y z : Eu 3) : ⟪cross3 x y, z⟫ = det3 x y z := by
  rw [inner_coords3]; simp [cross3, det3]; ring

theorem det3_cycle (x y z : Eu 3) : det3 y z x = det3 x y z := by
  unfold det3; ring

theorem det3_swap12 (x y z : Eu 3) : det3 y x z = -det3 x y z := by
  unfold det3; ring

theorem det3_swap23 (x y z : Eu 3) : det3 x z y = -det3 x y z := by
  unfold det3; ring

theorem det3_swap13 (x y z : Eu 3) : det3 z y x = -det3 x y z := by
  unfold det3; ring

theorem det3_self12 (x z : Eu 3) : det3 x x z = 0 := by
  unfold det3; ring

theorem det3_self23 (x y : Eu 3) : det3 x y y = 0 := by
  unfold det3; ring

theorem det3_self13 (x y : Eu 3) : det3 x y x = 0 := by
  unfold det3; ring

/-! ## Linearity -/

theorem det3_add3 (x y z w : Eu 3) : det3 x y (z + w) = det3 x y z + det3 x y w := by
  simp [det3]; ring

theorem det3_smul3 (x y z : Eu 3) (r : ℝ) : det3 x y (r • z) = r * det3 x y z := by
  simp [det3]; ring

theorem det3_neg3 (x y z : Eu 3) : det3 x y (-z) = -det3 x y z := by
  simp [det3]; ring

theorem det3_sub3 (x y z w : Eu 3) : det3 x y (z - w) = det3 x y z - det3 x y w := by
  simp [det3]; ring

theorem det3_zero3 (x y : Eu 3) : det3 x y 0 = 0 := by
  simp [det3]

theorem det3_add2 (x y z w : Eu 3) : det3 x (y + w) z = det3 x y z + det3 x w z := by
  simp [det3]; ring

theorem det3_smul2 (x y z : Eu 3) (r : ℝ) : det3 x (r • y) z = r * det3 x y z := by
  simp [det3]; ring

theorem det3_sub2 (x y z w : Eu 3) : det3 x (y - w) z = det3 x y z - det3 x w z := by
  simp [det3]; ring

theorem det3_add1 (x y z w : Eu 3) : det3 (x + w) y z = det3 x y z + det3 w y z := by
  simp [det3]; ring

theorem det3_smul1 (x y z : Eu 3) (r : ℝ) : det3 (r • x) y z = r * det3 x y z := by
  simp [det3]; ring

theorem det3_sub1 (x y z w : Eu 3) : det3 (x - w) y z = det3 x y z - det3 w y z := by
  simp [det3]; ring

theorem det3_sum3 {ι : Type*} (s : Finset ι) (x y : Eu 3) (f : ι → ℝ) (v : ι → Eu 3) :
    det3 x y (∑ i ∈ s, f i • v i) = ∑ i ∈ s, f i * det3 x y (v i) := by
  rw [← inner_cross3, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_cross3]

/-- The linear functional `det3 x y ·`. -/
def detL (x y : Eu 3) : Eu 3 →ₗ[ℝ] ℝ where
  toFun z := det3 x y z
  map_add' z w := det3_add3 x y z w
  map_smul' r z := by rw [det3_smul3]; rfl

theorem detL_apply (x y z : Eu 3) : detL x y z = det3 x y z := rfl

/-! ## Cramer's identity -/

/-- **Cramer's identity** in `ℝ³`. -/
theorem cramer (x y z w : Eu 3) :
    det3 y z w • x - det3 x z w • y + det3 x y w • z - det3 x y z • w = 0 := by
  ext i
  fin_cases i <;> simp [det3] <;> ring

/-- Coordinates with respect to a basis `x, y, z` with `det3 x y z ≠ 0`. -/
theorem eq_cramer {x y z : Eu 3} (h : det3 x y z ≠ 0) (w : Eu 3) :
    w = (det3 w y z / det3 x y z) • x + (det3 x w z / det3 x y z) • y +
      (det3 x y w / det3 x y z) • z := by
  have e := cramer x y z w
  have e2 : det3 x y z • w = det3 y z w • x - det3 x z w • y + det3 x y w • z :=
    (sub_eq_zero.1 e).symm
  have h1 : det3 w y z = det3 y z w := (det3_cycle w y z).symm.trans (by rw [det3_cycle])
  have h2 : det3 x w z = -det3 x z w := by rw [det3_swap23]
  rw [h1, h2]
  apply smul_right_injective (Eu 3) h
  simp only [smul_add, smul_smul]
  rw [e2]
  rw [mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, neg_smul, ← sub_eq_add_neg]

/-- A vector `w` with `det3 u v w = 0` lies in the span of `u` and `v`, given a `z` with
`det3 u v z ≠ 0`. -/
theorem eq_of_det3_eq_zero {u v z : Eu 3} (h : det3 u v z ≠ 0) {w : Eu 3} (hw : det3 u v w = 0) :
    w = (det3 w v z / det3 u v z) • u + (det3 u w z / det3 u v z) • v := by
  have := eq_cramer h w
  rw [hw, zero_div, zero_smul, add_zero] at this
  exact this

/-! ## Gram identity and independence -/

theorem det3_sq (x y z : Eu 3) :
    det3 x y z ^ 2 = ⟪x, x⟫ * (⟪y, y⟫ * ⟪z, z⟫ - ⟪y, z⟫ ^ 2) - ⟪x, y⟫ * (⟪x, y⟫ * ⟪z, z⟫ -
      ⟪y, z⟫ * ⟪x, z⟫) + ⟪x, z⟫ * (⟪x, y⟫ * ⟪y, z⟫ - ⟪y, y⟫ * ⟪x, z⟫) := by
  simp only [inner_coords3, det3]; ring

theorem det3_cross3 (x y : Eu 3) : det3 x y (cross3 x y) = ⟪cross3 x y, cross3 x y⟫ := by
  rw [inner_cross3]

theorem cross3_inner_left (x y : Eu 3) : ⟪cross3 x y, x⟫ = 0 := by
  rw [inner_cross3, det3_self13]

theorem cross3_inner_right (x y : Eu 3) : ⟪cross3 x y, y⟫ = 0 := by
  rw [inner_cross3, det3_self23]

/-- If `u, v` are linearly independent (not proportional), `det3 u v (u × v) > 0`. -/
theorem det3_cross3_pos {u v : Eu 3} (h : cross3 u v ≠ 0) : 0 < det3 u v (cross3 u v) := by
  rw [det3_cross3]; exact real_inner_self_pos.2 h

theorem cross3_eq_zero_iff_parallel {u v : Eu 3} (hu : u ≠ 0) :
    cross3 u v = 0 ↔ ∃ t : ℝ, v = t • u := by
  constructor
  · intro h
    have h0 : u 0 * v 1 - u 1 * v 0 = 0 ∧ u 1 * v 2 - u 2 * v 1 = 0 ∧
        u 2 * v 0 - u 0 * v 2 = 0 := by
      have e0 := congrArg (fun w : Eu 3 => w 0) h
      have e1 := congrArg (fun w : Eu 3 => w 1) h
      have e2 := congrArg (fun w : Eu 3 => w 2) h
      simp [cross3] at e0 e1 e2
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨h01, h12, h20⟩ := h0
    have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hu
      ext i; fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2]
    rcases hu' with h | h | h
    · refine ⟨v 0 / u 0, ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> linarith
    · refine ⟨v 1 / u 1, ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> linarith
    · refine ⟨v 2 / u 2, ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · rintro ⟨t, rfl⟩
    ext i; fin_cases i <;> simp [cross3] <;> ring

/-- Three pairwise orthogonal nonzero vectors have nonzero determinant. -/
theorem det3_ne_zero_of_orthogonal {x y z : Eu 3} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : ⟪x, y⟫ = 0) (hxz : ⟪x, z⟫ = 0) (hyz : ⟪y, z⟫ = 0) : det3 x y z ≠ 0 := by
  intro h
  have e := det3_sq x y z
  rw [h, hxy, hxz, hyz] at e
  have := real_inner_self_pos.2 hx
  have := real_inner_self_pos.2 hy
  have := real_inner_self_pos.2 hz
  have : ⟪x, x⟫ * (⟪y, y⟫ * ⟪z, z⟫) = 0 := by nlinarith
  have : 0 < ⟪x, x⟫ * (⟪y, y⟫ * ⟪z, z⟫) := by positivity
  linarith

/-- A vector orthogonal to three vectors with nonzero determinant is zero. -/
theorem eq_zero_of_orthogonal3 {x y z w : Eu 3} (h : det3 x y z ≠ 0) (hx : ⟪w, x⟫ = 0)
    (hy : ⟪w, y⟫ = 0) (hz : ⟪w, z⟫ = 0) : w = 0 := by
  have e := eq_cramer h w
  have : ⟪w, w⟫ = 0 := by
    nth_rewrite 2 [e]
    simp only [inner_add_right, inner_smul_right, hx, hy, hz, mul_zero, add_zero]
  exact inner_self_eq_zero.1 this

/-- Two linear functionals `⟪m, ·⟫`, `det3 u v ·` with `m ⊥ u, v` are proportional. -/
theorem inner_eq_smul_det3 {u v m : Eu 3} (huv : cross3 u v ≠ 0) (hu : ⟪m, u⟫ = 0)
    (hv : ⟪m, v⟫ = 0) : ∃ κ : ℝ, ∀ z, ⟪m, z⟫ = κ * det3 u v z := by
  set c := cross3 u v
  have hdet : det3 u v c ≠ 0 := (det3_cross3_pos huv).ne'
  refine ⟨⟪m, c⟫ / det3 u v c, fun z => ?_⟩
  have ez := eq_cramer hdet z
  conv_lhs => rw [ez]
  simp only [inner_add_right, inner_smul_right, hu, hv, mul_zero, zero_add]
  field_simp

end SphericalRips

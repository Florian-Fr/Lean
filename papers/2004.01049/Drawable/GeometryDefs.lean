module

public import Drawable.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Planar coordinates and dissections

The oriented rectangles and cyclic family of rays in Definitions 4.4 and 4.5 of
arXiv:2004.01049.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace Drawable

/-- Counterclockwise rotation by a right angle. -/
def perp (e : P) : P := pt (-e 1) (e 0)

@[simp]theorem perp_zero (e : P) : perp e 0 = -e 1 := rfl
@[simp]theorem perp_one (e : P) : perp e 1 = e 0 := rfl

/-- Rotation through angle `θ`. -/
def rotate (θ : ℝ) (e : P) : P :=
  pt (Real.cos θ * e 0 - Real.sin θ * e 1)
    (Real.sin θ * e 0 + Real.cos θ * e 1)

/-- Coordinates in the oriented orthonormal frame based at `O` with first vector `e`. -/
def frame (O e : P) (u v : ℝ) : P := O + u • e + v • perp e

@[simp]theorem frame_zero_zero (O e : P) : frame O e 0 0 = O := by
  simp [frame]

@[simp]theorem frame_apply_zero (O e : P) (u v : ℝ) :
    frame O e u v 0 = O 0 + u * e 0 - v * e 1 := by
  simp [frame, sub_eq_add_neg]

@[simp]theorem frame_apply_one (O e : P) (u v : ℝ) :
    frame O e u v 1 = O 1 + u * e 1 + v * e 0 := by
  simp [frame]

theorem norm_sq_coordinates (x : P) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x

theorem dist_sq_coordinates (x y : P) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_coordinates]
  rfl

theorem norm_perp (e : P) : ‖perp e‖ = ‖e‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm_sq_coordinates, add_comm]

@[simp]theorem perp_neg (e : P) : perp (-e) = -perp e := by
  ext i
  fin_cases i <;> simp [perp, pt]

theorem frame_neg (O e : P) (u v : ℝ) : frame O (-e) u v = frame O e (-u) (-v) := by
  simp [frame, perp_neg, smul_neg, neg_smul]

theorem frame_dist_sq (O e : P) (he : ‖e‖ = 1) (u v : ℝ) :
    dist (frame O e u v) O ^ 2 = u ^ 2 + v ^ 2 := by
  have he' : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    simpa [he] using (norm_sq_coordinates e).symm
  rw [dist_sq_coordinates]
  simp only [frame_apply_zero, frame_apply_one]
  calc
    _ = (u ^ 2 + v ^ 2) * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
    _ = u ^ 2 + v ^ 2 := by rw [he']; ring

theorem frame_dist (O e : P) (he : ‖e‖ = 1) (u v w : ℝ) :
    dist (frame O e u v) (frame O e u w) = |v - w| := by
  apply (sq_eq_sq₀ (dist_nonneg) (abs_nonneg _)).mp
  rw [sq_abs, dist_sq_coordinates]
  simp only [frame_apply_zero, frame_apply_one]
  have he' : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    simpa [he] using (norm_sq_coordinates e).symm
  calc
    _ = (v - w) ^ 2 * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
    _ = (v - w) ^ 2 := by rw [he']; ring

theorem rotate_add (θ ψ : ℝ) (e : P) :
    rotate θ (rotate ψ e) = rotate (θ + ψ) e := by
  ext i
  fin_cases i <;> simp [rotate, pt, Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem rotate_zero (e : P) : rotate 0 e = e := by
  ext i
  fin_cases i <;> simp [rotate, pt]

@[simp] theorem rotate_neg_rotate (θ : ℝ) (e : P) : rotate (-θ) (rotate θ e) = e := by
  rw [rotate_add, neg_add_cancel, rotate_zero]

theorem rotate_ray_frame (O e : P) (L θ : ℝ) :
    O + L • rotate θ e = frame O e (L * Real.cos θ) (L * Real.sin θ) := by
  ext i
  fin_cases i <;> simp [rotate, frame, perp, pt] <;> ring

/-- The unit vector at angle `θ`. -/
def angleDirection (θ : ℝ) : P := pt (Real.cos θ) (Real.sin θ)

theorem norm_angleDirection (θ : ℝ) : ‖angleDirection θ‖ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  have hsq := norm_sq_coordinates (angleDirection θ)
  simp only [angleDirection, pt_zero, pt_one] at hsq
  change ‖pt (Real.cos θ) (Real.sin θ)‖ = 1
  nlinarith [norm_nonneg (pt (Real.cos θ) (Real.sin θ))]

theorem rotate_angleDirection (θ ψ : ℝ) :
    rotate θ (angleDirection ψ) = angleDirection (θ + ψ) := by
  ext i
  fin_cases i <;> simp [rotate, angleDirection, pt, Real.cos_add, Real.sin_add]

@[simp] theorem angleDirection_add_two_pi (θ : ℝ) :
    angleDirection (θ + 2 * Real.pi) = angleDirection θ := by
  simp [angleDirection]

/-- The coordinate parallel to a unit direction. -/
def along (e q : P) : ℝ := q 0 * e 0 + q 1 * e 1

/-- The coordinate perpendicular to a unit direction. -/
def across (e q : P) : ℝ := q 1 * e 0 - q 0 * e 1

theorem frame_coordinates (O e c : P) (he : ‖e‖ = 1) :
    frame O e (along e (c - O)) (across e (c - O)) = c := by
  have he' : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    simpa [he] using (norm_sq_coordinates e).symm
  ext i
  fin_cases i
  · change frame O e (along e (c - O)) (across e (c - O)) 0 = c 0
    simp only [frame_apply_zero, along, across, PiLp.sub_apply]
    calc
      _ = O 0 + (c 0 - O 0) * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
      _ = c 0 := by rw [he']; ring
  · change frame O e (along e (c - O)) (across e (c - O)) 1 = c 1
    simp only [frame_apply_one, along, across, PiLp.sub_apply]
    calc
      _ = O 1 + (c 1 - O 1) * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
      _ = c 1 := by rw [he']; ring

theorem frame_dist_frame_sq (O e : P) (he : ‖e‖ = 1) (u v x y : ℝ) :
    dist (frame O e u v) (frame O e x y) ^ 2 = (u - x) ^ 2 + (v - y) ^ 2 := by
  have he' : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    simpa [he] using (norm_sq_coordinates e).symm
  rw [dist_sq_coordinates]
  simp only [frame_apply_zero, frame_apply_one]
  calc
    _ = ((u - x) ^ 2 + (v - y) ^ 2) * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
    _ = (u - x) ^ 2 + (v - y) ^ 2 := by rw [he']; ring

theorem dist_frame_coordinates (O e c : P) (he : ‖e‖ = 1) (u v : ℝ) :
    dist (frame O e u v) c ^ 2 =
      (u - along e (c - O)) ^ 2 + (v - across e (c - O)) ^ 2 := by
  conv_lhs => rw [← frame_coordinates O e c he]
  exact frame_dist_frame_sq O e he _ _ _ _

/-- The open rectangle on the counterclockwise side of a ray. -/
def positiveRectangle (O e : P) (a b d : ℝ) : Set P :=
  {x | ∃ u ∈ Ioo a b, ∃ v ∈ Ioo 0 d, x = frame O e u v}

/-- The open rectangle on the clockwise side of a ray. -/
def negativeRectangle (O e : P) (a b d : ℝ) : Set P :=
  {x | ∃ u ∈ Ioo a b, ∃ v ∈ Ioo 0 d, x = frame O e u (-v)}

/-- Definition 4.4 of arXiv:2004.01049. The Boolean specifies the color on the
counterclockwise side of the ray. -/
def Dissected (A : Set P) (O e : P) (a b d : ℝ) (positiveBlack : Bool) : Prop :=
  ‖e‖ = 1 ∧
    (∀ x ∈ positiveRectangle O e a b d, x ∈ A ↔ positiveBlack = true) ∧
    (∀ x ∈ negativeRectangle O e a b d, x ∈ A ↔ positiveBlack = false)

/-- A cyclic family of equally spaced oriented rays, with alternating colors on their sides. -/
structure TotalDissection (A : Set P) (n : ℕ) (a b d : ℝ) where
  nonnegative : 0 ≤ a
  interval : a < b
  thickness : 0 < d
  center : P
  direction : Fin n → P
  color : Fin n → Bool
  step : ∀ i, direction (finRotate n i) = rotate (2 * Real.pi / n) (direction i)
  alternating : ∀ i, color (finRotate n i) = !(color i)
  dissected : ∀ i, Dissected A center (direction i) a b d (color i)

/-- Definition 4.5 of arXiv:2004.01049. The indexing starts with an arbitrary unit
direction, so the center and rotation of the configuration are unrestricted. -/
def TotallyDissected (A : Set P) (n : ℕ) (a b d : ℝ) : Prop :=
  Even n ∧ 0 < n ∧ Nonempty (TotalDissection A n a b d)

/-- Equally spaced rays specified by their initial angle give the cyclic-frame encoding
of Definition 4.5 of arXiv:2004.01049. -/
theorem totallyDissected_of_angles {A : Set P} {n : ℕ} (heven : Even n) (hn : 0 < n)
    {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hd : 0 < d)
    (O : P) (φ : ℝ) (color : Fin n → Bool)
    (hcolor : ∀ i, color (finRotate n i) = !(color i))
    (hdissect : ∀ i, Dissected A O
      (angleDirection (φ + (2 * Real.pi / n) * i.val)) a b d (color i)) :
    TotallyDissected A n a b d := by
  refine ⟨heven, hn, ⟨⟨ha, hab, hd, O,
    fun i => angleDirection (φ + (2 * Real.pi / n) * i.val), color, ?_, hcolor,
    hdissect⟩⟩⟩
  intro i
  rw [rotate_angleDirection]
  cases n with
  | zero => omega
  | succ n =>
    by_cases hi : i = Fin.last n
    · subst i
      rw [finRotate_last]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, Fin.val_last]
      have hnR : (n : ℝ) + 1 ≠ 0 := by positivity
      have heq : 2 * Real.pi / ↑(n + 1) +
          (φ + (2 * Real.pi / ↑(n + 1)) * ↑n) = φ + 2 * Real.pi := by
        push_cast
        field_simp
        ring
      rw [heq, angleDirection_add_two_pi]
    · have hval := coe_finRotate_of_ne_last hi
      rw [hval]
      push_cast
      congr 1
      ring

end Drawable

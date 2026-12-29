module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith

/-! # Spherical caps and avoiding great spheres, arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering
open Finset InnerProductGeometry Real
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}

/-- A closed spherical cap with a specified center and angular radius. -/
structure Cap (E : Type) [NormedAddCommGroup E] where
  /-- Pole of the cap on the unit sphere. -/
  center : E
  unit : ‖center‖ = 1
  /-- Angular radius in radians. -/
  radius : ℝ
  nonneg : 0 ≤ radius

/-- Closed cap, with angular distance on the unit sphere. -/
def ball (v : E) (a : ℝ) : Set E := {y | ‖y‖ = 1 ∧ angle v y ≤ a}

/-- The set of unit vectors belonging to the cap. -/
def Cap.points (C : Cap E) := ball C.center C.radius

/-- Choice between a vector and its antipode. -/
def flip (b : Bool) (v : E) := if b then -v else v

omit [InnerProductSpace ℝ E] in
@[simp] theorem flip_false (v : E) : flip false v = v := rfl
omit [InnerProductSpace ℝ E] in
@[simp] theorem flip_true (v : E) : flip true v = -v := rfl

omit [InnerProductSpace ℝ E] in
@[simp] theorem norm_flip (b : Bool) (v : E) : ‖flip b v‖ = ‖v‖ := by cases b <;> simp

omit [InnerProductSpace ℝ E] in
theorem flip_flip (b c : Bool) (v : E) : flip b (flip c v) = flip (b ^^ c) v := by
  cases b <;> cases c <;> simp

theorem angle_flip (b : Bool) (x y : E) : angle (flip b x) (flip b y) = angle x y := by
  cases b <;> simp [angle_neg_neg]

/-- A normal placing each cap strictly in an open hemisphere places them
all on the same side. The signs record the sides, so tangent great spheres
do not count as avoiding. -/
def Nonseparable (s : Finset ι) (F : ι → Cap E) : Prop :=
  ∀ (v : E) (b : ι → Bool), (∀ i ∈ s, ∀ y ∈ (F i).points, 0 < ⟪v, flip (b i) y⟫) →
    ∀ i ∈ s, ∀ j ∈ s, b i = b j

theorem acute {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = 1) (h : angle x y < π / 2) :
    0 < ⟪x,y⟫ := by
  have hc := cos_pos_of_mem_Ioo (x := angle x y)
    ⟨by linarith [angle_nonneg x y, pi_pos], h⟩
  rw [cos_angle,hy,mul_one] at hc
  exact (div_pos_iff_of_pos_right (norm_pos_iff.mpr hx)).mp hc

theorem angle_le_of_inner {w y : E} {a : ℝ} (hw : 0 < ‖w‖) (hy : ‖y‖ = 1)
    (ha : 0 ≤ a) (ha' : a ≤ π) (h : ‖w‖ * cos a ≤ ⟪w,y⟫) : angle w y ≤ a := by
  apply (strictAntiOn_cos.le_iff_ge ⟨ha,ha'⟩ ⟨angle_nonneg w y,angle_le_pi w y⟩).mp
  rw [cos_angle,hy,mul_one,le_div_iff₀ hw,mul_comm]
  exact h

/-- Strict containment in the hemisphere with normal `z` from a margin
for the center of a cap. -/
theorem side {z : E} (C : Cap E) (b : Bool) (ha : C.radius < π/2)
    (hz : ‖z‖ < 1) (he : sin C.radius ≤ ⟪z,flip b C.center⟫) (hp : 0 < C.radius) :
    ∀ y ∈ C.points, 0 < ⟪z,flip b y⟫ := by
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have hne : z ≠ 0 := by
    intro h
    simp [h] at he
    exact hs.not_ge he
  have ht : angle z (flip b C.center) < π/2 - C.radius := by
    apply (strictAntiOn_cos.lt_iff_gt
      ⟨sub_nonneg.mpr ha.le, by linarith [pi_pos]⟩ ⟨angle_nonneg _ _,angle_le_pi _ _⟩).mp
    rw [cos_angle, norm_flip, C.unit, mul_one, cos_pi_div_two_sub,
      lt_div_iff₀ (norm_pos_iff.mpr hne)]
    exact (mul_lt_of_lt_one_right hs hz).trans_le he
  rintro y ⟨hy,hd⟩
  refine acute hne (by rwa [norm_flip]) ?_
  apply lt_of_le_of_lt (angle_le_angle_add_angle _ (flip b C.center) _)
  rw [angle_flip]
  linarith

end TopComb.CapCovering

module

public import TopComb.RipsOperations.MetricModels

/-!
# Construction of the gluing metric

Keep the first space, including its basepoint, and attach the complement
of the basepoint of the second space. This models the iterated wedge in
§4.3.4 of arXiv:2503.17130.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- The wedge as a disjoint union with one of the basepoints removed. -/
inductive Glue (x : X) (y : Y) where
  /-- A point in the first summand. -/
  | left (a : X)
  /-- A nonbasepoint of the other summand. -/
  | other (b : Y) (h : b ≠ y)

namespace Glue

variable (x : X) (y : Y)

/-- The gluing distance from §3.5.2. -/
def length : Glue x y → Glue x y → ℝ
  | left a, left b => dist a b
  | left a, other b _ => dist a x + dist b y
  | other b _, left a => dist a x + dist b y
  | other a _, other b _ => dist a b

theorem triangle (a b c : Glue x y) :
    length x y a c ≤ length x y a b + length x y b c := by
  cases a with
  | left a =>
    cases b with
    | left b =>
      cases c with
      | left c => exact dist_triangle a b c
      | other c _ =>
        simp only [length]
        linarith [dist_triangle a b x]
    | other b _ =>
      cases c with
      | left c =>
        simp only [length]
        linarith [dist_triangle_right a c x, dist_nonneg (x := b) (y := y)]
      | other c _ =>
        simp only [length]
        linarith [dist_triangle c b y, dist_comm b c]
  | other a _ =>
    cases b with
    | left b =>
      cases c with
      | left c =>
        simp only [length]
        linarith [dist_triangle c b x, dist_comm b c]
      | other c _ =>
        simp only [length]
        linarith [dist_triangle_right a c y, dist_nonneg (x := b) (y := x)]
    | other b _ =>
      cases c with
      | left c =>
        simp only [length]
        linarith [dist_triangle a b y]
      | other c _ => exact dist_triangle a b c

instance : MetricSpace (Glue x y) where
  dist := length x y
  dist_self a := by cases a <;> simp [length]
  dist_comm a b := by cases a <;> cases b <;> simp [length, dist_comm]
  dist_triangle := triangle x y
  eq_of_dist_eq_zero := by
    intro a b h
    cases a with
    | left a =>
      cases b with
      | left b => exact congrArg left (dist_eq_zero.mp h)
      | other b hb =>
        exact False.elim ((add_pos_of_nonneg_of_pos dist_nonneg
          (dist_pos.mpr hb)).ne' h)
    | other a ha =>
      cases b with
      | left b =>
        exact False.elim ((add_pos_of_nonneg_of_pos dist_nonneg
          (dist_pos.mpr ha)).ne' h)
      | other b hb =>
        have he : a = b := dist_eq_zero.mp h
        subst b
        rfl

/-- The inclusion of the second summand, identifying the two basepoints. -/
def right (b : Y) : Glue x y := if h : b = y then left x else other b h

theorem cross (a : X) (b : Y) : dist (left a) (right x y b) = dist a x + dist b y := by
  unfold right
  split
  next h => subst b; rw [dist_self, add_zero]; rfl
  next => rfl

theorem right_isometry : Isometry (right x y) := by
  apply isometry_iff_dist_eq.mpr
  intro a b
  by_cases ha : a = y
  · subst a
    rw [show right x y y = left x by simp [right], cross, dist_self, zero_add, dist_comm]
  by_cases hb : b = y
  · subst b
    rw [dist_comm, show right x y y = left x by simp [right], cross, dist_self, zero_add]
  rw [right, dite_eq_right ha, right, dite_eq_right hb]
  rfl

/-- The explicit metric space satisfies the intrinsic specification. -/
def wedge : Wedge x y (Glue x y) where
  left := left
  right := right x y
  isometry_left := isometry_iff_dist_eq.mpr (fun _ _ => rfl)
  isometry_right := right_isometry x y
  base := by simp [right]
  cover z := by
    cases z with
    | left a => exact .inl ⟨a, rfl⟩
    | other b h => exact .inr ⟨b, dite_eq_right h⟩
  cross := cross x y

end Glue

end TopComb.RipsOperations

module

public import TauCeti.Topology.Circle.Degree

@[expose] public section

/-!
# Integer increments of lifted angles

The increment compares the endpoint of a lifted path with a specified lift of its target.
Increments add under concatenation and around the boundary of a continuous square.
-/

namespace TopComb.Planar

open scoped unitInterval

/-- A real argument, in radians, of a point of the unit circle. -/
abbrev AngleLift (z : Circle) := {a : ℝ // Circle.exp a = z}

/-- The principal argument is one choice of a real lift. -/
noncomputable def principalLift (z : Circle) : AngleLift z :=
  ⟨Complex.arg z, Circle.exp_arg z⟩

/-- Adding whole turns preserves the point of the circle. -/
noncomputable def AngleLift.shift {z : Circle} (a : AngleLift z) (n : ℤ) : AngleLift z :=
  ⟨a.val + n * (2 * Real.pi), by
    rw [Circle.exp_add, a.property, Circle.exp_eq_one.mpr ⟨n, rfl⟩, mul_one]⟩

theorem exists_angleIncrement {x y : Circle} (γ : Path x y)
    (a : AngleLift x) (b : AngleLift y) :
    ∃ n : ℤ, a.val + Circle.angleChange γ - b.val = n * (2 * Real.pi) := by
  apply Circle.exp_eq_one.mp
  rw [Circle.exp_sub, Circle.exp_add, a.property, b.property, Circle.exp_angleChange]
  simp [div_eq_mul_inv]

/-- The number of full turns by which lifting the path from `a` overshoots `b`. -/
noncomputable def angleIncrement {x y : Circle} (γ : Path x y)
    (a : AngleLift x) (b : AngleLift y) : ℤ :=
  (exists_angleIncrement γ a b).choose

theorem angleIncrement_spec {x y : Circle} (γ : Path x y) (a : AngleLift x) (b : AngleLift y) :
    a.val + Circle.angleChange γ - b.val = (angleIncrement γ a b : ℝ) * (2 * Real.pi) :=
  (exists_angleIncrement γ a b).choose_spec

theorem angleIncrement_eq_of_angleChange {x y : Circle} (γ : Path x y)
    (a : AngleLift x) (b : AngleLift y) {n : ℤ}
    (h : a.val + Circle.angleChange γ - b.val = n * (2 * Real.pi)) :
    angleIncrement γ a b = n := by
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  rw [← angleIncrement_spec, h]

/-- An increment depends only on the pointwise path and the two real endpoint lifts. -/
theorem angleIncrement_congr {x y x' y' : Circle} {γ : Path x y} {η : Path x' y'}
    {a : AngleLift x} {b : AngleLift y} {a' : AngleLift x'} {b' : AngleLift y'}
    (h : ∀ t, γ t = η t) (ha : a.val = a'.val) (hb : b.val = b'.val) :
    angleIncrement γ a b = angleIncrement η a' b' := by
  apply angleIncrement_eq_of_angleChange
  rw [ha, hb, Circle.angleChange_congr γ η h, angleIncrement_spec]

/-- Using the endpoints of a single lifted path gives increment zero. -/
theorem angleIncrement_eq_zero_of_lift {x y : Circle} (γ : Path x y)
    (θ : C(I, ℝ)) (hθ : ∀ t, Circle.exp (θ t) = γ t) :
    angleIncrement γ ⟨θ 0, (hθ 0).trans γ.source⟩ ⟨θ 1, (hθ 1).trans γ.target⟩ = 0 := by
  apply angleIncrement_eq_of_angleChange
  rw [Circle.angleChange_eq_sub γ θ.continuous hθ]
  simp

@[simp]
theorem angleIncrement_symm {x y : Circle} (γ : Path x y) (a : AngleLift x) (b : AngleLift y) :
    angleIncrement γ.symm b a = -angleIncrement γ a b := by
  apply angleIncrement_eq_of_angleChange
  rw [Circle.angleChange_symm, Int.cast_neg, neg_mul, ← angleIncrement_spec]
  ring

@[simp]
theorem angleIncrement_trans {x y z : Circle} (γ : Path x y) (η : Path y z)
    (a : AngleLift x) (b : AngleLift y) (c : AngleLift z) :
    angleIncrement (γ.trans η) a c = angleIncrement γ a b + angleIncrement η b c := by
  apply angleIncrement_eq_of_angleChange
  rw [Circle.angleChange_trans, Int.cast_add, add_mul, ← angleIncrement_spec γ a b,
    ← angleIncrement_spec η b c]
  ring

@[simp]
theorem angleIncrement_shift {x y : Circle} (γ : Path x y) (a : AngleLift x) (b : AngleLift y)
    (m n : ℤ) :
    angleIncrement γ (a.shift m) (b.shift n) = angleIncrement γ a b + m - n := by
  apply angleIncrement_eq_of_angleChange
  rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← angleIncrement_spec]
  dsimp [AngleLift.shift]
  ring

@[simp]
theorem angleIncrement_loop {x : Circle} (γ : Path x x) (a : AngleLift x) :
    angleIncrement γ a a = Circle.degree γ := by
  apply angleIncrement_eq_of_angleChange
  rw [Circle.angleChange_eq_degree_mul]
  ring

/-- A continuous map on the unit interval as a path with its own endpoints. -/
def intervalPath {X : Type*} [TopologicalSpace X] (f : C(I, X)) : Path (f 0) (f 1) :=
  ⟨f, rfl, rfl⟩

@[simp]
theorem intervalPath_apply {X : Type*} [TopologicalSpace X] (f : C(I, X)) (t : I) :
    intervalPath f t = f t := rfl

/-- Restriction to a horizontal side of a square. -/
def horizontal {X : Type*} [TopologicalSpace X] (F : C(I × I, X)) (t : I) :
    Path (F (0, t)) (F (1, t)) :=
  intervalPath (F.comp ⟨(·, t), continuous_id.prodMk continuous_const⟩)

/-- Restriction to a vertical side of a square. -/
def vertical {X : Type*} [TopologicalSpace X] (F : C(I × I, X)) (s : I) :
    Path (F (s, 0)) (F (s, 1)) :=
  intervalPath (F.comp ⟨(s, ·), continuous_const.prodMk continuous_id⟩)

@[simp] theorem horizontal_apply {X : Type*} [TopologicalSpace X] (F : C(I × I, X)) (t s : I) :
    horizontal F t s = F (s, t) := rfl

@[simp] theorem vertical_apply {X : Type*} [TopologicalSpace X] (F : C(I × I, X)) (s t : I) :
    vertical F s t = F (s, t) := rfl

/-- Angle increments along the two routes between opposite corners of a continuous square agree. -/
theorem angleIncrement_square (F : C(I × I, Circle))
    (a : AngleLift (F (0, 0))) (b : AngleLift (F (1, 0)))
    (c : AngleLift (F (0, 1))) (d : AngleLift (F (1, 1))) :
    angleIncrement (horizontal F 0) a b + angleIncrement (vertical F 1) b d =
    angleIncrement (vertical F 0) a c + angleIncrement (horizontal F 1) c d := by
  let left := Circle.isCoveringMap_exp.liftPath (vertical F 0).toContinuousMap a.val a.property.symm
  have hleft (t : I) : F (0, t) = Circle.exp (left t) :=
    (congrFun (Circle.isCoveringMap_exp.liftPath_lifts (vertical F 0).toContinuousMap
      a.val a.property.symm) t).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy F left hleft
  have hΘ (s t : I) : Circle.exp (Θ (s, t)) = F (s, t) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F left hleft) (s, t)
  have hh (t : I) :
      Circle.angleChange (horizontal F t) = Θ (1, t) - Θ (0, t) :=
    Circle.angleChange_eq_sub _ (θ := fun s => Θ (s, t)) (by fun_prop) fun s => hΘ s t
  have hv (s : I) :
      Circle.angleChange (vertical F s) = Θ (s, 1) - Θ (s, 0) :=
    Circle.angleChange_eq_sub _ (θ := fun t => Θ (s, t)) (by fun_prop) fun t => hΘ s t
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  simp only [Int.cast_add, add_mul, ← angleIncrement_spec, hh, hv]
  ring

end TopComb.Planar

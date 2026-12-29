module

public import TopComb.ConvexPosition.AlmostConvexSets
import TopComb.ConvexPosition.HolesModulo

/-!
# Chapter 3: Holes modulo `q` and holes in almost convex sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.2, pp. 38–39.

A finite set `X` of points in the plane is in general position if no three of its points lie on a
line. Almost convex sets are given by the predicate `IsAlmostConvex k X`, which does not include
general position; it is a separate hypothesis.
-/

public section

open Finset TopComb.ConvexPosition

namespace LecturesOnDiscreteGeometry

/-! ### Holes modulo `q` -/

/-- **Holes modulo `q`** (p. 38), a theorem of Bialostocki, Dierker and Voxman, and **Exercise
3.2.6(b)** (p. 39). Let `q ≥ 1` and `k ≥ q + 2`. Every sufficiently large set `X` of points in
general position in the plane contains a convex independent set `Y` of `k` points such that the
number of the points of `X` in the interior of the convex hull of `Y` is divisible by `q`. -/
theorem page_38_holes_modulo {q k : ℕ} (hq : 1 ≤ q) (hk : q + 2 ≤ k) :
    ∃ N : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ #X →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) ∧
        q ∣ {x | x ∈ X ∧
          x ∈ interior (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))))}.ncard :=
  exists_convexIndependent_dvd_innerPoints hq hk

/-- **Exercise 3.2.6(a)** (p. 39). The statement on holes modulo `q` for `q ≥ 2` and `k = m q + 2`
with `m ≥ 1`. -/
theorem exercise_3_2_6_a {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ∃ N : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ #X →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      ∃ Y ⊆ X, #Y = m * q + 2 ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) ∧
        q ∣ {x | x ∈ X ∧
          x ∈ interior (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))))}.ncard :=
  exists_convexIndependent_dvd_innerPoints (by omega)
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left q hm) 2)

/-! ### Almost convex sets -/

/-- **Almost convex sets** (p. 38). A finite set `X` in the plane is `k`-almost convex if and only
if every triangle with vertices in `X` has at most `k` points of `X` in its interior. -/
theorem page_38_almost_convex (k : ℕ) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAlmostConvex k X ↔ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
      {w | w ∈ X ∧ w ∈ interior (convexHull ℝ {x, y, z})}.ncard ≤ k :=
  Iff.rfl

/-- **Large holes in almost convex sets** (p. 38), a theorem of Károlyi, Pach and Tóth for `k = 1`
and of Valtr for every `k`. For all `k` and `m` every sufficiently large `k`-almost convex set of
points in general position in the plane contains an `m`-hole. -/
theorem page_38_almost_convex_holes (k m : ℕ) :
    ∃ N : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ #X →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      IsAlmostConvex k X →
      ∃ Y ⊆ X, #Y = m ∧ IsHole (X : Set (EuclideanSpace ℝ (Fin 2))) Y :=
  IsAlmostConvex.exists_isHole k m

end LecturesOnDiscreteGeometry

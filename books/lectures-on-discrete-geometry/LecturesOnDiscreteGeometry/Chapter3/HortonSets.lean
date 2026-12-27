module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.ConvexPosition.HortonHoles
import TopComb.ConvexPosition.FiveHoles

/-!
# Chapter 3: Holes and Horton sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.2, pp. 34–37.

A hole of a set `X` is the notion `IsHole X Y` of the library, and a `k`-hole is a hole with `k`
points. Horton sets are given by the inductive predicate `IsHorton`. General position of a set of
points in the plane means that no three of the points lie on a line. The points of a Horton set are
in general position, and they have different first coordinates.
-/

public section

open Finset TopComb.Incidences TopComb.ConvexPosition

namespace LecturesOnDiscreteGeometry

variable {X Y H : Finset (EuclideanSpace ℝ (Fin 2))}

/-- **Holes** (p. 34). A subset `Y` of a set `X` in `ℝ^d` is a hole in `X` if and only if `Y` is
convex independent and `conv(Y) ∩ X = Y`. In this case every subset of `Y` is a hole as well. -/
theorem page_34_hole {d : ℕ} (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    (IsHole X Y ↔ Y ⊆ X ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin d)) ∧
      convexHull ℝ Y ∩ X = Y) ∧
    (IsHole X Y → ∀ Z ⊆ Y, IsHole X Z) :=
  ⟨⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩, fun h _ hZ => h.mono hZ⟩

/-- **Proposition 3.2.1** (p. 35), the existence of a `5`-hole. Every set of at least `37` points in
general position in the plane contains a `5`-hole. -/
theorem proposition_3_2_1
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : 37 ≤ #X) :
    ∃ Y ⊆ X, #Y = 5 ∧ IsHole (X : Set (EuclideanSpace ℝ (Fin 2))) Y :=
  exists_isHole_card_five hX h

/-- **Theorem 3.2.2** (p. 35), the seven-hole theorem. For every `n` there is a set of `n` points in
general position in the plane, with different first coordinates, that contains no `7`-hole, and no
`k`-hole for any `k ≥ 7`. -/
theorem theorem_3_2_2 (n : ℕ) : ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), #X = n ∧
    Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
    ∀ k ≥ 7, ¬ ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), #Y = k ∧
      IsHole (X : Set (EuclideanSpace ℝ (Fin 2))) Y := by
  obtain ⟨X, h1, h2, h3, h4⟩ := exists_card_eq_forall_not_isHole n
  exact ⟨X, h1, h2, h3, fun k hk ⟨Y, hY, h⟩ => h4 Y (hY ▸ hk) h⟩

/-- **Sets high above others** (pp. 35–36). The set `X` lies high above `Y` if and only if no two
different points of `X ∪ Y` lie on a vertical line, every line through two points of `X` lies above
all points of `Y`, and every line through two points of `Y` lies below all points of `X`. -/
theorem page_35_high_above : HighAbove X Y ↔
    (∀ p ∈ (X ∪ Y : Set (EuclideanSpace ℝ (Fin 2))), ∀ q ∈ (X ∪ Y : Set _), p ≠ q → p 0 ≠ q 0) ∧
    (∀ p ∈ X, ∀ q ∈ X, p ≠ q → ∀ y ∈ Y,
      y 1 < p 1 + (q 1 - p 1) / (q 0 - p 0) * (y 0 - p 0)) ∧
    ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ∀ x ∈ X,
      p 1 + (q 1 - p 1) / (q 0 - p 0) * (x 0 - p 0) < x 1 := by
  rw [highAbove_iff]
  refine and_congr_left fun _ => ⟨fun h p hp q hq hpq h0 => hpq (h hp hq h0),
    fun h p hp q hq h0 => ?_⟩
  by_contra hpq
  exact h p hp q hq hpq h0

/-- **The points with odd and even numbers** (p. 36). Let `x 0, x 1, …` be points with increasing
first coordinates, so that `x i` has the number `i + 1`. For the set `X` of the first `n` of them,
`oddPoints X` consists of the points `x 0, x 2, …`, with odd numbers, and `evenPoints X` of the
points `x 1, x 3, …`, with even numbers. -/
theorem page_36_odd_even [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : StrictMono fun i => x i 0) (n : ℕ) :
    oddPoints ((range n).image x) = ({i ∈ range n | Odd (i + 1)}).image x ∧
      evenPoints ((range n).image x) = ({i ∈ range n | Even (i + 1)}).image x := by
  simp only [Nat.odd_add_one, Nat.even_add_one, Nat.not_odd_iff_even, Nat.not_even_iff_odd]
  exact ⟨oddPoints_image n hx, evenPoints_image n hx⟩

/-- **Horton sets** (p. 36). A finite set `H` in the plane is a Horton set if and only if it has at
most one point, or it has more than one point, the sets `H_0` of the points with even numbers and
`H_1` of the points with odd numbers are Horton sets, and `H_1` lies high above `H_0` or `H_0` lies
high above `H_1`. -/
theorem page_36_horton : IsHorton H ↔ #H ≤ 1 ∨ 1 < #H ∧ IsHorton (evenPoints H) ∧
    IsHorton (oddPoints H) ∧
      (HighAbove (oddPoints H) (evenPoints H) ∨ HighAbove (evenPoints H) (oddPoints H)) :=
  isHorton_iff

/-- **General position of Horton sets** (p. 36). The points of a Horton set have different first
coordinates, and no three of them lie on a line. -/
theorem page_36_general_position (h : IsHorton H) :
    Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) H ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z} :=
  ⟨h.isGeneric.injOn, fun _ hx _ hy _ hz => h.isGeneric.not_collinear hx hy hz⟩

/-- **Lemma 3.2.3** (p. 36). For every `n` there is a Horton set with `n` points. If points are
deleted from the right, then a Horton set remains. -/
theorem lemma_3_2_3 : (∀ n : ℕ, ∃ H : Finset (EuclideanSpace ℝ (Fin 2)), #H = n ∧ IsHorton H) ∧
    ∀ (H : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℝ), IsHorton H →
      IsHorton {p ∈ H | p 0 < c} :=
  ⟨exists_isHorton_card_eq, fun _ c h => h.filter_lt c⟩

/-- **Closed sets** (p. 36). A finite set `X` in the plane is `r`-closed from above if for every cup
`C ⊆ X` of `r` points there is a point `q ∈ X` above a point `w ∈ conv(C)` with the same first
coordinate, that is, above the lower boundary of `conv(C)`; `r`-closed from below is the
corresponding notion for caps. -/
theorem page_36_closed (r : ℕ) : (IsClosedFromAbove r X ↔ ∀ C ⊆ X, #C = r → IsCup C →
      ∃ q ∈ X, ∃ w ∈ convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin 2))), w 0 = q 0 ∧ w 1 < q 1) ∧
    (IsClosedFromBelow r X ↔ ∀ C ⊆ X, #C = r → IsCap C →
      ∃ q ∈ X, ∃ w ∈ convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin 2))), w 0 = q 0 ∧ q 1 < w 1) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- **Lemma 3.2.4** (p. 36). Every Horton set is `4`-closed from above and `4`-closed from below. -/
theorem lemma_3_2_4 (h : IsHorton H) : IsClosedFromAbove 4 H ∧ IsClosedFromBelow 4 H :=
  ⟨h.isClosedFromAbove, h.isClosedFromBelow⟩

/-- **Proposition 3.2.5** (p. 37). No Horton set contains a `7`-hole, nor a `k`-hole for any
`k ≥ 7`. -/
theorem proposition_3_2_5 (h : IsHorton H) {k : ℕ} (hk : 7 ≤ k) :
    ¬ ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), #Y = k ∧
      IsHole (H : Set (EuclideanSpace ℝ (Fin 2))) Y :=
  fun ⟨_, hY, h'⟩ => h.not_isHole (hY ▸ hk) h'

end LecturesOnDiscreteGeometry

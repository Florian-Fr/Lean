module

public import TopComb.ConvexPosition.Holes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Finset.Sort
import TopComb.ConvexPosition.SignedAreas
import TopComb.KSets.Planar

/-!
# Nine points without a hole with five points

The nine points `(0, 0)`, `(3, 1)`, `(5, 1)`, `(5, 2)`, `(7, 2)`, `(8, 0)`, `(4, 3)`, `(6, 6)`,
`(6, 8)` are in general position, and no five of them are the vertices of a convex pentagon that
contains no other of the points. Every five of the points contain three that are the vertices of a
triangle with another of the nine points in its interior. This finite statement on signs of integers
is verified by the kernel.

So ten is the smallest number of points in general position that guarantees a hole with five points,
see `TopComb.ConvexPosition.exists_isHole_card_five_of_ten_le`.

## Main results

* `TopComb.ConvexPosition.exists_card_eq_nine_forall_not_isHole`: the nine points.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Exercise 3.2.2.
-/

public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The coordinates of nine points. -/
private def ninePoints : Fin 9 → ℤ × ℤ :=
  ![(0, 0), (3, 1), (5, 1), (5, 2), (7, 2), (8, 0), (4, 3), (6, 6), (6, 8)]

/-- Twice the signed area of a triangle with integral vertices. -/
private def integralArea (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private theorem integralArea_ne_zero : ∀ i j k : Fin 9, i ≠ j → i ≠ k → j ≠ k →
    integralArea (ninePoints i) (ninePoints j) (ninePoints k) ≠ 0 := by
  decide +kernel

/-- Triangles with vertices among the nine points, and a further point in the interior. -/
private def triangles : List (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 7, 6), (2, 4, 6, 3), (3, 5, 8, 4), (0, 2, 3, 1), (1, 5, 4, 2), (5, 7, 6, 4),
   (0, 4, 8, 1), (1, 2, 8, 3), (0, 5, 6, 1), (2, 5, 7, 4), (1, 3, 8, 6), (0, 4, 3, 1),
   (1, 4, 7, 3), (2, 7, 6, 3), (3, 4, 8, 7), (0, 3, 7, 6), (1, 5, 3, 2)]

private theorem integralArea_pos : (triangles.all fun t =>
    decide (0 < integralArea (ninePoints t.1) (ninePoints t.2.1) (ninePoints t.2.2.1)) &&
      decide (0 < integralArea (ninePoints t.1) (ninePoints t.2.1) (ninePoints t.2.2.2)) &&
      decide (0 < integralArea (ninePoints t.2.1) (ninePoints t.2.2.1) (ninePoints t.2.2.2)) &&
      decide (0 < integralArea (ninePoints t.2.2.1) (ninePoints t.1) (ninePoints t.2.2.2))) =
      true := by
  decide +kernel

private theorem exists_triangle_of_lt : ∀ a b : Fin 9, a < b → ∀ c, b < c → ∀ d, c < d →
    ∀ e, d < e →
    ∃ t ∈ triangles, t.1 ∈ [a, b, c, d, e] ∧ t.2.1 ∈ [a, b, c, d, e] ∧
      t.2.2.1 ∈ [a, b, c, d, e] := by
  decide +kernel

private theorem exists_triangle {s : Finset (Fin 9)} (hs : #s = 5) :
    ∃ t ∈ triangles, t.1 ∈ s ∧ t.2.1 ∈ s ∧ t.2.2.1 ∈ s := by
  have h (i) : s.orderEmbOfFin hs i ∈ s := s.orderEmbOfFin_mem hs i
  have hlt {i j : Fin 5} (hij : i < j) : s.orderEmbOfFin hs i < s.orderEmbOfFin hs j :=
    (s.orderEmbOfFin hs).strictMono hij
  obtain ⟨t, ht, h1, h2, h3⟩ := exists_triangle_of_lt _ _ (hlt (i := 0) (j := 1) (by decide))
    _ (hlt (j := 2) (by decide)) _ (hlt (j := 3) (by decide)) _ (hlt (j := 4) (by decide))
  have key {l : Fin 9} (hl : l ∈ [s.orderEmbOfFin hs 0, s.orderEmbOfFin hs 1,
      s.orderEmbOfFin hs 2, s.orderEmbOfFin hs 3, s.orderEmbOfFin hs 4]) : l ∈ s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact h _
  exact ⟨t, ht, key h1, key h2, key h3⟩

/-- The nine points in the plane. -/
private def planePoint (i : Fin 9) : ℝ² :=
  !₂[((ninePoints i).1 : ℝ), ((ninePoints i).2 : ℝ)]

private theorem signedArea_planePoint (i j k : Fin 9) :
    signedArea (planePoint i) (planePoint j) (planePoint k) =
      integralArea (ninePoints i) (ninePoints j) (ninePoints k) := by
  simp [signedArea, integralArea, planePoint]

private theorem planePoint_injective : Function.Injective planePoint := by
  intro i j hij
  by_contra hne
  have h0 : ∀ i j : Fin 9, ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := h0 i j
  refine integralArea_ne_zero i j k hne hki.symm hkj.symm ?_
  have h1 := signedArea_planePoint i j k
  rw [hij, signedArea_swap_right, signedArea_self_left, neg_zero] at h1
  exact_mod_cast h1.symm

/-- **Nine points without a hole with five points.** There are nine points in the plane, no three on
a line, such that no five of them are a hole. J. Matoušek, *Lectures on Discrete Geometry*,
Exercise 3.2.2. -/
theorem exists_card_eq_nine_forall_not_isHole : ∃ X : Finset ℝ², #X = 9 ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
    ∀ Y : Finset ℝ², #Y = 5 → ¬ IsHole (X : Set ℝ²) Y := by
  classical
  refine ⟨univ.image planePoint, ?_, ?_, fun Y hY hYX => ?_⟩
  · rw [card_image_of_injective _ planePoint_injective, card_univ, Fintype.card_fin]
  · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    intro i j k hij hik hjk h
    have h1 : signedArea (planePoint i) (planePoint j) (planePoint k) ≠ 0 := by
      rw [signedArea_planePoint]
      exact_mod_cast integralArea_ne_zero i j k (fun h => hij (h ▸ rfl)) (fun h => hik (h ▸ rfl))
        fun h => hjk (h ▸ rfl)
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := planePoint i) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv (planePoint j) (by simp)
    obtain ⟨t, ht⟩ := hv (planePoint k) (by simp)
    refine h1 ?_
    rw [hr, ht]
    simp only [signedArea, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨s, -, hs⟩ := subset_image_iff.1 (coe_subset.1 hYX.subset)
    have hs5 : #s = 5 := by rw [← hY, ← hs, card_image_of_injective _ planePoint_injective]
    obtain ⟨⟨i, j, k, l⟩, ht, hi, hj, hk⟩ :=
      exists_triangle hs5
    have h0 := List.all_eq_true.1 integralArea_pos _ ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h0
    obtain ⟨h1, h2, h3, h4⟩ := h0
    have hmem {i} (hi : i ∈ s) : planePoint i ∈ (Y : Set ℝ²) :=
      mem_coe.2 (hs ▸ mem_image_of_mem _ hi)
    have h5 : IsHole (univ.image planePoint : Set ℝ²)
        {planePoint i, planePoint j, planePoint k} := hYX.mono (by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hmem hi, hmem hj, hmem hk⟩)
    have hpos {i j k : Fin 9} (h : 0 < integralArea (ninePoints i) (ninePoints j) (ninePoints k)) :
        0 < signedArea (planePoint i) (planePoint j) (planePoint k) := by
      rw [signedArea_planePoint]
      exact_mod_cast h
    have h6 := h5.convexHull_inter.subset ⟨mem_convexHull_of_signedArea (hpos h1) (hpos h2).le
      (hpos h3).le (hpos h4).le, mem_coe.2 (mem_image_of_mem _ (mem_univ l))⟩
    rcases h6 with h6 | h6 | h6
    · have := hpos h2
      rw [h6, signedArea_self_left] at this
      exact lt_irrefl _ this
    · have := hpos h2
      rw [h6, signedArea_self_right] at this
      exact lt_irrefl _ this
    · have := hpos h3
      rw [h6, signedArea_self_right] at this
      exact lt_irrefl _ this

end TopComb.ConvexPosition

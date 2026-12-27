module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.Incidences.ErdosSzekeres
public import TopComb.Incidences.ErdosSzekeresExamples

/-!
# Chapter 3: The Erdős–Szekeres theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.1, pp. 30–32.

Convex independence is Mathlib's `ConvexIndependent`. General position of a set of points in the
plane means that no three of the points lie on a line.
-/

public section

open Finset Module

namespace LecturesOnDiscreteGeometry

/-- **Definition 3.1.1** (p. 30). A set `X ⊆ ℝ^d` is convex independent if and only if `x` is not in
the convex hull of `X \ {x}` for every `x ∈ X`. -/
theorem definition_3_1_1 {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    ConvexIndependent ℝ ((↑) : X → EuclideanSpace ℝ (Fin d)) ↔
      ∀ x ∈ X, x ∉ convexHull ℝ (X \ {x}) :=
  convexIndependent_set_iff_notMem_convexHull_sdiff

/-- **Theorem 3.1.3** (p. 30), the Erdős–Szekeres theorem. For every natural number `k` there is a
number `n(k)` such that every set of at least `n(k)` points in general position in the plane
contains a convex independent set of `k` points. -/
theorem theorem_3_1_3 (k : ℕ) : ∃ n : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) → n ≤ #X →
      ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) := by
  obtain hk | hk := le_or_gt 2 k
  · exact ⟨(2 * k - 4).choose (k - 2) + 1, fun X hX h =>
      TopComb.Incidences.erdos_szekeres hk X hX h⟩
  · refine ⟨2, fun X hX h => ?_⟩
    obtain ⟨Y, hY, hk'⟩ := exists_subset_card_eq (hk.le.trans h)
    have : Subsingleton Y := card_le_one_iff_subsingleton_coe.1 (hk'.trans_le (by omega))
    exact ⟨Y, hY, hk', Subsingleton.convexIndependent _⟩

/-- **An explicit bound** (p. 31). For `k ≥ 2` one can take `n(k) = C(2k - 4, k - 2) + 1` in the
Erdős–Szekeres theorem. -/
theorem page_31_bound {k : ℕ} (hk : 2 ≤ k) (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : (2 * k - 4).choose (k - 2) + 1 ≤ #X) :
    ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) :=
  TopComb.Incidences.erdos_szekeres hk X hX h

/-- **Four points are enough** (p. 30). A set `X` of at least four points in the plane is convex
independent if every four of its points are. -/
theorem page_30_four_points {X : Finset (EuclideanSpace ℝ (Fin 2))} (hX : 4 ≤ #X)
    (h : ∀ Y ⊆ X, #Y = 4 → ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2))) :
    ConvexIndependent ℝ ((↑) : X → EuclideanSpace ℝ (Fin 2)) := by
  classical
  refine (definition_3_1_1 (X : Set (EuclideanSpace ℝ (Fin 2)))).2 fun x hx hx' => ?_
  rw [convexHull_eq_union] at hx'
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨T, hT, hi, hxT⟩ := hx'
  have h1 := hi.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin 2))))
  simp only [Fintype.card_coe, finrank_euclideanSpace_fin] at h1 h2
  have h3 : insert x T ⊆ X := insert_subset hx fun y hy => (hT hy).1
  have h4 : #(insert x T) ≤ 4 := (card_insert_le _ _).trans (by omega)
  obtain ⟨Y, hTY, hYX, hY⟩ := exists_subsuperset_card_eq h3 h4 hX
  refine (definition_3_1_1 (Y : Set (EuclideanSpace ℝ (Fin 2)))).1 (h Y hYX hY) x
    (hTY (mem_insert_self _ _)) (convexHull_mono (fun y hy => ?_) hxT)
  exact ⟨hTY (mem_insert_of_mem hy), (hT hy).2⟩

/-- **The lower bound** (p. 32). For `k ≥ 2` there are `2^(k - 2)` points in general position in the
plane such that no `k` of them are convex independent. Hence `n(k) ≥ 2^(k - 2) + 1`. -/
theorem page_32_lower_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), #X = 2 ^ (k - 2) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
      ¬ ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨X, h1, h2, h3⟩ := TopComb.Incidences.exists_card_eq_two_pow_forall_card_lt hk
  exact ⟨X, h1, h2, fun ⟨Y, hY, hk, hc⟩ => (h3 Y hY hc).ne hk⟩

end LecturesOnDiscreteGeometry

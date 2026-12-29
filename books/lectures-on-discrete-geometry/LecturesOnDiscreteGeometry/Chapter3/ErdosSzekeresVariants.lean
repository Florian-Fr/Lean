module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.ConvexPosition.DenseSets
import TopComb.ConvexPosition.DenseSetsOptimality
import TopComb.ConvexPosition.DisjointConvexSets

/-!
# Chapter 3: Convex sets in convex position and dense sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.1, pp. 33–34.

A family of pairwise disjoint convex sets is in general position if no set of the family is
contained in the convex hull of the union of two others, and in convex position if no set is
contained in the convex hull of the union of all others. The sets are arbitrary convex sets in the
plane, not necessarily closed or bounded. Dense sets are given by the predicate `IsDenseSet c X`.
-/

public section

open Finset TopComb.ConvexPosition

namespace LecturesOnDiscreteGeometry

/-! ### Convex sets -/

/-- **The Erdős–Szekeres theorem for convex sets** (p. 33), a theorem of Bisztriczky and
G. Fejes Tóth. For every `k` there is `N` such that any `n ≥ N` pairwise disjoint convex sets in the
plane, none of which is contained in the convex hull of the union of two others, include `k` sets
none of which is contained in the convex hull of the union of the other `k - 1` sets. -/
theorem page_33_convex_sets (k : ℕ) : ∃ N : ℕ, ∀ (n : ℕ)
    (A : Fin n → Set (EuclideanSpace ℝ (Fin 2))), N ≤ n → (∀ i, Convex ℝ (A i)) →
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬ A i ⊆ convexHull ℝ (A j ∪ A l)) →
    ∃ S : Finset (Fin n), #S = k ∧ ∀ i ∈ S, ¬ A i ⊆ convexHull ℝ (⋃ j ∈ S, ⋃ _ : j ≠ i, A j) :=
  exists_convexSets_convexPosition k

/-- **General position is necessary** (p. 33). For every `n` there are `n` pairwise disjoint convex
sets in the plane, namely parallel segments of the same length, such that no three or more of them
are in convex position. -/
theorem page_33_general_position (n : ℕ) : ∃ A : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
    (∀ i, Convex ℝ (A i)) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    ∀ S : Finset (Fin n), 3 ≤ #S → ∃ i ∈ S, A i ⊆ convexHull ℝ (⋃ j ∈ S, ⋃ _ : j ≠ i, A j) :=
  exists_convexSets_not_convexPosition n

/-! ### Dense sets -/

/-- **Dense sets** (p. 33). A set of `n` points in the plane is `c`-dense if and only if every
distance of two points is at most `c √n` times the distance of any two different points. -/
theorem page_33_dense_set (c : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsDenseSet c X ↔ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, z ≠ w →
      dist x y ≤ c * √(#X) * dist z w :=
  Iff.rfl

/-- **Convex independent subsets of dense sets** (pp. 33–34), a theorem of Valtr. For every `c > 0`
there is `c₁ > 0` such that every `c`-dense set of `n` points in the plane contains a convex
independent subset with at least `c₁ n^(1/3)` points. The points need not be in general position. -/
theorem page_34_dense_sets {c : ℝ} (hc : 0 < c) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), IsDenseSet c X →
      ∃ Y ⊆ X, ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) ∧
        c₁ * (#X : ℝ) ^ (1 / 3 : ℝ) ≤ #Y :=
  IsDenseSet.exists_convexIndependent hc

/-- **The bound for dense sets is optimal** (p. 34), a theorem of Valtr. There is a constant `C`
such that for all `c ≥ 8` and all `n` there is a `c`-dense set of `n` points in general position in
the plane whose convex independent subsets have at most `C n^(1/3)` points. -/
theorem page_34_dense_sets_optimal : ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 8 ≤ c → ∀ n : ℕ,
    ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), #X = n ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
      IsDenseSet c X ∧
      ∀ Y ⊆ X, ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) →
        (#Y : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_isDenseSet_forall_card_le
  refine ⟨C, hC, fun c hc n => ?_⟩
  obtain ⟨X, h1, h2, h3, h4⟩ := h n
  exact ⟨X, h1, h2, h3.mono hc, h4⟩

end LecturesOnDiscreteGeometry

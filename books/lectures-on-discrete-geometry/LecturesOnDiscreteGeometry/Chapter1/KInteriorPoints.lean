module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Convex.KInteriorPoints

/-!
# Chapter 1: The theorem of Bonnice and Klee

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.2, pp. 8–9.

`TopComb.IsKInteriorPoint k C x` says that `x` lies in the relative interior of the convex hull of
some `k + 1` affinely independent points of `C`. As in the errata of the author, the theorem is
stated for the `k`-interior points of `C = conv X`.
-/

public section

open Finset Module TopComb

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **`k`-interior points** (pp. 8–9). A point is a `k`-interior point of `C` if it lies in the
relative interior of the convex hull of `k + 1` affinely independent points of `C`; equivalently, it
is a combination of such points with positive coefficients of sum `1`. For the convex hull of a set
`X ⊆ ℝ^d`, the `0`-interior points are the points of `conv X`, and the `d`-interior points are the
points of the interior of `conv X`. -/
theorem page_9_k_interior_points :
    (∀ (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      (IsKInteriorPoint k C x ↔ ∃ p : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
        AffineIndependent ℝ p ∧ (∀ i, p i ∈ C) ∧
          x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p))) ∧
      (IsKInteriorPoint k C x ↔
        ∃ (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (w : Fin (k + 1) → ℝ),
          AffineIndependent ℝ p ∧ (∀ i, p i ∈ C) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
            ∑ i, w i • p i = x)) ∧
    ∀ (X : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      (IsKInteriorPoint 0 (convexHull ℝ X) x ↔ x ∈ convexHull ℝ X) ∧
      (IsKInteriorPoint d (convexHull ℝ X) x ↔ x ∈ interior (convexHull ℝ X)) := by
  refine ⟨fun k C x => ⟨Iff.rfl, isKInteriorPoint_iff_exists_sum⟩, fun X x =>
    ⟨isKInteriorPoint_zero_iff, ?_⟩⟩
  have h := isKInteriorPoint_finrank_iff (convex_convexHull ℝ X) (x := x)
  rwa [finrank_euclideanSpace_fin] at h

/-- **The theorem of Bonnice and Klee** (pp. 8–9). Every `k`-interior point of the convex hull of a
set `X ⊆ ℝ^d` is a `k`-interior point of the convex hull of some `Y ⊆ X` with at most
`max(2k, d + 1)` points. For `k = 0` this is Carathéodory's theorem, and for `k = d ≥ 1` it is
Steinitz' theorem. -/
theorem page_8_bonnice_klee {k : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (h : IsKInteriorPoint k (convexHull ℝ X) x) :
    ∃ Y : Finset (EuclideanSpace ℝ (Fin d)), (Y : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
      #Y ≤ max (2 * k) (d + 1) ∧
        IsKInteriorPoint k (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d)))) x := by
  simpa using h.exists_card_le

end LecturesOnDiscreteGeometry

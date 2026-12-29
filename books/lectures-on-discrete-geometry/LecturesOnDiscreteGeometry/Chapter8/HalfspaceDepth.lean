module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Convex.DeepIndivisiblePoints
public import TopComb.Convex.PlanarDivisiblePoints

/-!
# Chapter 8: Divisible points and the numbers of points in halfspaces

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.3, p. 205.

Every closed halfspace that contains an `r`-divisible point of a finite set `X` contains at least
`r` points of `X` (`page_205_halfspaces`). The converse holds in the plane if `X` has at least `3 r`
points, and it does not hold in higher dimensions. A closed halfspace is `{y | b ≤ ⟪a, y⟫}`; the
condition for `a = 0` is that `X` has at least `r` points.
-/

public section

open Finset Module TopComb
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

private theorem forall_linear_iff {d r : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    (∀ (φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (b : ℝ), b ≤ φ x → r ≤ #{y ∈ X | b ≤ φ y}) ↔
      ∀ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), b ≤ ⟪a, x⟫ → r ≤ #{y ∈ X | b ≤ ⟪a, y⟫} := by
  refine ⟨fun h a b hb => h (innerₗ _ a) b hb, fun h φ b hb => ?_⟩
  have h1 : ∀ y, ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (LinearMap.toContinuousLinearMap φ), y⟫ = φ y := fun y =>
    InnerProductSpace.toDual_symm_apply
  have h2 := h _ b (hb.trans_eq (h1 x).symm)
  simpa only [h1] using h2

/-- **Many points in every halfspace, but not divisible** (p. 205). This is the result of Avis for
`d = 3`. For `d ≥ 3` and `r ≥ 2` there are finite sets `X ⊆ ℝ^d` with arbitrarily many points and a
point `x` that is not an `r`-divisible point of `X`, although every closed halfspace that contains
`x` contains at least `r` points of `X`. -/
theorem page_205_avis {d r : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r) (N : ℕ) :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)), N ≤ #X ∧
      (∀ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), b ≤ ⟪a, x⟫ → r ≤ #{y ∈ X | b ≤ ⟪a, y⟫}) ∧
        ¬ IsDivisiblePoint r X x := by
  obtain ⟨X, hN, h, h0⟩ := exists_deep_not_isDivisiblePoint (V := EuclideanSpace ℝ (Fin d))
    (by simpa using hd) hr N
  exact ⟨X, 0, hN, forall_linear_iff.1 h, h0⟩

/-- **Divisible points in the plane** (p. 205). For a set `X` of at least `3 r` points in the plane,
a point `x` is an `r`-divisible point of `X` if and only if every closed halfplane that contains `x`
contains at least `r` points of `X`. -/
theorem page_205_plane {r : ℕ} {X : Finset (EuclideanSpace ℝ (Fin 2))} (hX : 3 * r ≤ #X)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsDivisiblePoint r X x ↔
      ∀ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ), b ≤ ⟪a, x⟫ → r ≤ #{y ∈ X | b ≤ ⟪a, y⟫} :=
  (isDivisiblePoint_iff_forall_le_card (by simp) hX).trans forall_linear_iff

/-- **A pentagon** (p. 205). For smaller sets in the plane the two properties are not equivalent:
there are five points in the plane and a point `x` such that every closed halfplane that contains
`x` contains at least two of them, but `x` is not a `2`-divisible point. -/
theorem page_205_pentagon :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)), #X = 5 ∧
      (∀ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ), b ≤ ⟪a, x⟫ → 2 ≤ #{y ∈ X | b ≤ ⟪a, y⟫}) ∧
        ¬ IsDivisiblePoint 2 X x := by
  obtain ⟨X, hX, h, h0⟩ := exists_pentagon_not_isDivisiblePoint
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  let f : (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := e.toLinearMap.toAffineMap
  have hf : Function.Injective f := e.injective
  refine ⟨X.map ⟨f, hf⟩, f 0, by rw [card_map, hX], forall_linear_iff.1 fun φ b hb => ?_,
    fun h1 => h0 ((isDivisiblePoint_map_iff f hf).1 h1)⟩
  rw [filter_map, card_map]
  exact h (φ ∘ₗ e.toLinearMap) b hb

end LecturesOnDiscreteGeometry

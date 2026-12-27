module

public import TopComb.Convex.SteinitzInterior
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Chapter 1: Convex hulls

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.2, pp. 5–8.

Convex sets and convex hulls are Mathlib's `Convex ℝ` and `convexHull ℝ`.
-/

public section

open Finset Module

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Definition 1.2.1** (p. 5). A set `C ⊆ ℝ^d` is convex if and only if for all `x, y ∈ C` and
`t ∈ [0, 1]` the point `t x + (1 - t) y` is in `C`. -/
theorem definition_1_2_1 (C : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ C ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x + (1 - t) • y ∈ C := by
  refine ⟨fun h x hx y hy t ht => h hx hy ht.1 (sub_nonneg.2 ht.2) (by ring), fun h x hx y hy a b
    ha hb hab => ?_⟩
  have h1 := h x hx y hy a ⟨ha, by linarith⟩
  rwa [show 1 - a = b by linarith] at h1

/-- **Convex hulls** (p. 5). The convex hull of `X` is the intersection of all convex sets that
contain `X`. -/
theorem page_5_convex_hull (X : Set (EuclideanSpace ℝ (Fin d))) :
    convexHull ℝ X = ⋂₀ {C | X ⊆ C ∧ Convex ℝ C} := by
  rw [convexHull_eq_iInter]
  ext x
  simp

/-- **Claim 1.2.2** (p. 6). A point `x` belongs to the convex hull of `X` if and only if it is a
convex combination of points of `X`: there are `x_1, …, x_n ∈ X` and `t_1, …, t_n ≥ 0` with
`∑ t_i = 1` and `x = ∑ t_i x_i`. -/
theorem claim_1_2_2 (X : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ X ↔ ∃ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ),
      (∀ i, p i ∈ X) ∧ (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧ x = ∑ i, t i • p i := by
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨ι, _, w, z, h0, h1, hz, rfl⟩
    let e := Fintype.equivFin ι
    exact ⟨Fintype.card ι, z ∘ e.symm, w ∘ e.symm, fun i => hz _, fun i => h0 _,
      (Equiv.sum_comp e.symm w).trans h1, (Equiv.sum_comp e.symm fun i => w i • z i).symm⟩
  · rintro ⟨n, p, t, hp, h0, h1, rfl⟩
    exact ⟨Fin n, inferInstance, t, p, h0, h1, hp, rfl⟩

/-- **Theorem 1.2.3** (p. 6), Carathéodory's theorem. Each point of the convex hull of `X ⊆ ℝ^d` is
a convex combination of at most `d + 1` points of `X`. -/
theorem theorem_1_2_3 {X : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ X) :
    ∃ Y : Finset (EuclideanSpace ℝ (Fin d)), (Y : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
      #Y ≤ d + 1 ∧ x ∈ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨Y, hY, h, hx⟩ := hx
  have h1 := h.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : Y → EuclideanSpace ℝ (Fin d))))
  simp only [Fintype.card_coe, finrank_euclideanSpace_fin] at h1 h2
  exact ⟨Y, hY, by omega, hx⟩

/-- **Steinitz' theorem** (p. 8). If `x` is in the interior of the convex hull of `X ⊆ ℝ^d`, `d ≥
1`, then it is in the interior of the convex hull of at most `2d` points of `X`. -/
theorem page_8_steinitz (hd : 1 ≤ d) {X : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (convexHull ℝ X)) :
    ∃ Y : Finset (EuclideanSpace ℝ (Fin d)), (Y : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
      #Y ≤ 2 * d ∧ x ∈ interior (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d)))) := by
  simpa using TopComb.exists_card_le_mem_interior_convexHull
    (by rwa [finrank_euclideanSpace_fin]) hx

end LecturesOnDiscreteGeometry

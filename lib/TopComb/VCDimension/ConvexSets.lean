module

public import Mathlib.Analysis.Convex.Independent
public import TopComb.Convex.Parabola
public import TopComb.VCDimension.Basic

/-!
# The convex sets of the plane have infinite dimension

A finite set of points in convex position is shattered by the convex sets: a subset is cut out by
its convex hull. Since the plane contains arbitrarily many points in convex position, for example on
a parabola, the family of the convex sets of the plane, and also the family of the convex polygons,
has infinite Vapnik–Chervonenkis dimension.

* `TopComb.VCDimension.isShattered_convex_of_convexIndependent`: sets in convex position are
  shattered by the convex hulls of finite sets.
* `TopComb.VCDimension.not_vcDimLE_convexHulls_plane`: the convex hulls of finite sets in the plane.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 10.2.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity

namespace TopComb.VCDimension

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite set of points in convex position is shattered by the convex hulls of finite sets. -/
theorem isShattered_convex_of_convexIndependent {A : Finset E}
    (hA : ConvexIndependent ℝ ((↑) : A → E)) :
    IsShattered {S : Set E | ∃ T : Finset E, S = convexHull ℝ T} A := by
  intro B hB
  refine ⟨_, ⟨B, rfl⟩, Set.Subset.antisymm (fun x hx => ?_) fun x hx =>
    ⟨subset_convexHull ℝ _ hx, hB hx⟩⟩
  exact convexIndependent_set_iff_inter_convexHull_subset.1 hA B (coe_subset.2 hB) ⟨hx.2, hx.1⟩

/-- For every `m` the plane contains `m` points in convex position. -/
theorem exists_card_eq_convexIndependent_plane (m : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), #A = m ∧
      ConvexIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin 2)) := by
  classical
  obtain ⟨p, hp, h⟩ := exists_convex_position_plane (Fin m)
  refine ⟨univ.map ⟨p, hp⟩, by simp, convexIndependent_set_iff_inter_convexHull_subset.2 ?_⟩
  rintro t ht x ⟨hx, hxt⟩
  obtain ⟨i, -, rfl⟩ := mem_map.1 (mem_coe.1 hx)
  have h1 : t = p '' {j | p j ∈ t} := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, -, rfl⟩ := mem_map.1 (mem_coe.1 (ht hy))
      exact ⟨j, hy, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  rw [h1] at hxt
  exact (h _ i).1 hxt

/-- **The convex polygons, and so the convex sets, of the plane have infinite Vapnik–Chervonenkis
dimension** (J. Matoušek, *Lectures on Discrete Geometry*, p. 238). -/
theorem not_vcDimLE_convexHulls_plane (d : ℕ) :
    ¬ VCDimLE {S : Set (EuclideanSpace ℝ (Fin 2)) |
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), S = convexHull ℝ T} d := by
  refine forall_not_vcDimLE_iff.2 (fun m => ?_) d
  obtain ⟨A, hA, h⟩ := exists_card_eq_convexIndependent_plane m
  exact ⟨A, hA, isShattered_convex_of_convexIndependent h⟩

/-- The convex sets of the plane have infinite Vapnik–Chervonenkis dimension. -/
theorem not_vcDimLE_convex_plane (d : ℕ) :
    ¬ VCDimLE {S : Set (EuclideanSpace ℝ (Fin 2)) | Convex ℝ S} d := by
  refine fun h => not_vcDimLE_convexHulls_plane d (h.anti ?_)
  rintro _ ⟨T, rfl⟩
  exact convex_convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))

end TopComb.VCDimension

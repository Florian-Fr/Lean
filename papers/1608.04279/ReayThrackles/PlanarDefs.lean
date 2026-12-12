module

public import ReayThrackles.Thrackle.PlanarAlgebra
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Convex thrackles in the plane

The finite configurations in Conjecture 4.1 of arXiv:1608.04279 consist of distinct
nonempty convex hulls, together with a finite transversal containing their vertices.
-/

noncomputable section

namespace ReayThrackles

/-- The convex hull of a finite planar point set. -/
def planarHull (S : Finset PlanarPoint) : Set PlanarPoint :=
  convexHull ℝ (S : Set PlanarPoint)

/-- The hypotheses of Conjecture 4.1 of arXiv:1608.04279. -/
structure Conj41Hyp {m : ℕ} (W V : Finset PlanarPoint)
    (S : Fin m → Finset PlanarPoint) : Prop where
  vertices_subset : V ⊆ W
  support_subset : ∀ i, S i ⊆ V
  nonempty : ∀ i, (S i).Nonempty
  distinct : Function.Injective (fun i => planarHull (S i))
  pairwise_trace : ∀ i j, i ≠ j →
    (planarHull (S i) ∩ planarHull (S j) ∩ (W : Set PlanarPoint)).ncard = 1

/-- Conjecture 4.1 of arXiv:1608.04279. -/
def Conjecture_4_1 : Prop :=
  ∀ (m : ℕ) (W V : Finset PlanarPoint) (S : Fin m → Finset PlanarPoint),
    Conj41Hyp W V S → m ≤ V.card

namespace Conj41Hyp

variable {m : ℕ} {W V : Finset PlanarPoint} {S : Fin m → Finset PlanarPoint}

/-- Every generating point belongs to the corresponding convex set. -/
theorem mem_hull (i : Fin m) {v : PlanarPoint} (hv : v ∈ S i) :
    v ∈ planarHull (S i) :=
  subset_convexHull ℝ (S i : Set PlanarPoint) hv

/-- Every extreme point of a convex set is among the specified vertices. -/
theorem extremePoints_subset_vertices (h : Conj41Hyp W V S) (i : Fin m) :
    (planarHull (S i)).extremePoints ℝ ⊆ (V : Set PlanarPoint) :=
  fun _ hv => h.support_subset i (extremePoints_convexHull_subset hv)

/-- Every convex set in the family is nonempty. -/
theorem hull_nonempty (h : Conj41Hyp W V S) (i : Fin m) :
    (planarHull (S i)).Nonempty := by
  obtain ⟨v, hv⟩ := h.nonempty i
  exact ⟨v, mem_hull i hv⟩

/-- The unique point of the transversal shared by a pair of distinct convex sets. -/
theorem pairwise_trace_singleton (h : Conj41Hyp W V S) (i j : Fin m) (hij : i ≠ j) :
    ∃ w, planarHull (S i) ∩ planarHull (S j) ∩ (W : Set PlanarPoint) = {w} :=
  Set.ncard_eq_one.mp (h.pairwise_trace i j hij)

/-- Distinct convex sets in the family intersect. -/
theorem pairwise_inter_nonempty (h : Conj41Hyp W V S) (i j : Fin m) (hij : i ≠ j) :
    (planarHull (S i) ∩ planarHull (S j)).Nonempty := by
  obtain ⟨w, hw⟩ := h.pairwise_trace_singleton i j hij
  exact ⟨w, (show w ∈ planarHull (S i) ∩ planarHull (S j) ∩ (W : Set PlanarPoint)
    from hw.symm ▸ Set.mem_singleton w).1⟩

/-- Two transversal points in the same pairwise intersection coincide. -/
theorem eq_of_mem_inter (h : Conj41Hyp W V S) {i j : Fin m} (hij : i ≠ j)
    {x y : PlanarPoint} (hxi : x ∈ planarHull (S i)) (hxj : x ∈ planarHull (S j))
    (hxW : x ∈ W) (hyi : y ∈ planarHull (S i)) (hyj : y ∈ planarHull (S j))
    (hyW : y ∈ W) : x = y := by
  obtain ⟨w, hw⟩ := h.pairwise_trace_singleton i j hij
  have hx : x ∈ ({w} : Set PlanarPoint) := hw ▸ ⟨⟨hxi, hxj⟩, hxW⟩
  have hy : y ∈ ({w} : Set PlanarPoint) := hw ▸ ⟨⟨hyi, hyj⟩, hyW⟩
  exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm

end Conj41Hyp

end ReayThrackles

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Convex.VeryColorfulCaratheodory

/-!
# Chapter 8: The colorful Carathéodory theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.2, p. 199.
-/

public section

namespace LecturesOnDiscreteGeometry

/-- **Theorem 8.2.1** (p. 199), the colorful Carathéodory theorem. Let `M_1, …, M_{d+1}` be finite
sets in `ℝ^d` whose convex hulls contain `0`. Then there are points `z_i ∈ M_i` such that `0` lies
in the convex hull of `z_1, …, z_{d+1}`. The sets `M_i` need not be disjoint. -/
theorem theorem_8_2_1 {d : ℕ} (M : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (hM : ∀ i, 0 ∈ convexHull ℝ (M i : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ z : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, z i ∈ M i) ∧
      0 ∈ convexHull ℝ (Set.range z) :=
  TopComb.exists_mem_convexHull_range_of_pairwise (by simp)
    (fun i => (M i : Set (EuclideanSpace ℝ (Fin d))))
    (fun i => convexHull_nonempty_iff.1 ⟨0, hM i⟩)
    fun i _ _ => convexHull_mono Set.subset_union_left (hM i)

end LecturesOnDiscreteGeometry

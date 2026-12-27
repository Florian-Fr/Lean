module

public import TopComb.Polytope.BoundaryComplex
public import TopComb.Polytope.Image
public import TopComb.Polytope.Simplex
public import TopComb.Subdivisions.Representation

/-!
# Lecture 0: convex hulls, simplices and affine images

G. M. Ziegler, *Lectures on Polytopes*, Lecture 0, pp. 4–7, 16–17.

`Convex.IsPolytope P` says that `P` is the convex hull of a finite set; the empty set is a polytope.
The dimension `Convex.affineDim P` is the dimension of the affine hull, and it is `0` for the empty
set. The vertices of `P` are its extreme points.
-/

public section

open Set Convex TopComb.Polytope

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The convex hull** (p. 4). The convex hull of a set is the set of the convex combinations of
its finite subfamilies. -/
theorem page_4_convexHull (K : Set E) :
    convexHull ℝ K = {y | ∃ (k : ℕ) (x : Fin k → E) (w : Fin k → ℝ), (∀ i, x i ∈ K) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = y} := by
  ext y
  constructor
  · intro hy
    obtain ⟨ι, _, w, x, hw, hw1, hx, hy⟩ := mem_convexHull_iff_exists_fintype.1 hy
    let e := Fintype.equivFin ι
    refine ⟨_, x ∘ e.symm, w ∘ e.symm, fun i => hx _, fun i => hw _, ?_, ?_⟩
    · rw [← hw1]
      exact e.symm.sum_comp w
    · rw [← hy]
      exact e.symm.sum_comp fun i => w i • x i
  · rintro ⟨k, x, w, hx, hw, hw1, rfl⟩
    exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw i) hw1
      fun i _ => subset_convexHull ℝ K (hx i)

/-- **The convex hull of a finite set** (p. 4): the convex combinations of all its points. -/
theorem page_4_convexHull_finite {n : ℕ} (x : Fin n → E) :
    convexHull ℝ (range x) =
      {y | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = y} := by
  ext y
  rw [TopComb.Subdivisions.mem_convexHull_range_iff]
  exact ⟨fun ⟨w, h⟩ => ⟨w, h.1, h.2, h.3⟩, fun ⟨w, h, h', h''⟩ => ⟨w, h, h', h''⟩⟩

/-- **Example 0.3** (p. 7). The convex hull of `d + 1` affinely independent points is a polytope of
dimension `d` whose vertices are the given points; there are `d + 1` of them. -/
theorem example_0_3 [FiniteDimensional ℝ E] {d : ℕ} {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) :
    IsPolytope (convexHull ℝ (range v)) ∧ affineDim (convexHull ℝ (range v)) = d ∧
      (convexHull ℝ (range v)).extremePoints ℝ = range v ∧ (range v).ncard = d + 1 := by
  classical
  refine ⟨⟨Finset.univ.image v, by simp⟩, ?_, ?_, ?_⟩
  · rw [affineDim_convexHull]
    exact hv.finrank_vectorSpan (by simp)
  · refine Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨i, rfl⟩
    have h := isExposed_convexHull_subset hv.range (singleton_subset_iff.2 (mem_range_self i))
    rw [convexHull_singleton] at h
    exact h.isExtreme.extremePoints_subset_extremePoints (by simp)
  · rw [← image_univ, ncard_image_of_injective _ hv.injective, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The standard simplex** (Example 0.3, p. 7). The nonnegative vectors in `ℝ^(d + 1)` with
coordinate sum `1` form the convex hull of the standard basis vectors. -/
theorem example_0_3_standard (d : ℕ) :
    {x : Fin (d + 1) → ℝ | ∑ i, x i = 1 ∧ ∀ i, 0 ≤ x i} =
      convexHull ℝ (range fun i => Pi.single i 1) := by
  have h := simplex_eq_convexHull d
  rw [Finset.coe_image, Finset.coe_univ, image_univ] at h
  rw [← h]
  ext x
  exact and_comm

/-- **Example 0.9** (pp. 16–17). The image of a polytope under an affine map is a polytope. -/
theorem example_0_9 {P : Set E} (hP : IsPolytope P) (π : E →ᵃ[ℝ] F) : IsPolytope (π '' P) :=
  isPolytope_image_affineMap hP π

end LecturesOnPolytopes

module

public import TopComb.Convex.HyperplaneFace

@[expose] public section

/-!
# Singleton intersections with a supporting hyperplane

A point distinct from all points of a finite configuration cannot belong to its convex hull
on a supporting hyperplane containing at most one configuration point. This is the
support restriction used in the planar case of Theorem 1.0.3 of arXiv:0710.4668.
-/

namespace ReayThrackles

open TopComb

/-- A supporting hyperplane containing at most one point of an injective configuration
cannot contain another configuration point in its convex hull. This is the singleton-face
case of Proposition 2.1.2 of arXiv:0710.4668. -/
theorem not_mem_convexHull_of_unique_zero {ι E : Type*} [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ) (p : ι → E)
    (hp : Function.Injective p) (S : Finset ι) (a : ι) (ha : a ∉ S)
    (hfa : f (p a) = 0) (hnonneg : ∀ i ∈ S, 0 ≤ f (p i))
    (hcard : (S.filter (fun i => f (p i) = 0)).card ≤ 1) :
    p a ∉ convexHull ℝ (p '' (S : Set ι)) := by
  intro hpa
  have hzero := mem_convexHull_zero_of_nonneg f (s := p '' (S : Set ι))
    (by rintro _ ⟨i, hi, rfl⟩; exact hnonneg i hi) hpa hfa
  have hsub : {y ∈ p '' (S : Set ι) | f y = 0}.Subsingleton := by
    rintro _ ⟨⟨i, hi, rfl⟩, hfi⟩ _ ⟨⟨j, hj, rfl⟩, hfj⟩
    exact congrArg p (Finset.card_le_one.mp hcard i
      (Finset.mem_filter.mpr ⟨hi, hfi⟩) j (Finset.mem_filter.mpr ⟨hj, hfj⟩))
  rw [convexHull_eq_self.mpr (show Convex ℝ _ from hsub.convex)] at hzero
  obtain ⟨i, hi, hia⟩ := hzero.1
  exact ha (hp hia ▸ hi)

end ReayThrackles

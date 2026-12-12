module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Traces of generated convex sets

A convex hull generated inside a set is determined by its trace on that set. This is used in
the convex-set consequence of Theorem 4.4 of arXiv:1608.04279.
-/

namespace TopComb

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- A convex hull generated inside `V` is the hull of its trace on `V`
(the consequence of Theorem 4.4 of arXiv:1608.04279). -/
theorem convexHull_inter_eq_of_subset {S V : Set E} (hSV : S ⊆ V) :
    convexHull ℝ (convexHull ℝ S ∩ V) = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact convexHull_min Set.inter_subset_left (convex_convexHull ℝ S)
  · exact convexHull_mono (fun x hx => ⟨subset_convexHull ℝ S hx, hSV hx⟩)

/-- Distinct convex hulls generated in `V` have distinct traces on `V`
(the consequence of Theorem 4.4 of arXiv:1608.04279). -/
theorem injective_convexHull_inter {S : ι → Set E} {V : Set E} (hSV : ∀ i, S i ⊆ V)
    (hinj : Function.Injective (fun i => convexHull ℝ (S i))) :
    Function.Injective (fun i => convexHull ℝ (S i) ∩ V) := by
  intro i j hij
  apply hinj
  have h := congrArg (convexHull ℝ) hij
  simpa only [convexHull_inter_eq_of_subset (hSV i),
    convexHull_inter_eq_of_subset (hSV j)] using h

end TopComb

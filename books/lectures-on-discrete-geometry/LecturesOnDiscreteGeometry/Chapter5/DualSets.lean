module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Convex.Polar

/-!
# Chapter 5: Dual sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.1, p. 80.
-/

public section

open Set

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Definition 5.1.3** (p. 80). The set dual to `X` consists of the points `y` with `⟨x, y⟩ ≤ 1`
for all `x ∈ X`. -/
theorem definition_5_1_3 (X : Set (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace.oneSidedPolar X = {y | ∀ x ∈ X, inner ℝ x y ≤ 1} := by
  ext y
  exact InnerProductSpace.mem_oneSidedPolar

/-- **Properties of the dual set** (p. 80). The dual set is closed, convex and contains `0`, and the
dual of the dual set is the closure of `conv (X ∪ {0})`. In particular a closed convex set that
contains `0` is the dual of its dual. -/
theorem page_80_dual_set (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (InnerProductSpace.oneSidedPolar X) ∧
      Convex ℝ (InnerProductSpace.oneSidedPolar X) ∧ 0 ∈ InnerProductSpace.oneSidedPolar X ∧
      InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar X) =
        closure (convexHull ℝ (X ∪ {0})) ∧
      (IsClosed X → Convex ℝ X → 0 ∈ X →
        InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar X) = X) := by
  have h : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar X) =
      closure (convexHull ℝ (X ∪ {0})) := by
    rw [InnerProductSpace.oneSidedPolar_oneSidedPolar, union_singleton]
  refine ⟨?_, InnerProductSpace.convex_oneSidedPolar X,
    InnerProductSpace.zero_mem_oneSidedPolar X, h, fun hc hconv h0 => ?_⟩
  · rw [definition_5_1_3, ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  · rw [h, union_eq_self_of_subset_right (singleton_subset_iff.2 h0), hconv.convexHull_eq,
      hc.closure_eq]

end LecturesOnDiscreteGeometry

module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polar

/-!
# Lecture 2: polar sets

G. M. Ziegler, *Lectures on Polytopes*, Section 2.3, pp. 61–62.

The polar `StrongDual.oneSidedPolar P` is the set of the linear functionals `c` with `c x ≤ 1` for
all `x ∈ P`. The double polar is the set of the points `y` with `c y ≤ 1` for all `c` in the polar.
-/

@[expose] public section

open Set Convex StrongDual

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The double polar of a set, as a subset of the space itself (Section 2.3, p. 61). -/
def doublePolar (P : Set E) : Set E := {y | ∀ c ∈ oneSidedPolar P, c y ≤ 1}

/-- **Theorem 2.11(i)** (p. 62). Polarity reverses inclusions, and the double polar preserves
them. -/
theorem theorem_2_11_i {P Q : Set E} (h : P ⊆ Q) :
    oneSidedPolar Q ⊆ oneSidedPolar P ∧ doublePolar P ⊆ doublePolar Q :=
  ⟨oneSidedPolar_antitone h, fun _ hy c hc => hy c (oneSidedPolar_antitone h hc)⟩

/-- **Theorem 2.11(ii)** (p. 62). A set is contained in its double polar. -/
theorem theorem_2_11_ii (P : Set E) : P ⊆ doublePolar P := fun x hx c hc => by
  rw [oneSidedPolar_def] at hc
  exact hc x hx

/-- **Theorem 2.11(iii)** (p. 62). The polar and the double polar are convex. -/
theorem theorem_2_11_iii (P : Set E) :
    Convex ℝ (oneSidedPolar P) ∧ Convex ℝ (doublePolar P) := by
  refine ⟨convex_oneSidedPolar P, ?_⟩
  rw [doublePolar, bipolar_oneSidedPolar]
  exact (convex_convexHull ℝ _).closure

/-- **Theorem 2.11(iv)** (p. 62). The polar and the double polar contain the origin. -/
theorem theorem_2_11_iv (P : Set E) : 0 ∈ oneSidedPolar P ∧ 0 ∈ doublePolar P :=
  ⟨zero_mem_oneSidedPolar P, fun c _ => by simp⟩

/-- **Theorem 2.11(v)** (p. 62). A polytope that contains the origin is equal to its double
polar. -/
theorem theorem_2_11_v {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ P) : doublePolar P = P := by
  rw [doublePolar, bipolar_oneSidedPolar, insert_eq_of_mem h0, hP.convex.convexHull_eq]
  exact hP.isCompact.isClosed.closure_eq

/-- **Theorem 2.11(vi)** (p. 62). The polar of the convex hull of a set `V` is given by the
inequalities `a v ≤ 1` for `v ∈ V`. No assumption on the origin is needed. -/
theorem theorem_2_11_vi (V : Set E) :
    oneSidedPolar (convexHull ℝ V) = {a | ∀ v ∈ V, a v ≤ 1} := by
  rw [oneSidedPolar_convexHull, oneSidedPolar_def]

end LecturesOnPolytopes

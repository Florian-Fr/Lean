module

public import TopComb.Convex.MatrixPolyhedron

/-!
# Lecture 1: the Farkas lemmas III and IV

G. M. Ziegler, *Lectures on Polytopes*, Propositions 1.9 and 1.10, pp. 41–43.

A row vector `c` is a function on the set of the rows, `c ᵥ* A` is the product `cA`, and `c ⬝ᵥ z` is
the product `cz`. `Xor` says that exactly one of the two alternatives holds.
-/

public section

open Matrix Set TopComb
open scoped Pointwise

namespace LecturesOnPolytopes

/-- **Proposition 1.9** (p. 41), the Farkas lemma for valid inequalities. The inequality `a₀ x ≤ z₀`
holds for all `x` with `A x ≤ z` if and only if (i) there is a row vector `c ≥ 0` with `c A = a₀`
and `c z ≤ z₀`, or (ii) there is a row vector `c ≥ 0` with `c A = 0` and `c z < 0`, or both. -/
theorem proposition_1_9 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (z : Fin m → ℝ)
    (a₀ : Fin d → ℝ) (z₀ : ℝ) :
    (∀ x : Fin d → ℝ, A *ᵥ x ≤ z → a₀ ⬝ᵥ x ≤ z₀) ↔
      (∃ c : Fin m → ℝ, 0 ≤ c ∧ c ᵥ* A = a₀ ∧ c ⬝ᵥ z ≤ z₀) ∨
        ∃ c : Fin m → ℝ, 0 ≤ c ∧ c ᵥ* A = 0 ∧ c ⬝ᵥ z < 0 :=
  forall_mulVec_le_imp_dotProduct_le_iff A z a₀ z₀

/-- **Proposition 1.10** (p. 42), the Farkas lemma for V-polyhedra. Either there are `t, u ≥ 0` with
`∑ i, t i = 1` and `x = V t + Y u`, or there are a number `α` and a row vector `a` with `a v_i ≤ α`
for the columns `v_i` of `V`, `a y_j ≤ 0` for the columns `y_j` of `Y`, and `a x > α`, but not
both. -/
theorem proposition_1_10 {d n n' : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (Y : Matrix (Fin d) (Fin n') ℝ) (x : Fin d → ℝ) :
    Xor (∃ (t : Fin n → ℝ) (u : Fin n' → ℝ), 0 ≤ t ∧ 0 ≤ u ∧ ∑ i, t i = 1 ∧ x = V *ᵥ t + Y *ᵥ u)
      (∃ (α : ℝ) (a : Fin d → ℝ), (∀ i, a ⬝ᵥ V.col i ≤ α) ∧ (∀ j, a ⬝ᵥ Y.col j ≤ 0) ∧
        α < a ⬝ᵥ x) :=
  xor_exists_mulVec_add_mulVec_eq V Y x

/-- **Proposition 1.10** (p. 42) without coordinates. A point `x` does not lie in `conv V + cone Y`
if and only if there are a linear functional `f` and a number `α` with `f v ≤ α` for `v ∈ V`,
`f y ≤ 0` for `y ∈ Y`, and `f x > α`. -/
theorem proposition_1_10_functional {E : Type*} [AddCommGroup E] [Module ℝ E] (V Y : Finset E)
    (x : E) :
    x ∉ convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (Y : Set E) : Set E) ↔
      ∃ (f : Module.Dual ℝ E) (α : ℝ), (∀ v ∈ V, f v ≤ α) ∧ (∀ y ∈ Y, f y ≤ 0) ∧ α < f x :=
  notMem_convexHull_add_hull_iff

end LecturesOnPolytopes

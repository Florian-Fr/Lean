module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simultaneously bounding a finite family of continuous odd functions

Dividing each function by `1 + ∑ |fᵢ|` preserves oddness and the signs of linear
combinations, and bounds every function by one. This supplies bounded test functions
for the linear-extension argument in Theorem 4 of arXiv:2106.14677.
-/

noncomputable section

open scoped BigOperators

namespace TopComb.OddMaps

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]

/-- A common positive denominator for a finite family of continuous real functions. -/
def familyDenom (f : ι → C(X, ℝ)) (x : X) : ℝ := 1 + ∑ i, |f i x|

theorem familyDenom_pos (f : ι → C(X, ℝ)) (x : X) : 0 < familyDenom f x := by
  unfold familyDenom
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => abs_nonneg _)

theorem continuous_familyDenom (f : ι → C(X, ℝ)) : Continuous (familyDenom f) := by
  unfold familyDenom
  fun_prop

/-- The simultaneously bounded family, with a common denominator preserving signs. -/
def normalizedFamily (f : ι → C(X, ℝ)) (i : ι) : C(X, ℝ) :=
  ⟨fun x => f i x / familyDenom f x,
    (f i).continuous.div (continuous_familyDenom f) (fun x => ne_of_gt (familyDenom_pos f x))⟩

@[simp] theorem normalizedFamily_apply (f : ι → C(X, ℝ)) (i : ι) (x : X) :
    normalizedFamily f i x = f i x / familyDenom f x := rfl

/-- Every normalized function is bounded by one. -/
theorem abs_normalizedFamily_le_one (f : ι → C(X, ℝ)) (i : ι) (x : X) :
    |normalizedFamily f i x| ≤ 1 := by
  classical
  rw [normalizedFamily_apply, abs_div, abs_of_pos (familyDenom_pos f x)]
  apply (div_le_one (familyDenom_pos f x)).mpr
  have hi := Finset.single_le_sum (f := fun j => |f j x|)
    (fun j _ => abs_nonneg (f j x)) (Finset.mem_univ i)
  unfold familyDenom
  linarith

theorem familyDenom_invariant {τ : X → X} (f : ι → C(X, ℝ))
    (ho : ∀ i x, f i (τ x) = -f i x) (x : X) : familyDenom f (τ x) = familyDenom f x := by
  simp only [familyDenom, ho, abs_neg]

/-- Simultaneous normalization preserves oddness. -/
theorem normalizedFamily_odd {τ : X → X} (f : ι → C(X, ℝ))
    (ho : ∀ i x, f i (τ x) = -f i x) (i : ι) (x : X) :
    normalizedFamily f i (τ x) = -normalizedFamily f i x := by
  simp only [normalizedFamily_apply, ho, familyDenom_invariant f ho, neg_div]

theorem sum_normalizedFamily (f : ι → C(X, ℝ)) (c : ι → ℝ) (x : X) :
    ∑ i, c i * normalizedFamily f i x = (∑ i, c i * f i x) / familyDenom f x := by
  simp only [normalizedFamily_apply, ← mul_div_assoc, Finset.sum_div]

/-- Every positive linear combination stays positive after normalization. -/
theorem sum_normalizedFamily_pos (f : ι → C(X, ℝ)) (c : ι → ℝ) (x : X)
    (h : 0 < ∑ i, c i * f i x) : 0 < ∑ i, c i * normalizedFamily f i x := by
  rw [sum_normalizedFamily]
  exact div_pos h (familyDenom_pos f x)

end TopComb.OddMaps

module

public import TopComb.TransformationGroups.ExercisesIAcyclicPeriodic

/-!
# Chapter I, Section 8: periodic homeomorphisms of acyclic spaces

Bredon, *Introduction to Compact Transformation Groups*, Theorem I.8.2 (p. 60).

* Theorem I.8.2: `theorem_I_8_2`.

Encodings. "Compact" is compact Hausdorff, "acyclic" is `TopComb.Cech.IsAcyclic` (integral Čech
cohomology of a point), and "finite-dimensional" is a bound for the covering dimension; the space
found here has dimension at most `3`. The period of a self-homeomorphism is its order in the group
of self-homeomorphisms. The period `r` is greater than `1`: the identity is the only homeomorphism
of period `1`, and `1` is not a prime power in the convention of Mathlib's `IsPrimePow`.
-/

@[expose] public section

open TopComb

namespace CompactTransformationGroups

/-- **Theorem I.8.2** (p. 60): if `r > 1` is not a prime power, then there is a compact, acyclic,
finite-dimensional space which admits a self-homeomorphism of period `r` without fixed points. -/
theorem theorem_I_8_2 {r : ℕ} (hr : 1 < r) (hnp : ¬ IsPrimePow r) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X),
      Cech.IsAcyclic X ∧ coveringDim X ≤ 3 ∧ ∃ T : X ≃ₜ X, orderOf T = r ∧ ∀ x, T x ≠ x :=
  exists_acyclic_periodic_homeomorph hr hnp

end CompactTransformationGroups

module

public import TopComb.ColoredTverberg.Rainbow

@[expose] public section

/-! # The standard-coloring statement used in the BMZ reduction -/

namespace TopComb

/-- The optimal colored Tverberg conclusion for the standard BMZ coloring. -/
def BMZCore (r d : ℕ) : Prop :=
  ∀ f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ,
    ContinuousOn f (bmzCx r d).space →
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)),
      (∀ i, σ i ∈ (bmzCx r d).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ

end TopComb

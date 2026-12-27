module

public import TopComb.ConvexEquipartitions.Cells

@[expose] public section

/-!
# The zero property of the configuration space times an interval

`ZeroProperty d n` is the topological input for convex partitions with equal values of `d - 1`
measures and one continuous function: an equivariant map from the product of the complex of cells
`cellComplex d n` and the interval `[0, 1]` to `(ℝ^(d-2))^n × ℝ^n`, whose second component is
negative at the time `0` and positive at the time `1`, has a point where the `n` vectors of the
first component agree and the second component is zero.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Adv. Math. (2026) (arXiv:1804.03057).
-/

namespace TopComb.ConvexEquipartitions

/-- **The zero property**: let `g` and `φ` be continuous and equivariant for the permutations of
`Fin n` on the product of the realization of `cellComplex d n` and `[0, 1]`, with values in the
`n`-tuples of vectors of `ℝ^(d-2)` and of real numbers. If all coordinates of `φ` are negative at
the time `0` and positive at the time `1`, then at some point the `n` vectors of `g` are equal and
`φ` is zero. -/
def ZeroProperty (d n : ℕ) : Prop :=
  ∀ (g : (Cell d n → ℝ) → ℝ → Fin n → Fin (d - 2) → ℝ) (φ : (Cell d n → ℝ) → ℝ → Fin n → ℝ),
    ContinuousOn (Function.uncurry g) (Realization (cellComplex d n) ×ˢ Set.Icc 0 1) →
    ContinuousOn (Function.uncurry φ) (Realization (cellComplex d n) ×ˢ Set.Icc 0 1) →
    (∀ σ : Equiv.Perm (Fin n), ∀ q ∈ Realization (cellComplex d n), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g (AKS.pAct σ q) s = tupAct σ (g q s)) →
    (∀ σ : Equiv.Perm (Fin n), ∀ q ∈ Realization (cellComplex d n), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      φ (AKS.pAct σ q) s = tupAct σ (φ q s)) →
    (∀ q ∈ Realization (cellComplex d n), ∀ i, φ q 0 i < 0) →
    (∀ q ∈ Realization (cellComplex d n), ∀ i, 0 < φ q 1 i) →
    ∃ q ∈ Realization (cellComplex d n), ∃ s ∈ Set.Icc (0 : ℝ) 1,
      (∀ i j, g q s i = g q s j) ∧ φ q s = 0

end TopComb.ConvexEquipartitions

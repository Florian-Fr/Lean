module

public import TopComb.Index.Height
public import TopComb.Index.JoinAction

/-!
# Pairs of indices of factors and products

`IsIndexPair M n` states that there are finite free simplicial `ℤ/2`-complexes of index `M` whose
product with the diagonal involution has index `n`. `IsHeightIndexPair M n` moreover prescribes the
heights of the factors and of the product.
-/

@[expose] public section

noncomputable section
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

namespace TopComb.Hedetniemi

/-- There are finite simplicial complexes `L` and `K` with free simplicial involutions such that
`ind L = ind K = M` and `ind (L × K) = n`. -/
def IsIndexPair (M n : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
    (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
    (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
    (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
    IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
    Z2.ind L.Realization = M ∧ Z2.ind K.Realization = M ∧
    Z2.ind (L.Realization × K.Realization) = n

/-- There are finite simplicial complexes `L` and `K` with free simplicial involutions such that
`ind L = ind K = M` and `ind (L × K) = n`, the height of `L` is `M`, and the heights of `K` and of
`L × K` are `n`. -/
def IsHeightIndexPair (M n : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
    (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
    (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
    (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
    IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
    Z2.ind L.Realization = M ∧ Z2.ind K.Realization = M ∧
    Z2.ind (L.Realization × K.Realization) = n ∧
    Z2.ht L.Realization = M ∧ Z2.ht K.Realization = n ∧
    Z2.ht (L.Realization × K.Realization) = n

theorem IsHeightIndexPair.isIndexPair {M n : ℕ} (h : IsHeightIndexPair M n) : IsIndexPair M n := by
  obtain ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, h3, h4, h5⟩

end TopComb.Hedetniemi

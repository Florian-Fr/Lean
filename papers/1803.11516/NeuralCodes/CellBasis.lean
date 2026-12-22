module

public import NeuralCodes.CellStep

/-!
# Cycle bases and tetrahedron boundaries

A basis of two-cycles in a two-dimensional complex will be represented by
tetrahedron boundaries after a sequence of elementary expansions. The sign
accounts for the order of the four labels.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

structure BasisOn {n : ℕ} (X : Cx) (b : Fin n → Chains) : Prop where
  cycle : ∀ i, supp ℤ (aug X) 3 (b i) ∧ bd ℤ (b i) = 0
  span : ∀ z : Chains, supp ℤ (aug X) 3 z → bd ℤ z = 0 →
    ∃ f : Fin n → ℤ, ∑ i, f i • b i = z
  independent : LinearIndependent ℤ b

structure Exposes (Y : Cx) (z : Chains) (s : Finset ℕ) : Prop where
  card : s.card = 4
  proper : ∀ t ⊂ s, t ∈ aug Y
  homologous : ∃ (a : ℤ) (u : Chains), a * a = 1 ∧ supp ℤ (aug Y) 4 u ∧
    a • bdFace ℤ s = z + bd ℤ u

end NeuralCodes.Cells

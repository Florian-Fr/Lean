module

public import NeuralCodes.CellContraction
public import NeuralCodes.Basic
public import TopComb.Simplicial.OrientedChains

/-!
# Triangulated polygons on natural number labels

The boundary follows a path of distinct vertices and then returns along the
closing edge. A triangulation splits this path at the third vertex of the
triangle incident to the closing edge.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

abbrev Cx := PreAbstractSimplicialComplex ℕ

def aug (K : Cx) : Set (Finset ℕ) := {s | s = ∅ ∨ s ∈ K}

def Small (K : Cx) : Prop := K.faces.Finite ∧ ∀ s ∈ K, s.card ≤ 4

noncomputable def line (a : ℕ) : List ℕ → Chains
  | [] => 0
  | b :: p => oriented ℤ [a,b] + line b p

inductive Disk (K : Cx) : ℕ → ℕ → List ℕ → Chains → Prop
  | edge {a b : ℕ} : ({a,b} : Finset ℕ) ∈ K → Disk K a b [] 0
  | split {a b c : ℕ} {p q : List ℕ} {s t : Chains} :
      Disk K a b p s → Disk K b c q t → ({a,b,c} : Finset ℕ) ∈ K →
      Disk K a c (p ++ b :: q) (s + t + oriented ℤ [a,b,c])

end NeuralCodes.Cells

module

public import TopComb.Morse.SuperlevelCW
public import TopComb.Covering.Dold
public import TopComb.Covering.FreeCells
public import TopComb.Covering.FreeModels
public import TopComb.Index.Connectivity

@[expose] public section

/-!
# Cellular Dold-type obstructions

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CellObstructions.lean` (general part).
-/

noncomputable section
namespace TopComb.ConnectedCover

open Set Topology Finset EquivariantMorse ContinuousMap Examples
def CellDold := ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (E : Type) [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E],
    ∀ d, ConnectedBelow E d → ∀ m (Y : Type) [TopologicalSpace Y] [MulAction G Y], FreeCells G Y m →
    ∀ f : C(E,Y), Equivariant G f → d ≤ m

theorem CellDold.toDold (h : CellDold) : DoldInput := by
  intro G _ _ _ E B _ _ _ p hp d hd m Z W _ _ q hq f hf
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  let T : FreeModel G m := ⟨Z,W,q,hq⟩
  exact h G E d hd m W T.cells f hf

variable {G E V : Type} [Group G] [Fintype G] [Nontrivial G] [Fintype V]
    [TopologicalSpace E] [MulAction G E] (K : AbstractSimplicialComplex V)

end TopComb.ConnectedCover

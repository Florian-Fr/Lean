module

public import TopologicalFLM.LocalEquivariant
public import TauCeti.Topology.CWComplex.Classical.Covering
public import TauCeti.Topology.CWComplex.Comparison
import all TauCeti.Topology.CWComplex.Abstract.Classical
import all TauCeti.Topology.CWComplex.Comparison
public import TopComb.Covering.FreeCells

@[expose] public section
noncomputable section
namespace TopologicalFLM.EquivariantMorse
open TopComb TopComb.EquivariantMorse

open Set Topology ConnectedCover Sampling ContinuousMap TauCeti
open Topology.RelCWComplex
variable {G Y : Type} [Group G] {d : ℕ}

theorem cells_factor [Fintype G] {X : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {i : C(X,Y)} (h : Factors G i d) : CellFactors G i d := by
  obtain ⟨Z,h⟩ := h
  exact ⟨Z.total,Z.top,Z.act,Z.cells,h⟩
end TopologicalFLM.EquivariantMorse

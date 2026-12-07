module

public import TopologicalFLM.LocalEquivariant
public import TauCeti.Topology.CWComplex.Classical.Covering
public import TauCeti.Topology.CWComplex.Comparison
import all TauCeti.Topology.CWComplex.Comparison
import all TauCeti.Topology.CWComplex.Abstract.Classical

@[expose] public section
noncomputable section
namespace TopologicalFLM.EquivariantMorse

open Set Topology ConnectedCover Sampling ContinuousMap TauCeti
open Topology.RelCWComplex
variable {G Y : Type} [Group G] {d : ℕ}

/-- A finite free action on an absolute CW structure. The action is free on
cell labels and acts by translation of characteristic maps (with disk
parameters unchanged). This exhibits free equivariant cells in each degree. -/
def FreeCells (G Y : Type) [Group G] [TopologicalSpace Y] [MulAction G Y] (d : ℕ) :=
  ∃ (_ : T2Space Y) (_ : ContinuousConstSMul G Y) (_ : IsCancelSMul G Y) (_ : CWComplex (univ : Set Y)),
    RelCWComplex.Finite (univ : Set Y) ∧ (∀ n,d < n → IsEmpty (cell (univ : Set Y) n)) ∧
    ∀ n,∃ (_ : MulAction G (cell (univ : Set Y) n)),
      IsCancelSMul G (cell (univ : Set Y) n) ∧
      ∀ (g : G) (c : cell (univ : Set Y) n) x, RelCWComplex.map n (g • c) x = g • RelCWComplex.map n c x

theorem FreeModel.cells [Fintype G] (Z : FreeModel G d) : FreeCells G Z.total d := by
  let C := (univ : Set Z.base.set)
  let _ := cwComplexUniv Z.base.set
  have := finite_cwComplexUniv Z.base.set
  have hdim (n : ℕ) (hn : d < n) : IsEmpty (cell C n) := by
    have := Z.base.dim n hn
    exact ⟨fun i => isEmptyElim (show cell Z.base.set n from ((toRelativeCWComplex Z.base.set).toRelCWComplexCellEquiv n) i)⟩
  have h := Z.cover.isCoveringMap
  have := h.t2Space
  have hf (b : Z.base.set) : Finite ↥(Z.projection ⁻¹' {b}) := by
    obtain ⟨x,hx⟩ := Z.cover.surjective b
    exact Finite.of_equiv G (Z.cover.fiberEquivGroup ⟨x,hx⟩).symm
  let _ := cwComplexPreimage C h
  refine ⟨inferInstance,Z.cover.toContinuousConstSMul,Z.cover.isCancelSMul,cwComplexPreimage C h, finite_cwComplexPreimage C h hf,?_,fun n => ?_⟩
  · intro n hn
    have := hdim n hn
    exact ⟨fun i => isEmptyElim ((cellPreimageEquiv C h n i).1)⟩
  exact ⟨cellPreimageMulAction C Z.cover n,isCancelSMul_cellPreimage C Z.cover, map_smul_cellPreimage C Z.cover⟩

def HasFreeCW (G M : Type) [Group G] [TopologicalSpace M] [MulAction G M] (d : ℕ) :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MulAction G Y), FreeCells G Y d ∧
    ∃ (j : C(M,Y)) (v : C(Y,M)), Equivariant G j ∧ Equivariant G v ∧
      GHomotopic G (v.comp j) (ContinuousMap.id M) ∧ GHomotopic G (j.comp v) (ContinuousMap.id Y)

theorem HasModel.freeCW [Fintype G] [TopologicalSpace Y] [MulAction G Y] (h : HasModel G Y d) :
    HasFreeCW G Y d := by
  obtain ⟨Z,h⟩ := h
  exact ⟨Z.total,Z.top,Z.act,Z.cells,h⟩

def CellFactors {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Type) [Group G] [MulAction G X] [MulAction G Y] (i : C(X,Y)) (d : ℕ) :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T),FreeCells G T d ∧
    ∃ (j : C(X,T)) (v : C(T,Y)), Equivariant G j ∧ Equivariant G v ∧ GHomotopic G i (v.comp j)

theorem cells_factor [Fintype G] {X : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {i : C(X,Y)} (h : Factors G i d) : CellFactors G i d := by
  obtain ⟨Z,h⟩ := h
  exact ⟨Z.total,Z.top,Z.act,Z.cells,h⟩
end TopologicalFLM.EquivariantMorse

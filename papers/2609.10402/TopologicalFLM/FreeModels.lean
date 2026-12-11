module

public import TopologicalFLM.UniformCover
public import TopComb.Morse.InvariantIndex
public import TopComb.Covering.FreeModels
public import TopologicalFLM.OrdinaryMorse
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.EquivariantMorse
open TopComb TopComb.EquivariantMorse

open Set Topology ConnectedCover Sampling ContinuousMap TauCeti
open scoped Manifold ContDiff
variable {G M N : Type} [Group G] [TopologicalSpace M] [TopologicalSpace N] [MulAction G M] [MulAction G N]

attribute [instance] FreeModel.top FreeModel.act

theorem lift_model [Fintype G] (lift : CoverLiftInput) {B : Type} [TopologicalSpace B]
    {p : C(M,B)} (hp : IsQuotientCoveringMap p G) {d : ℕ} (h : Factorization.Model B d) :
    HasModel G M d := by
  obtain ⟨W,_,_,_,_,⟨e⟩,hd⟩ := h
  let Z : FiniteModel d := { space := W,set := Set.univ,dim := hd }
  let a : HomotopyEquiv Z.set B := (Homeomorph.Set.univ W).toHomotopyEquiv.trans e
  let T : FreeModel G d := ⟨Z,Pull hp a.toFun,Pull.fst hp a.toFun,Pull.quotient hp a.toFun⟩
  obtain ⟨j,hj,h,h'⟩ := lift G M B Z.set _ hp a
  exact ⟨T,j,Pull.snd hp a.toFun,hj,fun _ _ => rfl,h,h'⟩

end TopologicalFLM.EquivariantMorse

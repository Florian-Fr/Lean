module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section

/-!
# Finite CW models

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SamplingFactor.lean` (general part), `TopologicalFLM/ConnectedModel.lean`.
-/

noncomputable section
open Finset
namespace TopComb.Sampling
open Topology
open scoped Classical

open ContinuousMap
universe u
structure FiniteModel (d : ℕ) where
  space : Type u
  [top : TopologicalSpace space]
  [t2 : T2Space space]
  set : Set space
  [cw : CWComplex set]
  [fin : RelCWComplex.Finite set]
  dim : ∀ n,d < n → IsEmpty (RelCWComplex.cell set n)
attribute [instance] FiniteModel.top FiniteModel.t2 FiniteModel.cw FiniteModel.fin

variable {J : Type u} [Fintype J]

end TopComb.Sampling

end

@[expose] public section

noncomputable section
open Finset
namespace TopComb.Sampling

open Topology Topology.RelCWComplex Metric
universe u
variable {d : ℕ} (Z : FiniteModel.{u} d) (x : Z.set)
namespace FiniteModel
theorem pre (n : ℕ) (i : cell Z.set n) : IsPreconnected (closedCell n i) :=
  (convex_closedBall _ _).isPreconnected.image _ (continuousOn n i)
def component : Subcomplex Z.set :=
  CWComplex.Subcomplex.mk' _ (connectedComponentIn Z.set x.val)
    (fun n => {i : cell Z.set n | closedCell n i ⊆ connectedComponentIn Z.set x.val}) (fun _ i => i.2) (by
      ext y
      constructor
      · intro h
        obtain ⟨n,i,hi⟩ := Set.mem_iUnion₂.mp h
        exact i.2 (openCell_subset_closedCell _ _ hi)
      intro h
      have hy := connectedComponentIn_subset Z.set x.val h
      rw [←CWComplex.iUnion_openCell_eq_complex (C := Z.set)] at hy
      obtain ⟨n,i,hi⟩ := Set.mem_iUnion₂.mp hy
      have he : closedCell n i ⊆ connectedComponentIn Z.set x.val := by
        rw [connectedComponentIn_eq h]
        exact (Z.pre n i).subset_connectedComponentIn (openCell_subset_closedCell n i hi) (closedCell_subset_complex ..)
      exact Set.mem_iUnion₂.mpr ⟨n,⟨i,he⟩,hi⟩)

def piece : FiniteModel.{u} d where
  space := Z.space
  set := ↑(Z.component x)
  dim n hn := by
    have := Z.dim n hn
    exact ⟨fun i => isEmptyElim (show (Z.component x).I n from i).val⟩

theorem choose {X : Type*} [TopologicalSpace X] (f : C(X,Z.set)) :
    ∃ (W : FiniteModel.{u} d) (j : C(X,W.set)) (v : C(W.set,Z.set)),
      v.comp j = f ∧ (ConnectedSpace X → ConnectedSpace W.set) := by
  by_cases h : ConnectedSpace X
  swap
  · exact ⟨Z,f,ContinuousMap.id _,rfl,fun h' => (h h').elim⟩
  let x := f (Classical.arbitrary X)
  let W := Z.piece x
  have hmem (z : X) : (f z).val ∈ W.set :=
    (isPreconnected_range (continuous_subtype_val.comp f.continuous)).subset_connectedComponentIn
      ⟨_,rfl⟩ (fun _ ⟨w,hw⟩ => hw ▸ (f w).2) ⟨z,rfl⟩
  refine ⟨W,⟨fun z => ⟨(f z).val,hmem z⟩,(continuous_subtype_val.comp f.continuous).subtype_mk _⟩,
    ⟨fun z => ⟨z.val,connectedComponentIn_subset _ _ z.property⟩,continuous_subtype_val.subtype_mk _⟩,rfl,fun _ => ?_⟩
  exact isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr x.property)
end FiniteModel
end TopComb.Sampling

end

end

module

public import NeuralCodes.CellStep
public import NeuralCodes.SplitKernel
public import TopComb.Simplicial.EdgePathCocycle
import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# The edge-path group on the active vertices

A finite family of faces involves only finitely many vertex labels. Restricting to
these labels gives a realization homeomorphic to the polyhedron, so path connectivity
and splitting of central extensions pass to the edge-path description.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb

/-- Extract a finite vertex type and a base vertex whose edge-path group has
the splitting property of the fundamental groups of the polyhedron. -/
theorem active_data {X : Cx} (hf : X.faces.Finite) [PathConnectedSpace (Nerve.Poly X)]
    (hp : ∀ y : Nerve.Poly X, Rabin.SplitsCentral (FundamentalGroup (Nerve.Poly X) y)) :
    Finite {x : ℕ // ({x} : Finset ℕ) ∈ X} ∧
      ∃ v, (∀ a, EdgeReachable (PreCx.toCx X) v a) ∧
        Rabin.SplitsCentral ((PreCx.toCx X).EdgePathGroup v) := by
  constructor
  · have := hf.to_subtype
    refine Finite.of_injective (fun v => (⟨{v.val}, v.property⟩ : X.faces)) ?_
    intro u v h
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  let K := PreCx.toCx X
  let e : K.Realization ≃ₜ Nerve.Poly X :=
    PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top X)
  have : PathConnectedSpace K.Realization := e.symm.pathConnectedSpace
  obtain ⟨y⟩ := (inferInstance : Nonempty K.Realization)
  obtain ⟨v, _⟩ := (K.isRelLowerSet_faces (K.support_mem y)).1
  refine ⟨v, K.nonempty_edgePath_of_pathConnectedSpace_realization v, ?_⟩
  exact splits_congr ((K.edgePathGroupMulEquivFundamentalGroup v).trans
    (e.toHomotopyEquiv.fundamentalGroupMulEquiv (K.vertex v))) (hp _)

end NeuralCodes.Cells

import RandomThresholds.LocalGlobalDiskCap
import TopComb.Simplicial.Homology.Bridge
import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-! Connect the topological disk hypothesis to actual primal connectivity
and mod-two simplicial homology. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

theorem realization_contractible : ContractibleSpace D.complex.Realization := by
  let _ : ContractibleSpace ↥(Metric.closedBall (0 : ℝ × ℝ) 1) := Metric.contractibleSpace_closedBall (by norm_num)
  obtain ⟨e⟩ := D.diskHomeo
  exact e.contractibleSpace

theorem primal_connected : (simplexGraph D.complex).Connected := by
  let _ := D.realization_contractible
  let _ : Nonempty (Fin D.n) := ⟨D.boundaryVertex 0⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := AbstractSimplicialComplex.nonempty_edgePath_of_pathConnectedSpace_realization D.complex u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w h p ih =>
    by_cases hne : u = v
    · subst v; exact ih
    · obtain ⟨s,hs,hu,hv⟩ := D.complex.isEdge_iff.mp h
      exact (simplexGraph_adj_of_face D.complex hs hu hv hne).reachable.trans ih

theorem disk_hZero (j : ℕ) : SetChain.HZero (ZMod 2) (SetChain.cxFaces D.complex) (j+1) := by
  let _ := D.realization_contractible
  exact (SetChain.isZero_singularHomology_iff_hZero (K:=D.complex) (ZMod 2) j).mp
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.of D.complex.Realization) (Nat.succ_ne_zero j))

/-- Primal connectivity of the outer-capped complex follows from actual
primal connectivity of the disk and a spoke at any boundary vertex. -/
theorem capped_primal_connected : (simplexGraph D.cappedComplex).Connected := by
  let G := simplexGraph D.complex
  let H := simplexGraph D.cappedComplex
  let incl : G →g H := ⟨D.liftVertex,by
    intro u v h
    refine ⟨fun he => h.1 (D.liftVertex.injective he),?_⟩
    have hface := D.liftFace_mem_capped h.2
    simpa [liftFace] using hface⟩
  have hA : H.Adj (D.liftVertex (D.boundaryVertex 0)) D.apex := by
    refine ⟨Fin.castSucc_ne_last _,?_⟩
    simpa [spoke,Finset.pair_comm] using D.spoke_mem_capped 0
  have hr : ∀ v : Fin (D.n+1), H.Reachable v D.apex := by
    intro v
    refine Fin.lastCases (SimpleGraph.Reachable.refl _) (fun u => ?_) v
    exact ((D.primal_connected.preconnected u (D.boundaryVertex 0)).map incl).trans hA.reachable
  exact ⟨fun u v => (hr u).trans (hr v).symm⟩

end DiskDomain
end RandomThresholds.LocalGlobal

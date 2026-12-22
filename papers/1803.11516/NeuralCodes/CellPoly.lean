module

public import TopComb.Simplicial.PresentationR4
public import NeuralCodes.ListModel
import TauCeti.AlgebraicTopology.NotSimplyConnected

/-!
# Fundamental groups of presentation complexes with natural number labels

Relabeling the vertices of a presentation complex preserves its realization
up to homeomorphism. This identifies the fundamental group of the labeled
polyhedron with the presented group at every basepoint.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.PresentationComplex TopComb.Nerve

variable {n : ℕ} (rs : List (FreeGroup (Fin n))) (e : U ↪ ℕ)

/-- The relabeled polyhedron realizes the same abstract presentation complex. -/
noncomputable def polyRealization :
    Poly ((genPre (maxFaces rs)).map e) ≃ₜ (complex rs).Realization := by
  classical
  exact (relabelHomeomorph _ e).symm.trans
    ((congrHomeomorph (map_genComplex (M := maxFaces rs)).symm).trans
      ((relabelHomeomorph _ (Function.Embedding.subtype _)).symm.trans
        (realizationHomeomorph (complex rs)).symm))

/-- The labeled polyhedron is path connected and has the prescribed fundamental group. -/
theorem poly_equiv :
    PathConnectedSpace (Poly ((genPre (maxFaces rs)).map e)) ∧
      ∀ y : Poly ((genPre (maxFaces rs)).map e),
        Nonempty (FundamentalGroup (Poly ((genPre (maxFaces rs)).map e)) y ≃*
          PresentedGroup {r | r ∈ rs}) := by
  let h := polyRealization rs e
  refine ⟨h.symm.pathConnectedSpace, fun y => ⟨?_⟩⟩
  exact ((h.toHomotopyEquiv.fundamentalGroupMulEquiv y).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)).trans
    (((complex rs).edgePathGroupMulEquivFundamentalGroup (base rs)).symm.trans
      (edgePathGroupEquiv rs).symm)

/-- Simple connectivity of the labeled polyhedron detects triviality of the presentation. -/
theorem simple_iff :
    SimplyConnectedSpace (Poly ((genPre (maxFaces rs)).map e)) ↔
      Subsingleton (PresentedGroup {r | r ∈ rs}) := by
  obtain ⟨hp, he⟩ := poly_equiv rs e
  rw [TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨y⟩ := hp.nonempty
    exact (he y).some.toEquiv.subsingleton_congr.mp (h y)
  · exact fun h => ⟨hp, fun y => (he y).some.toEquiv.subsingleton_congr.mpr h⟩

end NeuralCodes.Cells

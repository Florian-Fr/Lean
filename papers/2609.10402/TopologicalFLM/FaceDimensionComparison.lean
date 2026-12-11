module

public import TopologicalFLM.CompleteFaceTable
public import TopologicalFLM.FaceZeroValues
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory TauCeti Topology AbstractSimplicialComplex
variable {F V : Type} [Field F] [LinearOrder V] {K : AbstractSimplicialComplex V}
variable (fs : Facets V) (full : ∀ a, a ∈ faces fs ↔ a ∈ K)

include full in
theorem no_cells_above {d : ℕ} (hd : dimension fs < d) : IsEmpty (RealizationCell K d) := by
  constructor
  intro c
  obtain ⟨w,hw,he⟩ := face_word fs full c.val.property
  have size := ((dimension_le_iff fs 0 (dimension fs)).mp le_rfl).2 w hw
  have card := c.property
  rw [← he] at card
  have := w.toFinset_card_le
  omega

include full in
theorem singular_above_dimension {d : ℕ} (hd : dimension fs < d) :
    Subsingleton (HF F K.Realization d) := by
  let := realizationCWComplex K
  apply ModuleCat.subsingleton_of_isZero
  apply isZero_singularCohomology_univ_of_isEmpty_cell_gt K.Realization (RF F) (RF F) _ hd
  intro m hm
  exact ⟨fun c => (no_cells_above fs full hm).false (realizationCellEquiv K m c)⟩

include full in
theorem singularToFaces_above (h : Presentation fs) (carried : ∀ w ∈ fs, w.toFinset ∈ K)
    {d : ℕ} (hd : dimension fs < d) : Function.Bijective (singularToFaces (F := F) fs h carried d) := by
  classical
  have := singular_above_dimension (F := F) fs full hd
  have : Subsingleton (Hspace F fs d) := by
    rw [(above_dimension (F := F) fs d hd).2.2]
    infer_instance
  exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces

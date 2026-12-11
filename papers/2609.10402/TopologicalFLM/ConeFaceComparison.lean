module

public import TopologicalFLM.ConeFaceCohomology
public import TopologicalFLM.DegreeZeroComparison
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.Singular.Contractible

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory TauCeti
variable {F V : Type} [Field F] [LinearOrder V] {K : AbstractSimplicialComplex V} {v : V}
variable (fs : Facets V) (h : Presentation fs) (carried : ∀ w ∈ fs, w.toFinset ∈ K)
variable (full : ∀ a, a ∈ faces fs ↔ a ∈ K)
variable (unique : (fs.map List.toFinset).Nodup) (simple : ∀ w ∈ fs, w.Nodup)
variable (cone : PreAbstractSimplicialComplex.IsCone K.toPreAbstractSimplicialComplex v)
include h carried full unique simple cone

theorem cone_face_vanishes (d : ℕ) : Hspace F fs (d+1) = ⊥ := by
  unfold Hspace
  rw [cone_cycles_eq_boundaries h carried full unique simple cone]
  apply le_antisymm _ bot_le
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- The canonical restriction is bijective in every degree of a finite simplicial cone.
The apex may occur at any position in the ordered face words. -/
theorem singularToFaces_cone [Finite V] (d : ℕ) :
    Function.Bijective (singularToFaces (F := F) fs h carried d) := by
  cases d with
  | zero => exact singularToFaces_zero_bijective fs h carried full
  | succ d =>
    let := AbstractSimplicialComplex.contractibleSpace_realization_of_isCone cone
    have : Subsingleton (HF F K.Realization (d+1)) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_contractibleSpace (RF F) F (RF F) (TopCat.of K.Realization) (Nat.succ_ne_zero d))
    have : Subsingleton (Hspace F fs (d+1)) := by
      rw [cone_face_vanishes fs h carried full unique simple cone];infer_instance
    exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces

module

public import TopologicalFLM.DegreeZeroComparison

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory TauCeti VertexComponents FieldMatrix
attribute [local instance 1500] ModuleCat.instLinear
variable {F V : Type} [Field F] [LinearOrder V] [Finite V] (K : AbstractSimplicialComplex V)

/-- Degree-zero singular cohomology in the coordinates of the edge components. -/
def componentValues : HF F K.Realization 0 →ₗ[F] (Components K → F) where
  toFun u := Quot.lift (vertexValue u) (fun _ _ he => singularCohomologyZeroEval_eq_of_joined (joined_edge K he) u)
  map_add' x y := by
    funext c
    induction c using Quot.ind with
    | _ v => exact map_add (singularCohomologyZeroEval (X := TopCat.of K.Realization) (K.vertex v)) x y
  map_smul' t x := by
    funext c
    induction c using Quot.ind with
    | _ v => exact map_smul (singularCohomologyZeroEval (X := TopCat.of K.Realization) (K.vertex v)) t x

theorem componentValues_bijective : Function.Bijective (componentValues (F := F) K) := by
  constructor
  · intro u v e
    apply singularCohomologyZero_ext (X := TopCat.of K.Realization)
    intro x
    have path := joined_vertex K (mem_star K x)
    exact (singularCohomologyZeroEval_eq_of_joined path u).trans ((congrFun e (component K x)).trans
      (singularCohomologyZeroEval_eq_of_joined path v).symm)
  · intro f
    obtain ⟨u,hu⟩ := exists_singularCohomologyZeroEval_eq (X := TopCat.of K.Realization)
      (fun x => f (component K x)) (fun _ _ p => congrArg f (component_of_joined K p))
    refine ⟨u,funext fun c => ?_⟩
    induction c using Quot.ind with
    | _ v => exact (hu (K.vertex v)).trans (congrArg f (component_on_star K (vertex_mem_star K v)))

variable {K} [DecidableEq F] (fs : Facets V) (h : Presentation fs)
  (carried : ∀ w ∈ fs, w.toFinset ∈ K) (full : ∀ a, a ∈ faces fs ↔ a ∈ K)
include h carried full

/-- The length of the computed zeroth basis counts edge components. -/
theorem rank_zero_components : rank F fs 0 = Nat.card (Components K) := by
  let e := (coordinatesEquiv (F := F) fs 0).trans
    ((LinearEquiv.ofBijective _ (singularToFaces_zero_bijective (F := F) fs h carried full)).symm.trans
      (LinearEquiv.ofBijective _ (componentValues_bijective (F := F) K)))
  let : Finite (Components K) := inferInstanceAs (Finite (Quot _))
  let := Fintype.ofFinite (Components K)
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Nat.card_eq_fintype_card] using e.finrank_eq

/-- This count is the number of path components of the realization, including when it is empty. -/
theorem rank_zero_pathComponents : rank F fs 0 = Nat.card (ZerothHomotopy K.Realization) :=
  (rank_zero_components fs h carried full).trans (Nat.card_congr (realizationEquiv K))

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces

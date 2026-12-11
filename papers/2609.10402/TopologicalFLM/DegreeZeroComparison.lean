module

public import TopComb.Simplicial.VertexComponents
public import TopologicalFLM.FaceZeroValues

@[expose] public section
noncomputable section

namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory TauCeti FieldMatrix VertexComponents
attribute [local instance 1500] ModuleCat.instLinear
variable {F V : Type} [Field F] [LinearOrder V] {K : AbstractSimplicialComplex V}
variable (fs : Facets V) (h : Presentation fs) (carried : ∀ w ∈ fs, w.toFinset ∈ K)
variable (full : ∀ a, a ∈ faces fs ↔ a ∈ K)

def vertexWord (f : V → F) : List V → F
  | [] => 0
  | v :: _ => f v

abbrev vertexValue (u : HF F K.Realization 0) (v : V) :=
  singularCohomologyZeroEval (X := TopCat.of K.Realization) (K.vertex v) u

/-- The canonical comparison in degree zero sends a class to its values at the vertices. -/
theorem singularToFaces_zero_value (u : HF F K.Realization 0) :
    (singularToFaces fs h carried 0 u).val =
      (B F fs 0).mkQ (wordVec fs 0 (vertexWord (vertexValue u))) := by
  obtain ⟨z,rfl⟩ := (singularCx F K.Realization).moduleCat_homologyπ_surjective 0 u
  rw [singularToFaces_value]
  apply congrArg (B F fs 0).mkQ
  funext j
  simp only [wordVec,read_map]
  obtain ⟨v,he⟩ := singleton_of_level fs (List.get_mem (level fs 0) j)
  rw [he]
  exact cycleWord_vertex z v

include full

/-- There are no degree-zero boundaries, so equality of restrictions detects each vertex value. -/
theorem vertexValue_eq_of_restriction {u v : HF F K.Realization 0}
    (eq : singularToFaces fs h carried 0 u = singularToFaces fs h carried 0 v) (i : V) :
    vertexValue u i = vertexValue v i := by
  have e := congrArg Subtype.val eq
  rw [singularToFaces_zero_value,singularToFaces_zero_value] at e
  have inj : Function.Injective (B F fs 0).mkQ :=
    LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ _).trans (boundaries_zero fs))
  have hs := singleton_listed fs h full i
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hs
  have coord := congrFun (inj e) j
  simpa only [wordVec,read_map,hj,vertexWord] using coord

/-- Every component meets a vertex, so restriction detects every degree-zero singular class. -/
theorem singularToFaces_zero_injective [Finite V] :
    Function.Injective (singularToFaces (F := F) fs h carried 0) := by
  intro u v e
  apply singularCohomologyZero_ext (X := TopCat.of K.Realization)
  intro x
  let i := supportVertex K x
  have path : Joined x (K.vertex i) := joined_vertex K (mem_star K x)
  exact (singularCohomologyZeroEval_eq_of_joined path u).trans
    ((vertexValue_eq_of_restriction fs h carried full e i).trans (singularCohomologyZeroEval_eq_of_joined path v).symm)

/-- A closed vertex labeling extends uniquely to a function of the path component of each point. -/
theorem singularToFaces_zero_surjective :
    Function.Surjective (singularToFaces (F := F) fs h carried 0) := by
  intro y
  obtain ⟨x,hx,ex⟩ := y.property
  let label : Components K → F := Quot.lift (fun i => eval (level fs 0) x [i])
    (fun _ _ hi => cycle_constant_on_edge fs h full x hx hi)
  obtain ⟨u,hu⟩ := exists_singularCohomologyZeroEval_eq (X := TopCat.of K.Realization)
    (fun t => label (component K t)) (fun _ _ p => congrArg label (component_of_joined K p))
  refine ⟨u,Subtype.ext ?_⟩
  rw [singularToFaces_zero_value,← ex]
  apply congrArg (B F fs 0).mkQ
  funext j
  obtain ⟨v,he⟩ := singleton_of_level fs (List.get_mem (level fs 0) j)
  rw [wordVec,read_map,he]
  change vertexValue u v = x j
  calc
    _ = label (component K (K.vertex v)) := hu (K.vertex v)
    _ = label (ofVertex K v) := congrArg label (component_on_star K (vertex_mem_star K v))
    _ = eval (level fs 0) x [v] := rfl
    _ = x j := he ▸ eval_get _ (level_nodup h 0) x j

/-- Degree-zero affine restriction is an isomorphism over any field, including on empty and
disconnected finite simplicial complexes. -/
theorem singularToFaces_zero_bijective [Finite V] :
    Function.Bijective (singularToFaces (F := F) fs h carried 0) :=
  ⟨singularToFaces_zero_injective fs h carried full, singularToFaces_zero_surjective fs h carried full⟩

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces

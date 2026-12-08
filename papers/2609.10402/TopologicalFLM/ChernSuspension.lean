module

public import TopologicalFLM.ClassicalGroups

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

/-- The inclusion of the special unitary group into the unitary group. -/
def suInclusion (n : ℕ) : C(SU n,Unitary n) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

end TopologicalFLM.Geometry

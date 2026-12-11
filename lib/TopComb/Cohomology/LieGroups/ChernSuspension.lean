module

public import TopComb.Cohomology.Powers

@[expose] public section

/-!
# Chern classes and suspension

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ChernSuspension.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

/-- The inclusion of the special unitary group into the unitary group. -/
def suInclusion (n : ℕ) : C(SU n,Unitary n) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

end TopComb.Geometry

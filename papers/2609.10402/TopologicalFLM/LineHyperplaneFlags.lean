module

public import TopologicalFLM.FlagManifoldBound
public import TopComb.Cohomology.Flags.LineHyperplane

/-! The line–hyperplane incidence variety is the space of two ordered
orthogonal lines. Its degree-two vertex estimate is full-dimensional. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti ContinuousMap LineConfigurations Postnikov IntegralCup
open scoped InnerProductSpace

/-- For lines and hyperplanes in complex `(d+1)`-space, the degree of the
vertex estimate is `4d−2`, the real dimension of the incidence manifold. -/
theorem line_hyperplane_flag_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (hd : 0<d) (e : HomotopyEquiv K.Realization (LineHyperplanes d)) :
    Estimates 2 (4*d-2) (Fintype.card V) := by
  have h := orthogonal_partial_flag_vertices K d 2 (by omega)
    (e.trans (orthogonalLinesIncidence d).symm.toHomotopyEquiv)
  rwa [show 2*(2*(d+1)-2-1)=4*d-2 by omega] at h

end TopologicalFLM.Geometry

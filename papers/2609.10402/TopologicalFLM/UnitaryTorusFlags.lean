module

public import TopologicalFLM.FlagManifoldBound
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.FlagManifold
import all TauCeti.Topology.Algebra.Projectivization
import all Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Cohomology.LieGroups.UnitaryTorusFlags

/-! Column lines identify the compact homogeneous space of the unitary
group modulo its diagonal torus with the space of ordered orthogonal lines.
This transfers the full-dimensional bound to both homogeneous flag models. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open Matrix TauCeti Projectivization LineConfigurations ContinuousMap Postnikov
open scoped InnerProductSpace ComplexConjugate

namespace UnitaryFlags
open TopComb.Geometry.UnitaryFlags

variable {n : ℕ}

/-- The full-dimensional degree-two estimate for the unitary flag quotient. -/
theorem unitary_torus_quotient_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization (QuotientTorus n)) :
    Estimates 2 (n*(n-1)) (Fintype.card V) := by
  cases n with
  | zero => exact estimate_zero K 2 e
  | succ d =>
    have h := orthogonal_partial_flag_vertices K d (d+1) le_rfl (e.trans (quotientOrthogonalLines _).toHomotopyEquiv)
    rwa [show 2*(d+1)-(d+1)-1 = (d+1)-1 by omega] at h

/-- The same estimate in the complex homogeneous model by the upper triangular subgroup. -/
theorem general_linear_flag_quotient_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization
      (GL (Fin n) ℂ ⧸ upperTriangularGroup (Fin n) ℂ)) :
    Estimates 2 (n*(n-1)) (Fintype.card V) :=
  unitary_torus_quotient_vertices K n (e.trans (unitaryTorusQuotientHomeomorph (Fin n)).symm.toHomotopyEquiv)

end UnitaryFlags
end TopologicalFLM.Geometry

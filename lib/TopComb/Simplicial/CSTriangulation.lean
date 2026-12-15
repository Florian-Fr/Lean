module

public import TopComb.BorsukUlam
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

@[expose] public section

/-!
# Centrally symmetric triangulations of spheres

A centrally symmetric triangulation of `Sᵈ`: an abstract simplicial complex with a simplicial map
whose geometric realization corresponds to the antipodal map under a homeomorphism with `Sᵈ`.
-/

noncomputable section

open TopComb.Examples AbstractSimplicialComplex

attribute [local instance] Classical.decEq

namespace TopComb

/-- A triangulation of `Sᵈ` whose simplicial symmetry corresponds to the antipodal map. -/
structure CSTriangulation (d : ℕ) (V : Type*) where
  /-- The abstract simplicial complex. -/
  K : AbstractSimplicialComplex V
  /-- The simplicial involution. -/
  ι : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex
  /-- The homeomorphism of the realization with the sphere. -/
  h : K.Realization ≃ₜ Sphere d
  equivariant : ∀ x, h (ι.realizationMap x) = -h x

/-- A triangulation of a sphere has finitely many vertices. -/
theorem CSTriangulation.finite_vertices {d : ℕ} {V : Type*} (T : CSTriangulation d V) :
    Finite V := by
  let : CompactSpace T.K.Realization := T.h.symm.compactSpace
  exact (compactSpace_realization_iff_finite T.K).mp inferInstance

/-- The homeomorphism carries the involution of the realization to the antipodal map. -/
theorem CSTriangulation.symm_neg {d : ℕ} {V : Type*} (T : CSTriangulation d V) (p : Sphere d) :
    T.h.symm (-p) = T.ι.realizationMap (T.h.symm p) := by
  apply T.h.injective
  simp [T.equivariant]

end TopComb

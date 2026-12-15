module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Realization

/-!
# Monotone face assignments induce continuous maps

Corollary 1.7.4 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003): a monotone
assignment `F ↦ f(F)` of faces of `K₂` to the (nonempty) faces of `K₁` is a simplicial map of the
barycentric subdivisions `sd K₁ → sd K₂` (the order complexes of the face posets), and so induces a
continuous map `‖K₁‖ → ‖K₂‖`, through the canonical homeomorphisms `‖sd K‖ ≅ ‖K‖`. The induced
map sends the barycenter of each face `F` to the barycenter of `f(F)`.

As in the library's complexes, faces are nonempty; so the assignment sends nonempty faces to
nonempty faces.
-/

@[expose] public section

noncomputable section

open TauCeti TauCeti.PreAbstractSimplicialComplex AbstractSimplicialComplex

attribute [local instance] Classical.decEq

namespace TopComb.Simplicial

variable {ι κ : Type*} {K₁ : AbstractSimplicialComplex ι} {K₂ : AbstractSimplicialComplex κ}

/-- A monotone assignment of faces, as a simplicial map of the barycentric subdivisions. -/
def monotoneFaceSimplicialMap
    (f : SetLike.Face K₁.toPreAbstractSimplicialComplex →o
      SetLike.Face K₂.toPreAbstractSimplicialComplex) :
    PreAbstractSimplicialComplex.SimplicialMap
      (barycentricSubdivision K₁.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (barycentricSubdivision K₂.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
  AbstractSimplicialComplex.orderComplexMap f

/-- The continuous map `‖K₁‖ → ‖K₂‖` induced by a monotone assignment of faces: the realization
of the simplicial map `sd K₁ → sd K₂`, read through the homeomorphisms `‖sd Kᵢ‖ ≅ ‖Kᵢ‖`. -/
def monotoneFaceMap
    (f : SetLike.Face K₁.toPreAbstractSimplicialComplex →o
      SetLike.Face K₂.toPreAbstractSimplicialComplex) :
    C(K₁.Realization, K₂.Realization) :=
  (barycentricSubdivisionRealizationHomeomorph K₂ : C(_, _)).comp
    ((monotoneFaceSimplicialMap f).realizationMap.comp
      ((barycentricSubdivisionRealizationHomeomorph K₁).symm : C(_, _)))

theorem monotoneFaceSimplicialMap_apply
    (f : SetLike.Face K₁.toPreAbstractSimplicialComplex →o
      SetLike.Face K₂.toPreAbstractSimplicialComplex) (F) :
    monotoneFaceSimplicialMap f F = f F :=
  AbstractSimplicialComplex.orderComplexMap_apply f F

/-- The induced map sends the barycenter of each face `F` to the barycenter of `f(F)`. -/
theorem monotoneFaceMap_faceBarycenter
    (f : SetLike.Face K₁.toPreAbstractSimplicialComplex →o
      SetLike.Face K₂.toPreAbstractSimplicialComplex)
    (F : SetLike.Face K₁.toPreAbstractSimplicialComplex) :
    (monotoneFaceMap f ((barycentricSubdivisionRealizationHomeomorph K₁)
        (vertex _ F)) : κ →₀ ℝ) = faceBarycenter K₂ (f F) := by
  change ((barycentricSubdivisionRealizationHomeomorph K₂)
    ((monotoneFaceSimplicialMap f).realizationMap
      ((barycentricSubdivisionRealizationHomeomorph K₁).symm
        ((barycentricSubdivisionRealizationHomeomorph K₁) (vertex _ F)))) : κ →₀ ℝ) = _
  rw [Homeomorph.symm_apply_apply,
    _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex,
    monotoneFaceSimplicialMap_apply, barycentricSubdivisionRealizationHomeomorph_apply]
  exact barycentricSubdivisionRealizationMap_vertex K₂ (f F)

end TopComb.Simplicial

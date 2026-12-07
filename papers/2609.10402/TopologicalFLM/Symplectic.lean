module

public import TopologicalFLM.GeometricPowers
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open scoped Manifold ContDiff
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin (2*m))
/-- Classical nonvanishing of the symplectic volume class on closed manifolds,
via de Rham's theorem and integration. -/
def VolumeInput := ∀ (m : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (Eu m) X] [IsManifold 𝓘(ℝ,Eu m) ∞ X] (form : SmoothTwoForm 𝓘(ℝ,Eu m) X),
  form.IsSymplectic → HasPower X ℝ 2 m

theorem symplectic (vol : VolumeInput) (m : ℕ) [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (Eu m) X] [IsManifold 𝓘(ℝ,Eu m) ∞ X]
    (form : SmoothTwoForm 𝓘(ℝ,Eu m) X) (hform : form.IsSymplectic) (e : HomotopyEquiv K.Realization X) :
    Estimates 2 (2*m) (Fintype.card V) := cohomologically_symplectic K m e (vol m X form hform)
end TopologicalFLM.Geometry

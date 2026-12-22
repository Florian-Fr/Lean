module

public import TopComb.EquivariantHomotopy.TorusFinite

/-!
# Chapter II, Section 5. Real representations of a torus

Proposition (5.16), p. 137, for compact connected abelian groups. The argument
uses the finite collection of kernels of the complex weights. Matching their
multiplicities matches the real characters.
-/

@[expose] public section

namespace TomDieck

open TopComb TauCeti

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [ConnectedSpace T]

/-- **Proposition II(5.16)** (p. 137). Two real representations of a torus
with the same dimensions of fixed subspaces are isomorphic. -/
theorem proposition_II_5_16 {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (π : ContRepresentation ℝ T V) (ρ : ContRepresentation ℝ T W)
    (hπ : Continuous π) (hρ : Continuous ρ)
    (hd : ∀ H : Subgroup T, IsClosed (H : Set T) →
      Module.finrank ℝ (π.restrict H.subtype).invariants =
      Module.finrank ℝ (ρ.restrict H.subtype).invariants) :
    ∃ e : V ≃L[ℝ] W, ∀ (g : T) (v : V), e (π g v) = ρ g (e v) :=
  TorusWeights.equiv_of_fixedDim π ρ hπ hρ (fun χ => hd _ χ.isClosed_ker)

/-- **II(5.16)** in the category of finite-dimensional continuous real representations. -/
theorem proposition_II_5_16_iso {V W : ContFDRep ℝ T}
    (hd : ∀ H : Subgroup T, IsClosed (H : Set T) →
      ContinuousDimensions.rank V H = ContinuousDimensions.rank W H) :
    Nonempty (CategoryTheory.Iso V W) :=
  ContinuousDimensions.iso_of_rank hd

omit [IsTopologicalGroup T] in
/-- **II(5.16)**. For a torus it is sufficient to test the finite subgroups. -/
theorem proposition_II_5_16_finite (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    {V W : ContFDRep ℝ T} (hd : ∀ H : Subgroup T, Finite H →
      ContinuousDimensions.rank V H = ContinuousDimensions.rank W H) :
    Nonempty (CategoryTheory.Iso V W) :=
  ContinuousDimensions.iso_of_finite hT hd

end TomDieck

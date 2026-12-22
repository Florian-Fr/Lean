module

public import TopComb.EquivariantHomotopy.TorusSpheres
public import TopComb.EquivariantHomotopy.ContinuousDimensions

/-!
# Chapter III, Section 5. The linear case for tori

The dimension invariant separates elements of RO(T). For linear spheres,
a T-homotopy equivalence gives an equivariant homeomorphism. These are
consequences of the isomorphism statements of III(5.15)–(5.16) that use
only the linear objects.
-/

@[expose] public section

namespace TomDieck

open TopComb

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [ConnectedSpace T]

/-- **III(5.16)** (p. 217), injectivity of the dimension function on RO(T). -/
theorem theorem_III_5_16_dim :
    Function.Injective (ContinuousDimensions.dim T) :=
  ContinuousDimensions.dim_injective

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MulAction T V] [MulAction T W] [ContinuousSMul T V] [ContinuousSMul T W]
  (h : IsLinearIsometricAction T V) (k : IsLinearIsometricAction T W)
  (ha : ∀ (g : T) (u v : V), g • (u + v) = g • u + g • v)
  (ka : ∀ (g : T) (u v : W), g • (u + v) = g • u + g • v)

include ha ka in
/-- **III(5.16)**, linear spheres. If the two unit spheres are T-homotopy
equivalent, there is an isomorphism of the representations inducing an
equivariant homeomorphism by normalization. -/
theorem theorem_III_5_16_linear (f : GMap T h.sphere k.sphere) (g : GMap T k.sphere h.sphere)
    (hX : IsGHomotopic T (g.1.comp f.1) (ContinuousMap.id h.sphere))
    (hY : IsGHomotopic T (f.1.comp g.1) (ContinuousMap.id k.sphere)) :
    ∃ e : V ≃L[ℝ] W, (∀ (a : T) v, e (a • v) = a • e v) ∧
      ∀ (a : T) x, LinearSphere.radialHomeomorph h k e (a • x) =
        a • LinearSphere.radialHomeomorph h k e x :=
  LinearSphere.rigidity h k ha ka f g hX hY

end TomDieck

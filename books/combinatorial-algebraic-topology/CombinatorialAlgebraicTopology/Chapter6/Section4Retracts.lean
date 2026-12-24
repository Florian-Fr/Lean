module

public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.Topology.Homotopy.MappingCylinder

/-!
# Chapter 6, Section 4: retracts and deformation retracts

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 6.4, pp. 93–94: Definition 6.12 and
Proposition 6.15.

The inclusion of a subspace `A` of `X` is `ContinuousMap.subtypeVal A`, and homotopies have the time
as first coordinate.
-/

@[expose] public section

open Set Topology TauCeti
open scoped unitInterval ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- **Definition 6.12** (p. 93), retraction: a continuous map `f : X → A` is a retraction if its
restriction to `A` is the identity. Then `A` is a retract of `X`. -/
def IsRetraction (f : C(X, A)) : Prop :=
  f.comp (ContinuousMap.subtypeVal A) = ContinuousMap.id A

/-- **Definition 6.12** (p. 93), deformation retraction: a continuous map `f : X → A` is a
deformation retraction if it is a retraction and its composite with the inclusion of `A` is
homotopic to the identity of `X`. Then `A` is a deformation retract of `X`. -/
def IsDeformationRetraction (f : C(X, A)) : Prop :=
  IsRetraction f ∧ ((ContinuousMap.subtypeVal A).comp f).Homotopic (ContinuousMap.id X)

/-- **Definition 6.12** (p. 93), strong deformation retraction: a continuous map `f : X → A` is a
strong deformation retraction if there is a homotopy `F` between its composite with the inclusion of
`A` and the identity of `X` that is constant on `A`. Then `A` is a strong deformation retract of
`X`. -/
def IsStrongDeformationRetraction (f : C(X, A)) : Prop :=
  ((ContinuousMap.subtypeVal A).comp f).HomotopicRel (ContinuousMap.id X) A

/-- **Definition 6.12** (p. 93), the conditions in terms of points: `f` is a retraction if and only
if `f(a) = a` for all `a ∈ A`, and `f` is a strong deformation retraction if and only if there is a
continuous map `F : X × I → X` with `F(x, 0) = f(x)`, `F(x, 1) = x` and `F(a, t) = a` for all
`t ∈ I` and `a ∈ A`. A strong deformation retraction is a deformation retraction, and a deformation
retraction and the inclusion are homotopy equivalences that are inverse to each other. -/
theorem definition_6_12 (f : C(X, A)) :
    (IsRetraction f ↔ ∀ a : A, f a = a) ∧
    (IsStrongDeformationRetraction f ↔ ∃ F : C(X × I, X), (∀ x, F (x, 0) = f x) ∧
      (∀ x, F (x, 1) = x) ∧ ∀ a ∈ A, ∀ t, F (a, t) = a) ∧
    (IsStrongDeformationRetraction f → IsDeformationRetraction f) ∧
    (IsDeformationRetraction f →
      ∃ e : X ≃ₕ A, e.toFun = f ∧ e.invFun = ContinuousMap.subtypeVal A) := by
  have h₁ : IsRetraction f ↔ ∀ a : A, f a = a := DFunLike.ext_iff
  refine ⟨h₁, ⟨fun ⟨F⟩ => ?_, fun ⟨F, h₀, h₁, h₂⟩ => ?_⟩,
    fun ⟨F⟩ => ⟨h₁.2 fun a => ?_, ⟨F.toHomotopy⟩⟩,
    fun ⟨h, h'⟩ => ⟨⟨f, ContinuousMap.subtypeVal A, h', ?_⟩, rfl, rfl⟩⟩
  · exact ⟨F.toContinuousMap.comp ContinuousMap.prodSwap, F.apply_zero, F.apply_one,
      fun a ha t => (F.eq_snd t ha)⟩
  · exact ⟨⟨⟨F.comp ContinuousMap.prodSwap, h₀, h₁⟩, fun t a ha =>
      (h₂ a ha t).trans ((h₂ a ha 0).symm.trans (h₀ a))⟩⟩
  · exact Subtype.ext (F.fst_eq_snd a.2)
  · rw [show f.comp (ContinuousMap.subtypeVal A) = ContinuousMap.id A from h]

/-- **Proposition 6.15** (p. 94): for a continuous map `f : X → Y` the subspace `Y` of the mapping
cylinder `M(f)` is a strong deformation retract of `M(f)`. The retraction is the map `g` with
`g(x, p) = f(x)` and `g(y) = y`. -/
theorem proposition_6_15 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ∃ g : C(MappingCylinder f, range (MappingCylinder.mkBase f)),
      IsStrongDeformationRetraction g ∧
      (∀ p, (g (MappingCylinder.mkCyl f p) : MappingCylinder f) =
        MappingCylinder.mkBase f (f p.2)) ∧
      ∀ y, (g (MappingCylinder.mkBase f y) : MappingCylinder f) = MappingCylinder.mkBase f y :=
  ⟨⟨fun m => ⟨MappingCylinder.mkBase f (MappingCylinder.proj f m), mem_range_self _⟩, by fun_prop⟩,
    ⟨(MappingCylinder.deformation f).symm⟩,
    fun p => congrArg _ (MappingCylinder.proj_mkCyl p),
    fun y => congrArg _ (MappingCylinder.proj_mkBase y)⟩

end CombinatorialAlgebraicTopology

module

public import TopComb.TransformationGroups.Lashof
public import TopComb.CompactLie.LieBridge
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Descent of principal bundles from the Borel construction -/

@[expose] public section

noncomputable section

open scoped Manifold

namespace TopComb.Lashof

open AbelianBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Descent on a G-CW complex, with the contracted product on both sides.
The forward homomorphism is the geometric Borel construction. -/
theorem existsUnique_descent_of_complex {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (K : GCWComplex G (Set.univ : Set X)) :
    ∃! d : Classes Unit (Borel G X) A →* Classes G X A,
      Function.LeftInverse d (alpha G X A) ∧ Function.RightInverse d (alpha G X A) := by
  let e := MulEquiv.ofBijective _ (alpha_bijective_of_complex hA K)
  refine ⟨e.symm.toMonoidHom, ⟨e.symm_apply_apply, e.apply_symm_apply⟩, ?_⟩
  intro d hd
  apply MonoidHom.ext
  intro b
  have h := hd.1 (e.symm b)
  rw [show alpha G X A (e.symm b) = b from e.apply_symm_apply b] at h
  exact h

/-- The circle-bundle comparison on a paracompact Hausdorff base. -/
def circleDescent (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [ParacompactSpace X] [T2Space X] :
    Classes Unit (Borel G X) Circle ≃* Classes G X Circle :=
  (allEquiv G X (isFiniteDimRealLieGroup_of_lieGroup (𝓡 1) Circle)).symm

/-- Descent undoes change of base in both directions. -/
theorem circleDescent_inverse [ParacompactSpace X] [T2Space X] :
    Function.LeftInverse (circleDescent G X) (alpha G X Circle) ∧
      Function.RightInverse (circleDescent G X) (alpha G X Circle) :=
  ⟨(circleDescent G X).apply_symm_apply, (circleDescent G X).symm_apply_apply⟩

/-- The inverse comparison for principal circle bundles commutes with pullback. -/
theorem circleDescent_natural [ParacompactSpace X] [T2Space X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [ParacompactSpace Y] [T2Space Y] (f : EquivariantMap G X Y)
    (b : Classes Unit (Borel G Y) Circle) :
    circleDescent G X (pullOrdinary Circle (BorelComparison.map f) b) =
      pull Circle f (circleDescent G Y b) :=
  inverse_natural (isFiniteDimRealLieGroup_of_lieGroup (𝓡 1) Circle) f b

end TopComb.Lashof

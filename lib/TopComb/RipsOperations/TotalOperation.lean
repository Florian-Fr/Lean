module

public import TopComb.RipsOperations.TotalKunneth
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# Total operations with identity component in degree zero

In §3.5.3 of arXiv:2503.17130 the total Steenrod operation has identity
degree-zero part. Higher components raise degree. This alone makes the
operation a natural isomorphism onto its image, so the comparison of images
can use the ordinary Künneth isomorphism transported along these isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TopComb.OperationStability
open scoped TensorProduct DirectSum Classical

universe u

namespace TopComb.RipsOperations

/-- A linear total operation on unreduced cohomology, with zeroth component
the identity and all other components of positive degree. -/
structure TotalOperation (k : Type u) [Field k] where
  /-- The operation on the total cohomology of each space. -/
  app : ∀ X : TopCat.{u}, All k X →ₗ[k] All k X
  natural : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (a : All k Y),
    pullAll k f (app Y a) = app X (pullAll k f a)
  component : ∀ (X : TopCat.{u}) (i : ℕ) (a : H k i X) (n : ℕ), n ≤ i →
    app X (DirectSum.lof k _ _ i a) n = DirectSum.lof k _ (fun j => H k j X) i a n

namespace TotalOperation

variable {k : Type u} [Field k] (P : TotalOperation k)
  {X Y : TopCat.{u}}

theorem leading (a : All k X) (n : ℕ) (ha : ∀ i < n, a i = 0) : P.app X a n = a n := by
  let c := DirectSum.component k ℕ (fun j => H k j X) n
  change c (P.app X a) = c a
  conv_lhs => rw [← DirectSum.sum_support_of a]
  conv_rhs => rw [← DirectSum.sum_support_of a]
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact P.component X i (a i) n (le_of_not_gt fun h =>
    (DFinsupp.mem_support_iff.mp hi) (ha i h))

theorem ker_eq_bot (X : TopCat.{u}) : LinearMap.ker (P.app X) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  apply DirectSum.ext_component k
  intro n
  change a n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih => rw [← P.leading a n ih, ha]; rfl

theorem injective (X : TopCat.{u}) : Function.Injective (P.app X) :=
  LinearMap.ker_eq_bot.mp (P.ker_eq_bot X)

/-- The isomorphism to the image of a total operation. -/
def toImage (X : TopCat.{u}) : All k X ≃ₗ[k] LinearMap.range (P.app X) :=
  LinearEquiv.ofInjective _ (P.injective X)

/-- The restriction of pullback to images. -/
def imageMap (f : X ⟶ Y) :
    LinearMap.range (P.app Y) →ₗ[k] LinearMap.range (P.app X) :=
  (pullAll k f).restrict (by
    rintro _ ⟨a, rfl⟩
    exact ⟨pullAll k f a, (P.natural f a).symm⟩)

theorem imageMap_toImage (f : X ⟶ Y) (a : All k Y) :
    P.imageMap f (P.toImage Y a) = P.toImage X (pullAll k f a) :=
  Subtype.ext (P.natural f a)

theorem fromImage_imageMap (f : X ⟶ Y) (a : LinearMap.range (P.app Y)) :
    (P.toImage X).symm (P.imageMap f a) = pullAll k f ((P.toImage Y).symm a) := by
  rw [LinearEquiv.symm_apply_eq, ← imageMap_toImage, LinearEquiv.apply_symm_apply]

/-- The restriction of pullback to kernels. -/
def kernelMap (f : X ⟶ Y) : LinearMap.ker (P.app Y) →ₗ[k] LinearMap.ker (P.app X) :=
  (pullAll k f).restrict (by
    intro a h
    rw [LinearMap.mem_ker] at h ⊢
    rw [← P.natural, h, map_zero])

theorem kernel_subsingleton (X : TopCat.{u}) : Subsingleton (LinearMap.ker (P.app X)) := by
  rw [P.ker_eq_bot]
  infer_instance

theorem tensor_kernel_subsingleton (X Y : TopCat.{u}) :
    Subsingleton (LinearMap.ker (P.app X) ⊗[k] LinearMap.ker (P.app Y)) := by
  have := P.kernel_subsingleton X
  apply subsingleton_of_forall_eq 0
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, zero_add]

end TotalOperation

theorem finiteType_rips (k : Type u) [Field k] (X : Type u) [MetricSpace X] [Finite X]
    (r : ℝ) : FiniteType k ((openRips X).obj r) := by
  intro n
  exact TauCeti.finite_singularHomology_of_finiteCWType
    (TopComb.Persistence.onVertices (strictRips X r)).Realization (ModuleCat.of k k) n

end TopComb.RipsOperations

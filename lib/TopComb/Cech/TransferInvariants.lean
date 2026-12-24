module

public import TopComb.Cech.Transfer

/-!
# The transfer on invariant relative Čech classes

For arbitrary coefficients the kernel and cokernel of pullback to invariants
are killed by the group order. If this order is a unit, the inverse is given
explicitly as the normalized transfer.
-/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace TopComb.Cech

universe u v

variable {G : Type*} [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X} {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) (hA : ∀ g : G, g • A ⊆ A)

/-- Pullback with its codomain restricted to invariant classes. -/
def invariantPullback :=
  (quotientProjCohomologyMap G A M n).hom.codRestrict
    (cohomologyRep M n hA).invariants (quotientProjCohomologyMap_mem_invariants M n hA)

/-- The transfer restricted to the invariant classes. -/
def invariantTransfer :=
  (transferCohomology M n hA).hom ∘ₗ (cohomologyRep M n hA).invariants.subtype

/-- Arbitrary coefficients, including primes dividing the order of the group. -/
theorem card_smul_ker_invariantPullback (x : LinearMap.ker (invariantPullback M n hA)) :
    Fintype.card G • x = 0 := by
  apply Subtype.ext
  change Fintype.card G • x.val = 0
  rw [← Nat.cast_smul_eq_nsmul R, ← transferCohomology_quotientProjCohomologyMap M n hA]
  have hx := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  change (quotientProjCohomologyMap G A M n).hom x.val = 0 at hx
  rw [hx, map_zero]

/-- The transfer of an invariant class witnesses that its multiple by the
group order is pulled back. This kills the full cokernel. -/
theorem card_smul_coker_invariantPullback
    (x : (cohomologyRep M n hA).invariants ⧸ LinearMap.range (invariantPullback M n hA)) :
    Fintype.card G • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨invariantTransfer M n hA x, Subtype.ext ?_⟩
    exact (quotientProjCohomologyMap_transferCohomology_of_mem_invariants M n hA x.property).trans
      (Nat.cast_smul_eq_nsmul R _ _)

/-- With invertible group order, the inverse to pullback is transfer divided by
that order. The statement works over a commutative ring. -/
def invariantPullbackEquiv (hG : IsUnit (Fintype.card G : R)) :
    cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' A) M n ≃ₗ[R] (cohomologyRep M n hA).invariants :=
  { invariantPullback M n hA with
    invFun := fun x => (↑hG.unit⁻¹ : R) • invariantTransfer M n hA x
    left_inv := fun x => by
      have ht : invariantTransfer M n hA (invariantPullback M n hA x) =
          (Fintype.card G : R) • x := transferCohomology_quotientProjCohomologyMap M n hA x
      change (↑hG.unit⁻¹ : R) • invariantTransfer M n hA (invariantPullback M n hA x) = x
      rw [ht, smul_smul, hG.val_inv_mul, one_smul]
    right_inv := fun x => by
      have hp : invariantPullback M n hA (invariantTransfer M n hA x) =
          (Fintype.card G : R) • x := Subtype.ext
        (quotientProjCohomologyMap_transferCohomology_of_mem_invariants M n hA x.property)
      change invariantPullback M n hA ((↑hG.unit⁻¹ : R) • invariantTransfer M n hA x) = x
      rw [map_smul, hp, smul_smul, hG.val_inv_mul, one_smul] }

/-- Formula on invariant representatives. -/
theorem invariantPullbackEquiv_symm_apply (hG : IsUnit (Fintype.card G : R))
    (x : (cohomologyRep M n hA).invariants) :
    (invariantPullbackEquiv M n hA hG).symm x =
      (↑hG.unit⁻¹ : R) • (transferCohomology M n hA).hom x.val := rfl

end TopComb.Cech

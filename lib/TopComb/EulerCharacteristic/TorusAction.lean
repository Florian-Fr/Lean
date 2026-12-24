module

public import TopComb.EulerCharacteristic.FiniteCover
public import TopComb.Cech.FloydTorus
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Euler characteristics and torus actions

The circle acts with finitely many isotropy groups on a paracompact Hausdorff finitistic space `X`
with finitistic orbit space, and `A ⊆ X` is closed and invariant. If `(X, A)` is of finite type,
then `χ(X, A) = χ(X^T, A^T)` (`Cech.eulerChar_fixedPoints_circle`). For a prime `p` that does not
divide the orders of the finite isotropy groups, the fixed set of the subgroup of order `p` is
`X^T`, and Floyd's congruence gives `χ(X^T, A^T) ≡ χ(X, A) (mod p)`; this holds for all large `p`.

* `Cech.eulerChar_eq_zero_of_circle`: if no point outside `A` is fixed by the circle, for example
  if the action is free outside `A`, then `χ(X, A) = 0`.
* `Cech.eulerChar_fixedPoints_torus`: `χ(X, A) = χ(X^{Tᵏ}, A^{Tᵏ})` for the actions of the torus
  `Tᵏ` with finitely many isotropy groups on compact Hausdorff spaces.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb.Cech

/-- **The circle has elements of every finite order.** -/
theorem exists_orderOf_eq_circle {n : ℕ} (hn : n ≠ 0) : ∃ z : Circle, orderOf z = n := by
  refine ⟨Circle.exp (2 * Real.pi / n), ?_⟩
  have he : ((Circle.exp (2 * Real.pi / n) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / n) := by
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [← orderOf_injective Circle.coeHom Circle.coe_injective]
  exact (congrArg orderOf he).trans (Complex.isPrimitiveRoot_exp n hn).eq_orderOf.symm

section Circle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (hX : Finitistic X) (hB : Finitistic (orbitRel.Quotient Circle X))
  (hfin : (range fun x : X => stabilizer Circle x).Finite) {A : Set X} (hAc : IsClosed A)
  (hA : ∀ g : Circle, g • A ⊆ A)

include hX hB hfin hAc hA in
/-- **The Euler characteristic of the fixed point set of a circle action**: if the circle acts with
finitely many isotropy groups and `(X, A)` is of finite type, then so is `(X^T, A^T)`, and
`χ(X^T, A^T) = χ(X, A)`. -/
theorem eulerChar_fixedPoints_circle (h : CohomologyFG X A intCoeff.{u}) :
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) intCoeff.{u} ∧
      eulerChar (fixedPoints Circle X) (Subtype.val ⁻¹' A) = eulerChar X A := by
  have h' := (cohomologyFG_fixed_orbit_of_intCohomologyFG hA hAc hB hfin hX h).1
  refine ⟨h', sub_eq_zero.1 ?_⟩
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  refine eq_zero_of_forall_prime_dvd (n := N) fun p hp hNp => ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := exists_orderOf_eq_circle hp.ne_zero
  have hcard : Nat.card (Subgroup.zpowers z) = p := (Nat.card_zpowers z).trans hz
  have : Finite (Subgroup.zpowers z) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  -- the subgroup of order `p` has the fixed points of the circle
  have hfix : fixedPoints (Subgroup.zpowers z) X = fixedPoints Circle X := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx g => hx g
    by_contra hne
    have hst : stabilizer Circle x ≠ ⊤ := fun htop => hne fun g =>
      mem_stabilizer_iff.1 (htop ▸ Subgroup.mem_top g)
    have hz' : z ^ N = 1 := mem_circleRoots.1
      (hH x hst (mem_stabilizer_iff.2 (hx ⟨z, Subgroup.mem_zpowers z⟩)))
    have := Nat.le_of_dvd hN (hz ▸ orderOf_dvd_of_pow_eq_one hz')
    omega
  have key := floyd_euler_modEq (G := Subgroup.zpowers z) (g := ⟨z, Subgroup.mem_zpowers z⟩)
    (A := A) (fun g => hA g) (Smith.fieldCoeff.{0, u} (ZMod p)) hAc hcard (fun g => by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 g.2
      exact Subgroup.mem_zpowers_iff.2 ⟨i, Subtype.ext hi⟩) hX
    (tsum_rankENat_lt_top_of_gradedFG (gradedFG_cohomology_mod p h))
  rw [eulerChar_eq_mod p h, eulerChar_eq_mod p h', ← gradedEulerChar_cohomology_homeomorph
    (Smith.fieldCoeff.{0, u} (ZMod p)) (Homeomorph.setCongr hfix)
    (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' A) rfl] at *
  exact Int.modEq_iff_dvd.1 key.symm

include hX hB hfin hAc hA in
/-- **Circle actions without fixed points**: if the circle acts with finitely many isotropy groups
and without fixed points outside `A`, and `(X, A)` is of finite type, then `χ(X, A) = 0`. In
particular this holds for actions that are free outside `A`. -/
theorem eulerChar_eq_zero_of_circle (h : CohomologyFG X A intCoeff.{u})
    (hno : fixedPoints Circle X ⊆ A) : eulerChar X A = 0 := by
  rw [← (eulerChar_fixedPoints_circle hX hB hfin hAc hA h).2,
    show (Subtype.val ⁻¹' A : Set (fixedPoints Circle X)) = univ from
      eq_univ_of_forall fun x => hno x.2, eulerChar_univ]

end Circle

section Torus

variable {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
  (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) {A : Set X}
  (hAc : IsClosed A) (hA : ∀ g : Fin k → Circle, g • A ⊆ A)

include hfin hAc hA in
/-- **The Euler characteristic of the fixed point set of a torus action**: if the torus `Tᵏ` acts
with finitely many isotropy groups on a compact Hausdorff space `X` and `(X, A)` is of finite type,
then so is `(X^{Tᵏ}, A^{Tᵏ})`, and `χ(X^{Tᵏ}, A^{Tᵏ}) = χ(X, A)`. -/
theorem eulerChar_fixedPoints_torus (h : CohomologyFG X A intCoeff.{u}) :
    CohomologyFG (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) intCoeff.{u} ∧
      eulerChar (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) = eulerChar X A := by
  refine torus_fixed_induction_of_torusFinitistic
    (fun Y _ B => CohomologyFG Y B intCoeff.{u} ∧ eulerChar Y B = eulerChar X A)
    (fun Y Z _ _ e B hY => ⟨(cohomologyFG_iff_of_homeomorph e rfl).1 hY.1,
      (eulerChar_eq_of_homeomorph e rfl).symm.trans hY.2⟩)
    (fun Y _ _ _ _ _ hY hB hYfin B hBc hB' hP => ?_) (fun S _ _ => finitistic_of_compactSpace)
    hfin hAc hA ⟨h, rfl⟩
  obtain ⟨h₁, h₂⟩ := eulerChar_fixedPoints_circle hY hB hYfin hBc hB' hP.1
  exact ⟨h₁, h₂.trans hP.2⟩

end Torus

end TopComb.Cech

module

public import TopComb.Cech.QuotientVanishing

/-!
# Chapter III, Section 7: vanishing of the Čech cohomology of orbit spaces

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.7.13 (p. 146). `G` is a
finite group acting on a paracompact Hausdorff space `X` (`ParacompactSpace X`, `T2Space X`) by
homeomorphisms (`ContinuousConstSMul G X`), and `A ⊆ X` is closed and invariant
(`∀ g : G, g • A ⊆ A`). For a subgroup `P` of `G`, `(X^P, A^P)` is the subspace
`MulAction.fixedPoints P X` with `Subtype.val ⁻¹' A`; `(X*, A*)` is the orbit space
`MulAction.orbitRel.Quotient G X` with the image of `A`. `Ȟⁱ(Y, B; M)` is the Čech cohomology
`TopComb.Cech.cohomology PUnit.{1} Y B M i`, with coefficients `ℤ_p` the field `ZMod p`
(`TopComb.Smith.fieldCoeff.{0, u} (ZMod p)`) and `ℤ` the integers (`TopComb.Cech.intCoeff`);
`Ȟⁱ = 0` is stated as `Subsingleton`. The `p`-subgroups of `G` are the subgroups `P` with
`IsPGroup p P`, `P = {e}` included.

* Theorem III.7.13: `theorem_III_7_13`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb
open scoped Pointwise

namespace CompactTransformationGroups

universe u

/-- **Theorem III.7.13** (p. 146). Let `X` be a paracompact Hausdorff space on which the finite
group `G` acts and let `A ⊆ X` be closed and invariant. Assume that for a given prime `p`,
`Ȟⁱ(X^P, A^P; ℤ_p) = 0` for all `i ≤ n` and all `p`-subgroups `P` of `G` (including `P = {e}`).
Then `Ȟⁱ(X*, A*; ℤ_p) = 0` for `i ≤ n`. Moreover, if this holds for all primes `p` and also
`Ȟⁱ(X, A; ℤ) = 0` for `i ≤ n`, then `Ȟⁱ(X*, A*; ℤ) = 0` for `i ≤ n`. -/
theorem theorem_III_7_13 {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) (n : ℕ) :
    (∀ p : ℕ, p.Prime →
      (∀ P : Subgroup G, IsPGroup p P → ∀ i ≤ n, Subsingleton
        (Cech.cohomology PUnit.{1} ↥(fixedPoints P X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      ∀ i ≤ n, Subsingleton (Cech.cohomology PUnit.{1} (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' A) (Smith.fieldCoeff.{0, u} (ZMod p)) i)) ∧
    ((∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P → ∀ i ≤ n, Subsingleton
        (Cech.cohomology PUnit.{1} ↥(fixedPoints P X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      (∀ i ≤ n, Subsingleton (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} i)) →
      ∀ i ≤ n, Subsingleton (Cech.cohomology PUnit.{1} (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' A) Cech.intCoeff.{u} i)) :=
  ⟨fun p hp hyp => haveI : Fact p.Prime := ⟨hp⟩
      Cech.subsingleton_quotient_cohomology_of_pSubgroups hAc hA p _ hyp,
    fun hyp hint => Cech.subsingleton_quotient_cohomology_int_of_pSubgroups hAc hA hyp hint⟩

end CompactTransformationGroups

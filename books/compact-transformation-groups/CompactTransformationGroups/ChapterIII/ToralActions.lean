module

public import TopComb.Cech.ToralSpheres

/-!
# Chapter III, Section 10: toral actions on Čech cohomology spheres and disks

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.1 and Theorems III.10.2
and III.10.3 (p. 159), in Čech cohomology. The circle group `T` is `Circle` and the torus `Tᵏ` is
`Fin k → Circle`. `Tᵏ` acts continuously on `X` (`ContinuousSMul (Fin k → Circle) X`); a
paracompact space is a paracompact Hausdorff space (`ParacompactSpace X`, `T2Space X`), and
"finitistic" is `TopComb.Cech.Finitistic X`. Since `Tᵏ` is commutative, orbit types and isotropy
groups agree, and "only finitely many orbit types" is
`(Set.range fun x => MulAction.stabilizer (Fin k → Circle) x).Finite`.

An integral Čech cohomology `n`-sphere is `TopComb.Cech.IsIntCohomologySphere X n`: `Ȟⁱ(X; ℤ)`
(coefficients `TopComb.Cech.intCoeff`) is free of rank `1` for `i = 0` and `i = n`, of rank `2`
in degree `0` for `n = 0`, and zero otherwise. An integral Čech cohomology `n`-disk is
`TopComb.Cech.IsIntCohomologyDisk X A n`: `Ȟⁱ(X, A; ℤ)` is free of rank `1` for `i = n` and zero
otherwise. "`Ȟ*(X^G; ℤ)` has finite type" means that every `Ȟⁱ(X^G; ℤ)` is a finitely generated
`ℤ`-module. The fixed point set `X^G` is the subspace `MulAction.fixedPoints G X` and `A^G` its
subset `Subtype.val ⁻¹' A`; `A` is closed and invariant. The sphere of dimension `r = −1` is the
empty set: that case is `IsEmpty (fixedPoints G X)`, and "`n − r` is even" reads "`n` is odd"
there.

* Lemma III.10.1: `lemma_III_10_1`.
* Theorem III.10.2: `theorem_III_10_2`.
* Theorem III.10.3: `theorem_III_10_3`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u

/-- **Lemma III.10.1** (p. 159). Let `p` be a prime. Then the set of elements of `Tᵏ` of order a
power of `p` is dense in `Tᵏ`. -/
theorem lemma_III_10_1 (k : ℕ) {p : ℕ} (hp : p.Prime) :
    Dense {g : Fin k → Circle | ∃ m : ℕ, orderOf g = p ^ m} :=
  dense_torus_orderOf_eq_prime_pow k hp

/-- **Theorem III.10.2** (p. 159). Let `G = Tᵏ` act on a finitistic integral Čech cohomology
`n`-sphere `X`. Assume that `Ȟ*(X^G; ℤ)` has finite type and that there are only a finite number
of orbit types. Then `X^G` is an integral Čech cohomology `r`-sphere for some `−1 ≤ r ≤ n` and
`n − r` is even. -/
theorem theorem_III_10_2 {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
    (hX : Finitistic X) {n : ℕ} (hS : IsIntCohomologySphere X n)
    (hfg : ∀ i, Module.Finite ℤ
      (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X) ∅ intCoeff.{u} i))
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ Odd n) ∨
      ∃ r ≤ n, IsIntCohomologySphere (fixedPoints (Fin k → Circle) X) r ∧ Even (n - r) :=
  torus_fixed_isIntCohomologySphere hX hfin hS hfg

/-- **Theorem III.10.3** (p. 159). Let `G = Tᵏ` act on a finitistic integral Čech cohomology
`n`-disk `(X, A)`, where `A` is closed in `X` (and invariant). Assume that `Ȟ*(X^G, A^G; ℤ)` has
finite type and that there are only finitely many orbit types. Then `(X^G, A^G)` is an integral
Čech cohomology `r`-disk for some `0 ≤ r ≤ n`, and `n − r` is even. -/
theorem theorem_III_10_3 {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
    (hX : Finitistic X) {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : Fin k → Circle, g • A ⊆ A) {n : ℕ} (hD : IsIntCohomologyDisk X A n)
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X)
      (Subtype.val ⁻¹' A) intCoeff.{u} i))
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    ∃ r ≤ n, IsIntCohomologyDisk (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) :=
  torus_fixed_isIntCohomologyDisk hX hfin hAc hA hD hfg

end CompactTransformationGroups

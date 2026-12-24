module

public import TopComb.Cech.InvolutionParity.LocalizedCoefficients

/-!
# Section III.4: Exercise (4.45).7

T. tom Dieck, *Transformation Groups*, pp. 209–210, Exercise 7 of (4.45), on involutions on
`𝔽₂`-cohomology disks. The parity statement complements Theorem (4.22), which gives no parity for
the prime `2`; it is used in (5.1)(iii) and in Chapter II, Section 10.

**Setting.** As for (4.22) the spaces are paracompact Hausdorff and finitistic and the cohomology is
Čech cohomology. `G` is a group of order two, `A ⊆ X` is closed and invariant. The hypothesis that
the homology of `(X, A)` is finitely generated is replaced by the corresponding properties of the
cohomology: the groups `Ȟⁱ(X, A; ℤ)` are finitely generated and zero for large `i`
(`TopComb.Cech.CohomologyFG`), and, for the statement on the coefficients `ℤ_(2)`, the groups
`Ȟⁱ(X, A; ℤ_(2))` are finitely generated over `ℤ_(2)`.

The proof of the parity statement compares Euler characteristics instead of using the spectral
sequence of the exercise: `(−1)ⁿ + (−1)ʳ = 2 (−1)ⁿ k`, where `k` is the rank of the group of the
invariants of `Ȟⁿ(X, A; ℤ)`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open MulAction TopComb TopComb.Cech Set
open scoped Pointwise

universe u

variable {G : Type*} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)

omit [T2Space X] [ParacompactSpace X] in
/-- **Exercise III(4.45).7, first part** (pp. 209–210). Let `(X, A)` be an `𝔽₂`-cohomology `n`-disk.
Then `G` acts trivially on `H*(X, A; ℤ_(2))` if and only if `G` acts trivially on `Hⁿ(X, A; ℤ)`
modulo torsion. This holds for every group `G`. -/
theorem exercise_III_4_45_7_trivial {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
    (h : CohomologyFG X A intCoeff.{u})
    (hR : ∀ i, Module.Finite (LocalizedInt 2)
      (cohomology PUnit.{1} X A (localizedCoeff.{u} 2) i))
    {n : ℕ} (hD : IsModCohomologyDisk 2 X A n) :
    (∀ (i : ℕ) (g : G) (x : cohomology PUnit.{1} X A (localizedCoeff.{u} 2) i),
        (smulCohomologyMap (localizedCoeff.{u} 2) i hA g).hom x = x) ↔
      TrivialModTorsion (cohomologyRep intCoeff.{u} n hA) :=
  forall_smul_eq_iff_trivialModTorsion hA h hR hD

include hG hX

/-- **Exercise III(4.45).7, second part** (p. 210). Let `(X, A)` be an `𝔽₂`-cohomology `n`-disk.
Then `(X^G, A^G)` is an `𝔽₂`-cohomology `r`-disk for some `r ≤ n`, by (4.22). The number `n − r` is
even if `G` acts trivially on `Hⁿ(X, A; ℤ)` modulo torsion, and odd if not. -/
theorem exercise_III_4_45_7 {A : Set X} (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)
    (h : CohomologyFG X A intCoeff.{u}) {n : ℕ} (hD : IsModCohomologyDisk 2 X A n) :
    ∃ r ≤ n, IsModCohomologyDisk 2 (fixedPoints G X) (Subtype.val ⁻¹' A) r ∧
      (TrivialModTorsion (cohomologyRep intCoeff.{u} n hA) → Even (n - r)) ∧
      (¬ TrivialModTorsion (cohomologyRep intCoeff.{u} n hA) → Odd (n - r)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨r, hr, hF, -⟩ := fixed_isModCohomologyDisk
    (IsPGroup.of_card (n := 1) (by rw [hG, pow_one])) hX hAc hA hD
  exact ⟨r, hr, hF, (even_sub_iff_trivialModTorsion hG hX hAc hA h hr hD hF).2,
    (odd_sub_iff_not_trivialModTorsion hG hX hAc hA h hr hD hF).2⟩

/-- **Exercise III(4.45).7, second part, as an equivalence**, for a given dimension `r` of the disk
`(X^G, A^G)`: `n − r` is even if and only if `G` acts trivially on `H*(X, A; ℤ_(2))`. -/
theorem exercise_III_4_45_7_iff {A : Set X} (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)
    (h : CohomologyFG X A intCoeff.{u})
    (hR : ∀ i, Module.Finite (LocalizedInt 2)
      (cohomology PUnit.{1} X A (localizedCoeff.{u} 2) i))
    {n r : ℕ} (hr : r ≤ n) (hD : IsModCohomologyDisk 2 X A n)
    (hF : IsModCohomologyDisk 2 (fixedPoints G X) (Subtype.val ⁻¹' A) r) :
    Even (n - r) ↔
      ∀ (i : ℕ) (g : G) (x : cohomology PUnit.{1} X A (localizedCoeff.{u} 2) i),
        (smulCohomologyMap (localizedCoeff.{u} 2) i hA g).hom x = x :=
  (even_sub_iff_trivialModTorsion hG hX hAc hA h hr hD hF).trans
    (exercise_III_4_45_7_trivial hA h hR hD).symm

/-- **Exercise III(4.45).7 for spheres.** Let `X` be an `𝔽₂`-cohomology `n`-sphere with finitely
generated integral cohomology. By (4.23) the set `X^G` is empty or an `𝔽₂`-cohomology `r`-sphere
with `r ≤ n`; `n − r` is even if and only if `G` acts trivially on `Hⁿ(X; ℤ)` modulo torsion, where
`r = −1` if `X^G` is empty. This is the form used for homotopy representations. -/
theorem exercise_III_4_45_7_sphere (h : CohomologyFG X (∅ : Set X) intCoeff.{u}) {n : ℕ}
    (hS : IsModCohomologySphere 2 X n) :
    (IsEmpty (fixedPoints G X) ∧
        (Odd n ↔ TrivialModTorsion
          (cohomologyRep (G := G) intCoeff.{u} n (smul_empty_subset (Y := X))))) ∨
      ∃ r ≤ n, IsModCohomologySphere 2 (fixedPoints G X) r ∧
        (Even (n - r) ↔ TrivialModTorsion
          (cohomologyRep (G := G) intCoeff.{u} n (smul_empty_subset (Y := X)))) :=
  sphere_parity_iff_trivialModTorsion hG hX h hS

end TomDieck

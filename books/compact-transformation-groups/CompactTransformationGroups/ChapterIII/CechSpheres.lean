module

public import TopComb.Cech.Spheres

/-!
# Chapter III, Section 7: spheres and disks in Čech cohomology for `p`-groups

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.7.11 (p. 145). `G` is a
finite `p`-group (`IsPGroup p G`, `Finite G`) acting on `X` by homeomorphisms
(`ContinuousConstSMul G X`); a paracompact space is a paracompact Hausdorff space
(`ParacompactSpace X`, `T2Space X`), and "finitistic" is `TopComb.Cech.Finitistic X` (every open
covering has a finite-dimensional open refinement; paracompactness is the separate hypothesis
above).

A mod `p` Čech cohomology `n`-sphere is a space whose Čech cohomology with coefficients in
`𝔽_p` (`TopComb.Smith.fieldCoeff.{0, u} (ZMod p)`) has ranks `1, 0, …, 0, 1` in degrees
`0, …, n`, unreduced, of rank `2` in degree `0` for `n = 0`, and vanishes above `n`
(`TopComb.Cech.IsModCohomologySphere p X n`); a mod `p` Čech cohomology `n`-disk is a pair
`(X, A)` with `Ȟⁱ(X, A; 𝔽_p) = 0` for `i ≠ n` and `Ȟⁿ(X, A; 𝔽_p) ≅ 𝔽_p`
(`TopComb.Cech.IsModCohomologyDisk p X A n`). Ranks are `TopComb.rankENat`. The fixed point set
`X^G` is the subspace `MulAction.fixedPoints G X` and `A^G` its subset `Subtype.val ⁻¹' A`. The
sphere of dimension `r = −1` is the empty set: that case is `IsEmpty (fixedPoints G X)`, and
"`n − r` is even" reads "`n` is odd" there.

* Theorem III.7.11 (cohomology): `theorem_III_7_11`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u

/-- **Theorem III.7.11** (p. 145), the statement in cohomology. If `G` is a `p`-group (`p`
prime) and if `X` is a finitistic `G`-space which is a mod `p` Čech cohomology `n`-sphere, then
`X^G` is a mod `p` Čech cohomology `r`-sphere for some `−1 ≤ r ≤ n`. Similarly, if `A ⊂ X` is
closed and invariant and if `(X, A)` is a mod `p` Čech cohomology `n`-disk, then `(X^G, A^G)` is
a mod `p` Čech cohomology `r`-disk for some `0 ≤ r ≤ n`. In both cases, `n − r` is even when `p`
is odd. -/
theorem theorem_III_7_11 {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X) :
    (∀ {n : ℕ}, IsModCohomologySphere p X n →
      (IsEmpty (fixedPoints G X) ∧ (p ≠ 2 → Odd n)) ∨
        ∃ r ≤ n, IsModCohomologySphere p (fixedPoints G X) r ∧ (p ≠ 2 → Even (n - r))) ∧
    ∀ {A : Set X}, IsClosed A → (∀ g : G, g • A ⊆ A) → ∀ {n : ℕ},
      IsModCohomologyDisk p X A n →
        ∃ r ≤ n, IsModCohomologyDisk p (fixedPoints G X) (Subtype.val ⁻¹' A) r ∧
          (p ≠ 2 → Even (n - r)) :=
  ⟨fun hS => fixed_isModCohomologySphere hG hX hS,
    fun hAc hA _ hD => fixed_isModCohomologyDisk hG hX hAc hA hD⟩

end CompactTransformationGroups

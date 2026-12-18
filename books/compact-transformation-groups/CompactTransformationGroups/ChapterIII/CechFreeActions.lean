module

public import TopComb.Cech.FreeActions

/-!
# Chapter III, Section 8: groups acting freely on Čech cohomology spheres

Bredon, *Introduction to Compact Transformation Groups*, Theorems III.8.1 and III.8.2 and the
remark at the start of Section III.8 (p. 148), in Čech cohomology. `G` acts on `X` by
homeomorphisms (`ContinuousConstSMul G X`); a paracompact space is a paracompact Hausdorff space
(`ParacompactSpace X`, `T2Space X`), and "finitistic" is `TopComb.Cech.Finitistic X`.

A mod `p` Čech cohomology `n`-sphere is `TopComb.Cech.IsModCohomologySphere p X n` (ranks
`1, 0, …, 0, 1` of `Ȟⁱ(X; 𝔽_p)` in degrees `0, …, n`, unreduced, rank `2` in degree `0` for
`n = 0`, zero above `n`). An integral Čech cohomology `n`-sphere is
`TopComb.Cech.IsIntCohomologySphere X n`: `Ȟⁱ(X; ℤ)` (coefficients `TopComb.Cech.intCoeff`) is
free of rank `1` for `i = 0` and `i = n`, of rank `2` in degree `0` for `n = 0`, and zero
otherwise. `ℤ_p ⊕ ℤ_p` is `Multiplicative (ZMod p × ZMod p)`; "`G` acts freely" means that
`g • x = x` only if `g = 1`. An abelian subgroup `H` of `G` is a subgroup whose elements commute.

The proof of III.8.1 differs from the book's: it uses the Smith sequences (7.5) of `A ≅ ℤ_p`
acting on `X` and of a complementary `B ≅ ℤ_p` acting on `X/A`, their naturality under
`X → X/A`, (7.6) and Theorem III.7.9, in place of 7.14 and the Künneth formula (see
`TopComb.Cech.FreeActions`). The remark on p. 148 is stated for finite groups acting freely on
finitistic Čech cohomology spheres of even dimension, and proved by Euler characteristics
(Theorem III.7.10) in place of the Lefschetz fixed point theorem.

* Theorem III.8.1: `theorem_III_8_1`.
* Theorem III.8.2: `theorem_III_8_2`.
* The remark on p. 148 (even `n`), in Čech cohomology: `remark_III_8_even_cech`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech

namespace CompactTransformationGroups

universe u

/-- **Theorem III.8.1** (p. 148). The group `ℤ_p ⊕ ℤ_p` cannot act freely on a finitistic mod
`p` cohomology `n`-sphere. -/
theorem theorem_III_8_1 {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [MulAction (Multiplicative (ZMod p × ZMod p)) X]
    [ContinuousConstSMul (Multiplicative (ZMod p × ZMod p)) X] (hX : Finitistic X) {n : ℕ}
    (hS : IsModCohomologySphere p X n) :
    ¬ ∀ (g : Multiplicative (ZMod p × ZMod p)) (x : X), g • x = x → g = 1 :=
  not_free_zmod_prod hX hS

/-- **Theorem III.8.2** (p. 149). If `G` is a finite group which can act freely on a finitistic
integral cohomology sphere, then every abelian subgroup of `G` is cyclic. -/
theorem theorem_III_8_2 (G : Type*) [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : Finitistic X) {n : ℕ} (hS : IsIntCohomologySphere X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (H : Subgroup G)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H :=
  isCyclic_of_free_of_isIntCohomologySphere hX hS hfree H hH

/-- **The remark on p. 148 for even `n`, in Čech cohomology** (p. 148). If a finite group `G`
acts freely on a finitistic space `X` which is a cohomology `n`-sphere with `n` even, then `G` is
trivial or of order `2`: for `X` a mod `p` cohomology `n`-sphere for every prime `p` dividing
`|G|`, and for `X` an integral cohomology `n`-sphere. -/
theorem remark_III_8_even_cech (G : Type*) [Group G] [Finite G] {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {n : ℕ} (hn : Even n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ((∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsModCohomologySphere p X n) → Nat.card G ≤ 2) ∧
      (IsIntCohomologySphere X n → Nat.card G ≤ 2) :=
  ⟨fun hS => card_le_two_of_free_of_even hX hn hS hfree,
    fun hS => card_le_two_of_free_of_isIntCohomologySphere hX hn hS hfree⟩

end CompactTransformationGroups

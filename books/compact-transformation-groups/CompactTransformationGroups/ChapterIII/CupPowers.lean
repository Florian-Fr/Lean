module

public import TopComb.Cech.CupProduct

/-!
# Chapter III, Section 10: powers of classes on finitistic spaces

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.8 (p. 163). A finitistic
space is a paracompact Hausdorff space (`ParacompactSpace Y`, `T2Space Y`) every open covering of
which has a finite-dimensional open refinement (`TopComb.Cech.Finitistic Y`). `Ȟⁿ(Y, B; M)` is
the Čech cohomology `TopComb.Cech.cohomology PUnit.{1} Y B M n`, and `Ȟⁿ(Y; R)` is
`Ȟⁿ(Y, ∅; R)` with `R` as the module `TopComb.Smith.fieldCoeff R`.

The product is the cup product of Čech cohomology (`TopComb.Cech.cup`) with the pairing
`R × M → M`, `(r, m) ↦ r m` (`TopComb.Smith.smulPairing R M`), for a commutative ring `R` and an
`R`-module `M`; `αᵏ ∈ Ȟ^{ik}(Y; R)` is `TopComb.Cech.cupPow α k`, with `α⁰ = 1` and
`αᵏ⁺¹ = αᵏ ∪ α`, and `αᵏβ ∈ Ȟ^{ik+j}(Y, B; M)` is `αᵏ ∪ β`.

* Lemma III.10.8: `lemma_III_10_8`.
-/

@[expose] public section

noncomputable section

open TopComb

namespace CompactTransformationGroups

universe u v

/-- **Lemma III.10.8** (p. 163). Let `Y` be finitistic and `B ⊂ Y` be closed. Let `α ∈ Ȟⁱ(Y)`
and `β ∈ Ȟʲ(Y, B)` where `i > 0`. Then `αᵏβ = 0` for sufficiently large `k`. -/
theorem lemma_III_10_8 {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    (hY : Cech.Finitistic Y) {B : Set Y} (_hB : IsClosed B) {R : Type v} [CommRing R]
    {M : ModuleCat.{max u v} R} {i j : ℕ} (hi : 0 < i)
    (α : Cech.cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{v, u} R) i)
    (β : Cech.cohomology PUnit.{1} Y B M j) :
    ∃ N, ∀ k, N ≤ k →
      Cech.cup (Smith.smulPairing R M) (Set.subset_union_right : B ⊆ ∅ ∪ B) rfl
        (Cech.cupPow α k) β = 0 :=
  Cech.cupPow_cup_eq_zero hY hi α β

end CompactTransformationGroups

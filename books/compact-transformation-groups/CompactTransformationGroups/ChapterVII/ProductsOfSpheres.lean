module

public import TopComb.BorelCech.CircleOddSpheresIntegral
public import TopComb.BorelCech.CircleOddSpheresRational

/-!
# Chapter VII, Section 10: circle actions on a product of odd-dimensional spheres

Bredon, *Introduction to Compact Transformation Groups*, Theorems VII.10.1 (p. 422) and VII.10.2
(p. 423), for the circle group `G = S¹` (Mathlib's `Circle`).

* `X ∼_R S^{n₁} × ⋯ × S^{n_k}` is `TopComb.Cech.IsOddSphereProduct R X n`, `n : Fin k → ℕ`: there
  are classes `aᵢ ∈ Ȟ^{nᵢ}(X; R)` and an isomorphism of `R`-algebras `Λ_R(e₁, …, e_k) ≅ Ȟ^*(X; R)`
  with `eᵢ ↦ aᵢ`. The conditions that the `nᵢ` are odd are written out in the statements. The
  number `k` may be zero; then `Ȟ^*(X; R) = R` in degree `0`.
* `X` is totally nonhomologous to zero in `X_G` over `R` (p. 373) if the restriction to the fibre
  `Ȟᵐ_G(X; R) → Ȟᵐ(X; R)` is onto for all `m`: `TopComb.BorelCech.TotallyNonhomologous`.
* `F` is the fixed set `MulAction.fixedPoints Circle X`. The group `ℤ_N ⊆ S¹` is the group
  `TopComb.Cech.circleRoots N` of the `N`-th roots of unity, and `F(ℤ_N, X)` is its fixed set.
* `X/S¹` is `MulAction.orbitRel.Quotient Circle X`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech TopComb.BorelCech

namespace CompactTransformationGroups

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- **Theorem VII.10.1** (p. 422). Let the circle act on the paracompact Hausdorff space `X` with
finitistic orbit space `X/S¹`, let `X ∼_ℚ S^{n₁} × ⋯ × S^{n_k}` with all `nᵢ` odd, and suppose that
`X` is totally nonhomologous to zero in `X_G` over the rationals. Then
`F ∼_ℚ S^{r₁} × ⋯ × S^{r_k}` with odd numbers `rᵢ ≤ nᵢ`.

The assumptions of the book that `X` is finitistic and that the number of orbit types is finite are
not used. -/
theorem theorem_VII_10_1 [ParacompactSpace X] (hB : Finitistic (orbitRel.Quotient Circle X)) {k : ℕ}
    {n : Fin k → ℕ} (hn : ∀ i, Odd (n i)) (hX : IsOddSphereProduct ℚ X n)
    (hT : BorelCech.TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{0, 0} ℚ)) :
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧ IsOddSphereProduct ℚ (fixedPoints Circle X) r :=
  exists_isOddSphereProduct_fixed_rational hB hn hX hT

/-- **Theorem VII.10.2** (p. 423). Let the circle act with finitely many orbit types on the compact
Hausdorff space `X`, let `X ∼_ℤ S^{n₁} × ⋯ × S^{n_k}` with all `nᵢ` odd, and suppose that `X` is
totally nonhomologous to zero in `X_G` over `ℚ`. Suppose also that for every prime `p`, every `i`
and every `m` the group `Ȟᵐ(F(ℤ_{pⁱ}, X); ℤ)` is finitely generated. Then
`F ∼_ℤ S^{r₁} × ⋯ × S^{r_k}` with odd numbers `rᵢ ≤ nᵢ`.

The circle being commutative, the orbit types are given by the isotropy groups. -/
theorem theorem_VII_10_2 [CompactSpace X]
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, Odd (n i)) (hX : IsOddSphereProduct ℤ X n)
    (hT : BorelCech.TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{0, 0} ℚ))
    (hF : ∀ p : ℕ, p.Prime → ∀ i m, Module.Finite ℤ
      (Cech.cohomology PUnit.{1} (fixedPoints (Cech.circleRoots (p ^ i)) X) ∅ intCoeff.{0} m)) :
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧ IsOddSphereProduct ℤ (fixedPoints Circle X) r :=
  exists_isOddSphereProduct_fixed_int hfin hn hX hT hF

end CompactTransformationGroups

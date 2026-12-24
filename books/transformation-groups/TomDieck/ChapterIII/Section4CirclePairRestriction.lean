module

public import TopComb.Cohomology.CirclePairRestriction.IsotropyFamilies

/-!
# Chapter III, Section 4. (4.9) for circle pairs, and the two descriptions of the family `𝔉`

T. tom Dieck, *Transformation Groups*, III, pp. 197–199. Let `G = S¹` or `G = ℤ/m`, and let `M` be a
module over a commutative ring `K`; for `K = ℤ` these are all abelian groups.

The family `𝔉` of p. 197 consists of the closed subgroups `H` of `G` with `H̃^*(BH; M) = 0`. By
(4.1) this holds for a finite group `H` if and only if the multiplication by `|H|` is an isomorphism
on `M`, and it holds for `H = S¹` if and only if `M = 0`. Both conditions say that the
multiplication by `Nat.card H` is bijective, with `Nat.card S¹ = 0`. This is
`TopComb.CirclePairRestriction.IsInvertibleOn M H` for `G = S¹` and
`TopComb.PeriodicExtensions.IsInvertibleOn m M H` for `G = ℤ/m`. The set `F = X ∖ X(𝔉)` is
`TopComb.CirclePairRestriction.singularIsotropy M X`.

In (4.9) with `G = S¹`, a pair `(X, A)` and coefficients in `M`, the restriction to `F` is injective
for `r > n - 1`. It is an isomorphism for `r > n - 1` and an epimorphism for `r > n - 2` in each of
the following cases:

* `M` is a module over a ring with `p = 0` for a prime `p` (`…_prime`);
* `M` is a module over a ring in which the integers `k ≠ 0` are invertible (`…_rational`);
* the multiplication by `t` is injective on `Hᵏ_G(F, F ∩ A; M)` for `k ≥ r` (`…_torsionFree`).

It is also an isomorphism for `r > n - 1` if `Hⁱ(F, F ∩ A; M) = 0` for `i > n` (`…_vanishing`).
The corresponding statements for `G = ℤ/m` are in `TomDieck.ChapterIII.Section4PeriodicityPairs`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.PeriodicExtensions TopComb.CirclePairRestriction MulAction TauCeti
open TopComb.PairLocalization (R)
open TopComb.RelativeDouble (pair)
open TopComb.CirclePeriodicity (mulT)
open TopComb.Volovikov.Periodicity (Cg)

namespace TomDieck

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

section Family

/-- **The family** `𝔉` (p. 197) for `G = ℤ/m`, display (4.1): `H̃^*(BH; M) = 0` if and only if the
multiplication by the order of `H` is an isomorphism on `M`. -/
theorem display_III_4_1_family_cyclic (m : ℕ) [NeZero m] (S : Subgroup (Cg m)) :
    (∀ i, 0 < i → Subsingleton
      ((TopCat.of (classifyingSpace S)).singularCohomology (ModuleCat.of K K) K M i)) ↔
        Function.Bijective fun x : M ↦ Nat.card S • x :=
  (PeriodicExtensions.isInvertibleOn_iff_classifyingSpace M m S).symm

/-- **The family** `𝔉` (p. 197) for the finite subgroups of `G = S¹`, display (4.1). -/
theorem display_III_4_1_family_circle (S : Subgroup Circle) [Finite S] :
    (∀ i, 0 < i → Subsingleton
      ((TopCat.of (classifyingSpace S)).singularCohomology (ModuleCat.of K K) K M i)) ↔
        Function.Bijective fun x : M ↦ Nat.card S • x :=
  (CirclePairRestriction.isInvertibleOn_iff_classifyingSpace M S).symm

/-- **The remark on** `S¹` (p. 197): `H̃^*(BS¹; M) = 0` if and only if `M = 0`, so that `S¹ ∉ 𝔉` for
`M ≠ 0`. This is also the condition `IsInvertibleOn M ⊤` in terms of `Nat.card S¹ = 0`. -/
theorem display_III_4_family_top :
    ((∀ i, 0 < i → Subsingleton
      ((TopCat.of (MilnorJoin.Base Circle)).singularCohomology (ModuleCat.of K K) K M i)) ↔
        Subsingleton M) ∧
      (CirclePairRestriction.IsInvertibleOn M (⊤ : Subgroup Circle) ↔ Subsingleton M) :=
  have h := isInvertibleOn_top_iff_base M
  ⟨h.2.symm.trans h.1, h.1⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- **The set** `F = X ∖ X(𝔉)` for `G = S¹` (p. 197): it consists of the points whose isotropy group
is not in `𝔉`, and it is closed. If `p = 0` in `K` for a prime `p` and `M ≠ 0`, these are the points
with an infinite isotropy group or one of an order divisible by `p`. If the integers `k ≠ 0` are
invertible in `K` and `M ≠ 0`, then `F` is the fixed point set. -/
theorem display_III_4_singular_set :
    IsClosed (CirclePairRestriction.singularIsotropy M X : Set X) ∧
      (∀ x : X, x ∈ CirclePairRestriction.singularIsotropy M X ↔
        ¬ CirclePairRestriction.IsInvertibleOn M (stabilizer Circle x)) ∧
      (∀ p : ℕ, p.Prime → (p : K) = 0 → Nontrivial M → ∀ x : X,
        x ∈ CirclePairRestriction.singularIsotropy M X ↔ p ∣ Nat.card (stabilizer Circle x)) ∧
      ((∀ k : ℕ, k ≠ 0 → IsUnit (k : K)) → Nontrivial M →
        (CirclePairRestriction.singularIsotropy M X : Set X) = fixedPoints Circle X) :=
  ⟨CirclePairRestriction.isClosed_singularIsotropy M, fun _ ↦ Iff.rfl,
    fun _ hp hK _ x ↦ (not_congr (CirclePairRestriction.isInvertibleOn_iff_of_prime M hp hK
      (stabilizer Circle x))).trans not_not,
    fun hK _ ↦ coe_singularIsotropy_of_rational hK⟩

end Family

section Restriction

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
  (A : SubMulAction Circle X) {n : ℕ} (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))
  (htaut : IsBorelTautSubset M (CirclePairRestriction.singularIsotropy M X))
  (htaut' : IsBorelTautSubset M (restrictPart A (CirclePairRestriction.singularIsotropy M X)))
  (hfin : CirclePairRestriction.IsFiniteInvertibleType M
    (subMulActionCompl (CirclePairRestriction.singularIsotropy M X)))

include hX htaut htaut' hfin

/-- **Proposition (4.9)** (p. 199) for `G = S¹` and a pair, coefficients in a module `M ≠ 0` over a
ring with `p = 0`, `p` prime. Let `F ⊆ X` and `F ∩ A ⊆ A` be taut, let `X ∖ F` be of finite type for
the family `𝔉`, and let `Hⁱ(X, A; M) = 0` for `i > n`. Then the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for `r > n - 1` and an epimorphism for
`r > n - 2`. -/
theorem proposition_III_4_9_circle_pair_prime {p : ℕ} (hp : p.Prime) (hK : (p : K) = 0)
    [Nontrivial M] (r : ℕ) :
    (n < r + 1 → Function.Bijective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) ∧
      (n < r + 2 → Function.Surjective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) :=
  circle_restriction_prime A hX htaut htaut' hfin hp hK r

/-- **Proposition (4.9)** (p. 199) for `G = S¹` and a pair, coefficients in a module `M ≠ 0` over a
ring in which the integers `k ≠ 0` are invertible, for example `M = ℚ`. Here `F` is the fixed point
set. -/
theorem proposition_III_4_9_circle_pair_rational (hK : ∀ k : ℕ, k ≠ 0 → IsUnit (k : K))
    [Nontrivial M] (r : ℕ) :
    (n < r + 1 → Function.Bijective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) ∧
      (n < r + 2 → Function.Surjective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) :=
  circle_restriction_rational A hX htaut htaut' hfin hK r

variable (hK : ∀ S : Subgroup Circle, CirclePairRestriction.IsInvertibleOn M S →
  IsUnit (Nat.card S : K))

include hK

/-- **Proposition (4.9)** (p. 199) for `G = S¹` and a pair, general coefficients, injectivity: the
restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is injective for `r > n - 1`. The orders of the
groups in `𝔉` are supposed to be units of `K`; every abelian group is a module over such a ring by
`display_III_4_9_ring`. -/
theorem proposition_III_4_9_circle_pair_injective (r : ℕ) (hr : n < r + 1) :
    Function.Injective (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r) :=
  (circle_restriction A hX hK (CirclePairRestriction.isClosed_singularIsotropy M) htaut htaut' hfin
    r).1 hr

/-- **Proposition (4.9)** (p. 199) for `G = S¹` and a pair, general coefficients: if the
multiplication by `t` is injective on `Hᵏ_G(F, F ∩ A; M)` for `k ≥ r`, then the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for `r > n - 1` and an epimorphism for
`r > n - 2`. -/
theorem proposition_III_4_9_circle_pair_torsionFree (r : ℕ)
    (hF : ∀ k, r ≤ k → Function.Injective
      (mulT M (restrictPart (CirclePairRestriction.singularIsotropy M X) A) k)) :
    (n < r + 1 → Function.Bijective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) ∧
      (n < r + 2 → Function.Surjective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) :=
  have h := circle_restriction A hX hK (CirclePairRestriction.isClosed_singularIsotropy M) htaut
    htaut' hfin r
  ⟨fun hr ↦ ⟨h.1 hr, h.2 (by omega) hF⟩, fun hr ↦ h.2 hr hF⟩

/-- **Proposition (4.9)** (p. 199) for `G = S¹` and a pair, general coefficients: if also
`Hⁱ(F, F ∩ A; M) = 0` for `i > n`, then the restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an
isomorphism for `r > n - 1`. -/
theorem proposition_III_4_9_circle_pair_vanishing
    (hF : ∀ i, n < i → Subsingleton (R M (pair
      (restrictPart (CirclePairRestriction.singularIsotropy M X) A :
        Set (CirclePairRestriction.singularIsotropy M X))) i))
    (r : ℕ) (hr : n < r + 1) :
    Function.Bijective (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r) :=
  circle_restriction_of_vanishing A hX hK (CirclePairRestriction.isClosed_singularIsotropy M) htaut
    htaut' hfin hF r hr

end Restriction

end TomDieck

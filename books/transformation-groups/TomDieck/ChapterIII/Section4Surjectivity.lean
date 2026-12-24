module

public import TopComb.Cohomology.CirclePairRestriction.IsotropyFamilies
public import TopComb.Cohomology.RestrictionSurjectivity.Counterexample

/-!
# Chapter III, Section 4. (4.9): when is the restriction to `F` surjective?

T. tom Dieck, *Transformation Groups*, III, p. 199. Let `Hⁱ(X, A; M) = 0` for `i > n`. In the text
before (4.9) the injectivity of the map (2), from `Hʳ_G(F)` to the localization, is derived from the
fact that `H_G^*(F)` is a free module over `H^*(BG)`. This holds, for example, for coefficients in a
field when `F` is the fixed point set. For general coefficients `M` the map (2) is injective for
`r ≥ k` if and only if the multiplication by `t` is injective on `Hʳ_G(F, F ∩ A; M)` for `r ≥ k`.

We show that this condition is necessary and sufficient for the surjectivity in (4.9), for `G = ℤ/m`
and `G = S¹`: for `k > n - dim G`, the restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is surjective
for all `r ≥ k` if and only if the multiplication by `t` is injective in the degrees `r ≥ k`. By
(4.9) the restriction is then an isomorphism in these degrees.

For `M = ℤ` the condition does not follow from the other hypotheses: there is a Hausdorff space `X`
with an action of `ℤ/3`, with `Hⁱ(X; ℤ) = 0` for `i > n`, such that the restriction to `F` is not
surjective in the degree `n + 1` and `Hⁿ⁺¹(F; ℤ) ≠ 0`. Hence (4.10) also needs a condition on `F`
for these coefficients.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.PeriodicExtensions MulAction
open TopComb.PairLocalization (H R)
open TopComb.RelativeDouble (pair)
open TopComb.CirclePeriodicity (mulT)
open TopComb.Volovikov.Periodicity (Cg)

namespace TomDieck

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

section Cyclic

variable (m : ℕ) [NeZero m] {X : Type} [TopologicalSpace X] [T2Space X] [MulAction (Cg m) X]
  [ContinuousConstSMul (Cg m) X] (A : SubMulAction (Cg m) X) {n : ℕ}
  (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))
  (htaut : IsBorelTautSubset M (singularIsotropy m X M))
  (htaut' : IsBorelTautSubset M (restrictPart A (singularIsotropy m X M)))
  (hfin : IsFiniteInvertibleType m M (subMulActionCompl (singularIsotropy m X M)))
  (hK : ∀ H : Subgroup (Cg m), IsInvertibleOn m M H → IsUnit (Nat.card H : K))

include hX htaut htaut' hfin hK

/-- **Proposition (4.9)** (p. 199) for `G = ℤ/m` and a pair, general coefficients: for `k > n` the
restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for all `r ≥ k` if and only if it
is surjective for all `r ≥ k`, and this holds if and only if the multiplication by `t` is injective
on `Hʳ_G(F, F ∩ A; M)` for all `r ≥ k`. -/
theorem proposition_III_4_9_cyclic_pair_iff {k : ℕ} (hk : n < k) :
    ((∀ r, k ≤ r → Function.Bijective (pairRestrict M (singularIsotropy m X M) A r)) ↔
      ∀ r, k ≤ r → Function.Surjective (pairRestrict M (singularIsotropy m X M) A r)) ∧
    ((∀ r, k ≤ r → Function.Surjective (pairRestrict M (singularIsotropy m X M) A r)) ↔
      ∀ r, k ≤ r → Function.Injective
        (cyclicMul m M (restrictPart (singularIsotropy m X M) A) r)) :=
  ⟨⟨fun h r hr ↦ (h r hr).2, fun h r hr ↦
      ⟨(cyclic_restriction m hK A hX (isClosed_singularIsotropy m M) htaut htaut' hfin r).1
        (hk.trans_le hr), h r hr⟩⟩,
    cyclic_surjective_iff m M A hK hX (isClosed_singularIsotropy m M) htaut htaut' hfin hk⟩

/-- **Torsion in the cohomology of `F`** and (4.9) (p. 199), `G = ℤ/m`: if `Hʳ_G(F, F ∩ A; M)`,
`r > n`, has an element `x ≠ 0` with `p x = 0` for an integer `p` prime to `m`, then the restriction
is not surjective in the degree `r`. -/
theorem proposition_III_4_9_cyclic_pair_torsion {p r : ℕ} (hr : n < r) (hp : p.Coprime m)
    {x : R M (pair (borelPart (restrictPart (singularIsotropy m X M) A))) r} (hx : x ≠ 0)
    (hpx : p • x = 0) :
    ¬ Function.Surjective (pairRestrict M (singularIsotropy m X M) A r) :=
  cyclic_not_surjective_of_torsion m M A hK hX (isClosed_singularIsotropy m M) htaut htaut' hfin
    hr hp hx hpx

end Cyclic

section CircleGroup

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
  (A : SubMulAction Circle X) {n : ℕ} (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))
  (htaut : IsBorelTautSubset M (CirclePairRestriction.singularIsotropy M X))
  (htaut' : IsBorelTautSubset M (restrictPart A (CirclePairRestriction.singularIsotropy M X)))
  (hfin : CirclePairRestriction.IsFiniteInvertibleType M
    (subMulActionCompl (CirclePairRestriction.singularIsotropy M X)))
  (hK : ∀ S : Subgroup Circle, CirclePairRestriction.IsInvertibleOn M S →
    IsUnit (Nat.card S : K))

include hX htaut htaut' hfin hK

/-- **Proposition (4.9)** (p. 199) for `G = S¹` and a pair, general coefficients: for `k > n - 1`
the restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for all `r ≥ k` if and only if
it is surjective for all `r ≥ k`, and this holds if and only if the multiplication by `t` is
injective on `Hʳ_G(F, F ∩ A; M)` for all `r ≥ k`. -/
theorem proposition_III_4_9_circle_pair_iff {k : ℕ} (hk : n < k + 1) :
    ((∀ r, k ≤ r → Function.Bijective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) ↔
      ∀ r, k ≤ r → Function.Surjective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) ∧
    ((∀ r, k ≤ r → Function.Surjective
        (pairRestrict M (CirclePairRestriction.singularIsotropy M X) A r)) ↔
      ∀ r, k ≤ r → Function.Injective
        (mulT M (restrictPart (CirclePairRestriction.singularIsotropy M X) A) r)) :=
  ⟨⟨fun h r hr ↦ (h r hr).2, fun h r hr ↦
      ⟨(CirclePairRestriction.circle_restriction A hX hK
        (CirclePairRestriction.isClosed_singularIsotropy M) htaut htaut' hfin r).1
          (by omega), h r hr⟩⟩,
    CirclePairRestriction.circle_surjective_iff A hX hK
      (CirclePairRestriction.isClosed_singularIsotropy M) htaut htaut' hfin hk⟩

end CircleGroup

/-- **Integral coefficients** in (4.9) and (4.10) (p. 199): there are a Hausdorff space `X` with an
action of `G = ℤ/3` and an integer `n` such that `Hⁱ(X; ℤ) = 0` for `i > n`, the set `F` is closed
and taut, `X ∖ F` is of finite type for the family `𝔉`, but the restriction
`Hʳ_G(X; ℤ) → Hʳ_G(F; ℤ)` is not surjective for `r = n + 1`, and `Hⁿ⁺¹(F; ℤ) ≠ 0`. So for `M = ℤ`
the surjectivity in (4.9) and the vanishing in (4.10) need a condition on `F`. The restriction is
stated for the pair `(X, ∅)`. -/
theorem proposition_III_4_9_integral_example : ∃ (X : Type) (_ : TopologicalSpace X)
    (_ : MulAction (Cg 3) X) (_ : ContinuousConstSMul (Cg 3) X) (n : ℕ), T2Space X ∧
      (∀ i, n < i → Subsingleton (H (ModuleCat.of ℤ ℤ) (TopCat.of X) i)) ∧
      IsClosed (singularIsotropy 3 X (ModuleCat.of ℤ ℤ) : Set X) ∧
      IsBorelTautSubset (ModuleCat.of ℤ ℤ) (singularIsotropy 3 X (ModuleCat.of ℤ ℤ)) ∧
      IsFiniteInvertibleType 3 (ModuleCat.of ℤ ℤ)
        (subMulActionCompl (singularIsotropy 3 X (ModuleCat.of ℤ ℤ))) ∧
      ¬ Function.Surjective (pairRestrict (ModuleCat.of ℤ ℤ)
        (singularIsotropy 3 X (ModuleCat.of ℤ ℤ)) ⊥ (n + 1)) ∧
      ¬ Subsingleton (H (ModuleCat.of ℤ ℤ)
        (TopCat.of (singularIsotropy 3 X (ModuleCat.of ℤ ℤ))) (n + 1)) := by
  obtain ⟨X, i1, i2, i3, n, h1, h2, h3, h4, h5, h6⟩ := TripleCollapse.exists_not_surjective
  exact ⟨X, i1, i2, i3, n, h1, h2, isClosed_singularIsotropy 3 _, h3, h4, h5, h6⟩

end TomDieck

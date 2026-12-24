module

public import TopComb.Cohomology.PeriodicExtensions.HighDegreeRestriction

/-!
# Chapter III, Section 4. (4.7), (4.8) and (4.9) for pairs and the groups `ℤ/m`

T. tom Dieck, *Transformation Groups*, III, pp. 197–199, for `G = ℤ/m`, `m ≥ 1`, a `G`-space `X`
with an invariant subset `A`, and singular cohomology with coefficients in a module `M` over a
commutative ring `K`. For `K = ℤ` these are all abelian groups `M`. The group `Hʳ_G(X, A; M)` is the
cohomology of the pair `(X_G, A_G)` of Borel constructions with Milnor's countable join `EG`, and
`t ∈ H²(BG; K)` is the pullback of the generator of `H²(BS¹; K)` along the inclusion `G ⊆ S¹`.

The family `𝔉` of p. 197 consists of the subgroups `H` with `H̃^*(BH; M) = 0`. For cyclic groups
these are the subgroups whose order acts bijectively on `M`, and this is the definition used here.
The set `F = X ∖ X(𝔉)` is `TopComb.PeriodicExtensions.singularIsotropy m X M`.

In (4.9) the restriction to `F` is injective for `r > n` for all coefficients. It is an isomorphism
for `r > n` and an epimorphism for `r > n - 1` in each of the following cases:

* `M` is a module over a ring with `p = 0` for a prime `p` (`…_prime`);
* the multiplication by `t` is injective on `H^k_G(F, F ∩ A; M)` for `k ≥ r` (`…_torsionFree`).

It is also an isomorphism for `r > n` if `Hⁱ(F, F ∩ A; M) = 0` for `i > n` (`…_vanishing`).
-/

@[expose] public section

noncomputable section

open TopComb TopComb.PeriodicExtensions MulAction
open TopComb.PairLocalization (R)
open TopComb.RelativeDouble (pair)
open TopComb.Volovikov.Periodicity (Cg)

namespace TomDieck

variable (m : ℕ) [NeZero m] {K : Type} [CommRing K] (M : ModuleCat.{0} K) {X : Type}
  [TopologicalSpace X] [MulAction (Cg m) X] (A : SubMulAction (Cg m) X)

/-- **Display (4.3)** (p. 198) for `G = ℤ/m` and a pair: the multiplication by `t`,
`Hʳ_G(X, A; M) → Hʳ⁺²_G(X, A; M)`. -/
abbrev display_III_4_3_cyclic_pair (r : ℕ) :
    R M (pair (borelPart A)) r →ₗ[K] R M (pair (borelPart A)) (r + 2) :=
  cyclicMul m M A r

variable [ContinuousConstSMul (Cg m) X] {n : ℕ}

section HighDegrees

variable (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))

include hX

/-- **Lemma (4.7)** (p. 198) for `G = ℤ/m` and a pair, all coefficients: if `Hⁱ(X, A; M) = 0` for
`i > n`, then (4.3) is an isomorphism for `r > n` and an epimorphism for `r > n - 1`. -/
theorem lemma_III_4_7_cyclic_pair (r : ℕ) :
    (n < r → Function.Bijective (display_III_4_3_cyclic_pair m M A r)) ∧
      (n < r + 1 → Function.Surjective (display_III_4_3_cyclic_pair m M A r)) :=
  cyclic_high_degree m M A hX r

/-- **Proposition (4.8)** (p. 199) for `G = ℤ/m` and a pair, all coefficients: if
`Hⁱ(X, A; M) = 0` for `i > n`, then the canonical map from `Hʳ_G(X, A; M)` to the colimit of the
multiplications by `t` is an isomorphism for `r > n` and an epimorphism for `r > n - 1`. -/
theorem proposition_III_4_8_cyclic_pair (r : ℕ) :
    (n < r → Function.Bijective (toCyclicLocalized m M A r)) ∧
      (n < r + 1 → Function.Surjective (toCyclicLocalized m M A r)) :=
  cyclic_high_degree_localization m M A hX r

end HighDegrees

section Restriction

variable [T2Space X] (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))
  (htaut : IsBorelTautSubset M (singularIsotropy m X M))
  (htaut' : IsBorelTautSubset M (restrictPart A (singularIsotropy m X M)))
  (hfin : IsFiniteInvertibleType m M (subMulActionCompl (singularIsotropy m X M)))

include hX htaut htaut' hfin

/-- **Proposition (4.9)** (p. 199) for `G = ℤ/m` and a pair, coefficients in a module `M ≠ 0` over a
ring with `p = 0`, `p` prime. The set `F` consists of the points whose isotropy group has an order
divisible by `p`. Let `F ⊆ X` and `F ∩ A ⊆ A` be taut, let `X ∖ F` be of finite type for the family
`𝔉`, and let `Hⁱ(X, A; M) = 0` for `i > n`. Then the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for `r > n` and an epimorphism for
`r > n - 1`. -/
theorem proposition_III_4_9_cyclic_pair_prime {p : ℕ} (hp : p.Prime) (hK : (p : K) = 0)
    [Nontrivial M] (r : ℕ) :
    (n < r → Function.Bijective (pairRestrict M (singularIsotropy m X M) A r)) ∧
      (n < r + 1 → Function.Surjective (pairRestrict M (singularIsotropy m X M) A r)) :=
  cyclic_restriction_prime m M hp hK A hX htaut htaut' hfin r

variable (hK : ∀ H : Subgroup (Cg m), IsInvertibleOn m M H → IsUnit (Nat.card H : K))

include hK

/-- **Proposition (4.9)** (p. 199) for `G = ℤ/m` and a pair, general coefficients, injectivity: the
restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is injective for `r > n`. The orders of the groups
in `𝔉` are supposed to be units of `K`; see `display_III_4_9_ring` for the choice of `K`. -/
theorem proposition_III_4_9_cyclic_pair_injective (r : ℕ) (hr : n < r) :
    Function.Injective (pairRestrict M (singularIsotropy m X M) A r) :=
  (cyclic_restriction m hK A hX (isClosed_singularIsotropy m M) htaut htaut' hfin r).1 hr

/-- **Proposition (4.9)** (p. 199) for `G = ℤ/m` and a pair, general coefficients: if the
multiplication by `t` is injective on `H^k_G(F, F ∩ A; M)` for `k ≥ r`, then the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for `r > n` and an epimorphism for
`r > n - 1`. -/
theorem proposition_III_4_9_cyclic_pair_torsionFree (r : ℕ)
    (hF : ∀ k, r ≤ k → Function.Injective
      (display_III_4_3_cyclic_pair m M (restrictPart (singularIsotropy m X M) A) k)) :
    (n < r → Function.Bijective (pairRestrict M (singularIsotropy m X M) A r)) ∧
      (n < r + 1 → Function.Surjective (pairRestrict M (singularIsotropy m X M) A r)) :=
  have h := cyclic_restriction m hK A hX (isClosed_singularIsotropy m M) htaut htaut' hfin r
  ⟨fun hr ↦ ⟨h.1 hr, h.2 (by omega) hF⟩, fun hr ↦ h.2 hr hF⟩

/-- **Proposition (4.9)** (p. 199) for `G = ℤ/m` and a pair, general coefficients: if also
`Hⁱ(F, F ∩ A; M) = 0` for `i > n`, then the restriction `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an
isomorphism for `r > n`. -/
theorem proposition_III_4_9_cyclic_pair_vanishing
    (hF : ∀ i, n < i → Subsingleton (R M (pair
      (restrictPart (singularIsotropy m X M) A : Set (singularIsotropy m X M))) i))
    (r : ℕ) (hr : n < r) :
    Function.Bijective (pairRestrict M (singularIsotropy m X M) A r) :=
  cyclic_restriction_of_vanishing m hK A hX (isClosed_singularIsotropy m M) htaut htaut' hfin
    hF r hr

end Restriction

/-- **The choice of the ring** in (4.9): every abelian group `M` is a module over the centre `K` of
its endomorphism ring, and an integer that acts bijectively on `M` is a unit of `K`. -/
theorem display_III_4_9_ring (M : Type) [AddCommGroup M] (n : ℕ)
    (h : Function.Bijective fun x : M ↦ n • x) :
    IsUnit (n : Subring.center (AddMonoid.End M)) :=
  isUnit_natCast_center M n h

end TomDieck

module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CirclePeriodicity

/-!
# Chapter III, Section 4. (4.3), (4.4), (4.7) and (4.8) for pairs of circle spaces

T. tom Dieck, *Transformation Groups*, III, pp. 198–199, for `G = S¹`, an `S¹`-space `X` with an
invariant subset `A`, and singular cohomology with coefficients in a module `M` over a commutative
ring `K`. The group `Hʳ_G(X, A; M)` is the cohomology of the pair `(X_G, A_G)` of Borel constructions
with Milnor's countable join `ES¹`. For `A = ∅` one obtains the statements for a space, and the book
remarks on p. 199 that the results hold for pairs. In the Gysin sequence (4.4) the group
`Hⁱ_G((X, A) × SV)` is replaced by the isomorphic group `Hⁱ(X, A)`, see (4.5) and (4.6).
-/

@[expose] public section

noncomputable section

open TopComb TopComb.CirclePeriodicity
open TopComb.PairLocalization (R rel)
open TopComb.RelativeDouble (pair)

namespace TomDieck

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {X : Type} [TopologicalSpace X]
  [MulAction Circle X] (A : SubMulAction Circle X)

/-- **Display (4.3)** (p. 198) for `G = S¹` and a pair: the multiplication by `t`,
`Hʳ_G(X, A; M) → Hʳ⁺²_G(X, A; M)`. -/
abbrev display_III_4_3_circle_pair (r : ℕ) :
    R M (CirclePeriodicity.borelPair A) r →ₗ[K] R M (CirclePeriodicity.borelPair A) (r + 2) :=
  mulT M A r

variable [ContinuousSMul Circle X]

/-- **Display (4.4)** (p. 198) for `G = S¹` and a pair, all coefficients: there is a long exact
sequence `⋯ → Hʳ_G(X, A) → Hʳ⁺²_G(X, A) → Hʳ⁺²(X, A) → Hʳ⁺¹_G(X, A) → ⋯` whose first map is the
multiplication by `t`. The second map `π` is the restriction to the fibre: followed by the
isomorphism `H*(X, A) ≅ H*(ES¹ × X, ES¹ × A)` it is induced by the orbit map. -/
theorem display_III_4_4_circle_pair :
    (∀ n, Function.Bijective (rel M (totalProj (A : Set X)) n)) ∧
    ∃ (π : ∀ n, R M (CirclePeriodicity.borelPair A) n →ₗ[K] R M (pair (A : Set X)) n)
      (ψ : ∀ n, R M (pair (A : Set X)) (n + 1) →ₗ[K] R M (CirclePeriodicity.borelPair A) n),
      (∀ n x, rel M (totalProj (A : Set X)) n (π n x) =
        CircleNumeration.relProj M (total A) n x) ∧
      (∀ n, Function.Exact (display_III_4_3_circle_pair M A n) (π (n + 2))) ∧
      (∀ n, Function.Exact (π (n + 1)) (ψ n)) ∧
      (∀ n, Function.Exact (ψ n) (display_III_4_3_circle_pair M A n)) ∧
      ∀ n < 2, Function.Injective (π n) :=
  ⟨bijective_totalProj M (A : Set X), exists_gysin M A⟩

variable {n : ℕ} (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))

include hX

/-- **Lemma (4.7)** (p. 198) for `G = S¹` and a pair, all coefficients: if `Hⁱ(X, A; M) = 0` for
`i > n`, then (4.3) is an isomorphism for `r > n - 1` and an epimorphism for `r > n - 2`. -/
theorem lemma_III_4_7_circle_pair (r : ℕ) :
    (n < r + 1 → Function.Bijective (display_III_4_3_circle_pair M A r)) ∧
      (n < r + 2 → Function.Surjective (display_III_4_3_circle_pair M A r)) :=
  high_degree M A hX r

/-- **Proposition (4.8)** (p. 199) for `G = S¹` and a pair, all coefficients: if
`Hⁱ(X, A; M) = 0` for `i > n`, then the canonical map from `Hʳ_G(X, A; M)` to the colimit of the
multiplications by `t` is an isomorphism for `r > n - 1` and an epimorphism for `r > n - 2`. -/
theorem proposition_III_4_8_circle_pair (r : ℕ) :
    (n < r + 1 → Function.Bijective (toLocalized M A r)) ∧
      (n < r + 2 → Function.Surjective (toLocalized M A r)) :=
  high_degree_localization M A hX r

end TomDieck

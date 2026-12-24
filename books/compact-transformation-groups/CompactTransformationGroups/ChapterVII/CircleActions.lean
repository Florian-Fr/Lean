module

public import TopComb.BorelCech.CircleFixedDuality
public import TopComb.BorelCech.CircleOrbitSpace

/-!
# Chapter VII, Sections 1 and 6: the cohomology of `X_G` for the circle group

Bredon, *Introduction to Compact Transformation Groups*, Proposition VII.1.1, the exact sequences
(1.2) and (1.3) (p. 371), Theorems VII.1.5 and VII.1.6 (p. 374), Theorem VII.6.1, Lemmas VII.6.2
(p. 401) and VII.6.3 (p. 402), for `G = S¹` (Mathlib's `Circle`) and rational coefficients. The
circle acts continuously on a paracompact Hausdorff space `X`. In Theorems VII.1.5, VII.1.6 and
VII.6.1 the orbit space `X*` is finitistic (`hB`), as in the book; Proposition VII.1.1, the exact
sequences and the two lemmas of Section 6 do not need an assumption on `X*`. The number of orbit
types is not restricted. "Rational coefficients" are modules `M` over a commutative `ℚ`-algebra `R`;
the case of the book is `M = R = ℚ`. The space `X` lies in the universe of the circle. For groups of
prime order see `CompactTransformationGroups.ChapterVII.CechBorel` and
`CompactTransformationGroups.ChapterVII.DualitySpaces`.

* `Ȟⁿ_G(X, A; M)`, the book's `Ȟⁿ(X_G, A_G; M)`, is `TopComb.BorelCech.cohomology Circle X A M n`,
  the Čech cohomology of the pair `(EG ×_G X, EG ×_G A)` for Milnor's join `EG`. It agrees with
  the cohomology of the spaces `X ×_G E_G^N` of the book in the degrees `n < N`
  (`TopComb.BorelCech.bijective_toStage`).
* `H^*(BS¹; R)` is `TopComb.BorelCech.classifyingCohomology Circle R`; `TopComb.BorelCech.act` is
  its action on `Ȟ_G^*(X, A; M)`.
* `F` is the fixed set, as a `G`-space `TopComb.CechBorel.fixedSub Circle X`, with the subset
  `A ∩ F = Subtype.val ⁻¹' A`. A closed invariant subset `A` is a `SubMulAction Circle X` with
  `IsClosed (A : Set X)`.
* `X* = X/G` is `MulAction.orbitRel.Quotient Circle X`; the set `A* ∪ F` of the book is the image of
  `A ∪ F` in `X*`.
* `(X, A)` is totally nonhomologous to zero (p. 373), `TopComb.BorelCech.TotallyNonhomologous`, if
  the restriction `fibreMap : Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` to the fibre is onto for all `n`.
* In Section 6 the coefficients are a field `K`; `PairGroup K X A n` is `Ȟⁿ(X, A; K)`, and
  `IsPoincareDualityPair K X A n` says that `(X, A)` is a Poincaré duality pair over `K` of formal
  dimension `n` (p. 400).

The results:

* Proposition VII.1.1: `proposition_VII_1_1_circle`.
* (1.2) and (1.3): `equation_VII_1_2_circle`, `equation_VII_1_3_circle`.
* Theorem VII.1.5: `theorem_VII_1_5_circle`, `theorem_VII_1_5_circle_injective`.
* Theorem VII.1.6: `theorem_VII_1_6_circle`.
* Theorem VII.6.1: `theorem_VII_6_1_circle`.
* Lemmas VII.6.2 and VII.6.3: `lemma_VII_6_2_circle`, `lemma_VII_6_3_circle`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.BorelCech
open scoped Pointwise

namespace CompactTransformationGroups

universe v

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]
  (hB : Finitistic (orbitRel.Quotient Circle X))

/-- **Proposition VII.1.1 for `G = S¹`** (p. 371). Let the circle act on `X`, and let `A ⊆ X` be
closed and invariant. Then the projection `X_G → X*` induces an isomorphism
`φ^* : Ȟⁿ(X*, A* ∪ F; M) → Ȟⁿ_G(X, A ∪ F; M)` for all `n` and rational coefficients `M`.

As in the book, the proof uses the mapping theorem of Vietoris and Begle
(`TopComb.Cech.vietorisBegle_bijective`). -/
theorem proposition_VII_1_1_circle {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R)
    {A : SubMulAction Circle X} (hA : IsClosed (A : Set X)) (n : ℕ) :
    IsIso (fromOrbits Circle ((A : Set X) ∪ fixedPoints Circle X) M n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_fromOrbits_circle_union M hA rfl n)

/-- **The exact sequence (1.3) for `G = S¹`** (p. 371). Let the circle act on `X`, let `A ⊆ X` be
closed and invariant, and let `M` be rational coefficients. The sequence
`0 → Ȟ⁰(X*, A* ∪ F; M) → ⋯ → Ȟⁿ(X*, A* ∪ F; M) → Ȟⁿ_G(X, A; M) → Ȟⁿ_G(F, A ∩ F; M) →
Ȟⁿ⁺¹(X*, A* ∪ F; M) → ⋯` is exact.

Its maps are `i^* = orbitProjection`, induced by the projection `(X_G, A_G) → (X*, A* ∪ F)`,
`j^* = fixedRestriction`, the restriction to `F`, and `δ^* = circleConnecting`, the connecting
map of the triple `(X, A ∪ F, A)` up to the isomorphism of Proposition VII.1.1 and excision. They
are linear over `H^*(BG; R)`, the connecting map up to the sign `(−1)^q` for classes of degree `q`;
`circleAct` is the action on `Ȟ^*(X*, A* ∪ F; M)` that Proposition VII.1.1 gives. -/
theorem equation_VII_1_3_circle {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R)
    {A : SubMulAction Circle X} (hA : IsClosed (A : Set X)) {S : Set X}
    (hS : (A : Set X) ∪ fixedPoints Circle X = S) (hAS : (A : Set X) ⊆ S) :
    Function.Injective (orbitProjection (G := Circle) hAS M 0).hom ∧
      (∀ n,
        Function.Exact (orbitProjection (G := Circle) hAS M n).hom
          (fixedRestriction (G := Circle) (A : Set X) M n).hom ∧
        Function.Exact (fixedRestriction (G := Circle) (A : Set X) M n).hom
          (circleConnecting M hA hS n) ∧
        Function.Exact (circleConnecting M hA hS n)
          (orbitProjection (G := Circle) hAS M (n + 1)).hom) ∧
      ∀ {q r n : ℕ} (h : q + r = n) (a : classifyingCohomology Circle R q),
        (∀ x, (orbitProjection (G := Circle) hAS M n).hom
            (circleAct M hA hS h a x) =
          act h a ((orbitProjection (G := Circle) hAS M r).hom x)) ∧
        (∀ x, (fixedRestriction (G := Circle) (A : Set X) M n).hom (act h a x) =
          act h a ((fixedRestriction (G := Circle) (A : Set X) M r).hom x)) ∧
        ∀ y, circleConnecting M hA hS n (act h a y) = (-1 : R) ^ q •
          circleAct M hA hS (by omega) a
            (circleConnecting M hA hS r y) :=
  ⟨(exact_circle_sequence M hA hS hAS).1, (exact_circle_sequence M hA hS hAS).2,
    fun h a => circle_sequence_act M hA hS hAS h (by omega) a⟩

/-- **The exact sequence (1.2) for `G = S¹`** (p. 371), the case `A = ∅` of (1.3): for a circle
action and rational coefficients `M`,
`0 → Ȟ⁰(X*, F; M) → ⋯ → Ȟⁿ(X*, F; M) → Ȟⁿ_G(X; M) → Ȟⁿ_G(F; M) → Ȟⁿ⁺¹(X*, F; M) → ⋯` is exact, and
its maps `i^*`, `j^*`, `δ^*` are linear over `H^*(BG; R)`, the connecting map up to the sign
`(−1)^q` for classes of degree `q`. -/
theorem equation_VII_1_2_circle {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R) :
    let i (n : ℕ) :=
      (orbitProjection (G := Circle) (Set.empty_subset (fixedPoints Circle X)) M n).hom
    let j (n : ℕ) := (fixedRestriction (G := Circle) (∅ : Set X) M n).hom
    let δ (n : ℕ) := circleConnecting (A := (⊥ : SubMulAction Circle X)) M isClosed_empty
      (Set.empty_union (fixedPoints Circle X)) n
    Function.Injective (i 0) ∧
      (∀ n, Function.Exact (i n) (j n) ∧ Function.Exact (j n) (δ n) ∧
        Function.Exact (δ n) (i (n + 1))) ∧
      ∀ {q r n : ℕ} (h : q + r = n) (a : classifyingCohomology Circle R q),
        (∀ x, i n (circleAct (A := (⊥ : SubMulAction Circle X)) M isClosed_empty
            (Set.empty_union _) h a x) = act h a (i r x)) ∧
        (∀ x, j n (act h a x) = act h a (j r x)) ∧
        ∀ y, δ n (act h a y) = (-1 : R) ^ q •
          circleAct (A := (⊥ : SubMulAction Circle X)) M isClosed_empty
            (Set.empty_union _) (by omega) a (δ r y) :=
  equation_VII_1_3_circle M (A := ⊥) isClosed_empty (Set.empty_union _)
    (Set.empty_subset _)

variable {A : SubMulAction Circle X} (hA : IsClosed (A : Set X))

include hB hA

/-- **Theorem VII.1.5 for `G = S¹`, first part** (p. 374). Let the circle act on `X` with finitistic
orbit space, let `A ⊆ X` be closed and invariant, and suppose that `Ȟⁱ(X, A; M) = 0` for `i > n`,
with rational coefficients `M`. Then `j^* : Ȟᵏ_G(X, A; M) → Ȟᵏ_G(F, A ∩ F; M)` is an isomorphism for
`k > n`. The assumptions of the book that `X` is finitistic and that the number of orbit types is
finite are not needed. -/
theorem theorem_VII_1_5_circle {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R) (n : ℕ)
    (hn : ∀ i > n, Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i)) (k : ℕ)
    (hk : n < k) : IsIso (fixedRestriction (G := Circle) (A : Set X) M k) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_fixedRestriction_circle hB hA M hn hk)

/-- **Theorem VII.1.5 for `G = S¹`, second part** (p. 374). Let the circle act on `X` with
finitistic orbit space, let `A ⊆ X` be closed and invariant, and suppose that `Ȟⁱ(X, A; M) = 0` for
`i > n`, with rational coefficients `M`. If `(X, A)` is totally nonhomologous to zero, then `j^*` is
a monomorphism for all `k`, so that the sequence
`0 → Ȟᵏ_G(X, A; M) → Ȟᵏ_G(F, A ∩ F; M) → Ȟᵏ⁺¹(X*, A* ∪ F; M) → 0` is exact. -/
theorem theorem_VII_1_5_circle_injective {R : Type v} [CommRing R] [Algebra ℚ R]
    (M : ModuleCat.{v} R) (n : ℕ)
    (hn : ∀ i > n, Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i))
    (hT : TotallyNonhomologous Circle (A : Set X) M) (k : ℕ) :
    Function.Injective (fixedRestriction (G := Circle) (A : Set X) M k).hom ∧
      Function.Exact (fixedRestriction (G := Circle) (A : Set X) M k).hom
        (circleConnecting M hA rfl k) ∧
      Function.Surjective (circleConnecting M hA rfl k) := by
  have hj := injective_fixedRestriction_circle hB hA M hn hT
  refine ⟨hj k, exact_circleFixed₂ hB hA rfl M k, fun y =>
    (exact_circleFixed₃ hB hA rfl M Set.subset_union_left k y).1 (hj (k + 1) ?_)⟩
  rw [(exact_circleFixed₁ hB hA rfl M Set.subset_union_left (k + 1)).apply_apply_eq_zero,
    map_zero]

/-- **Theorem VII.1.6 for `G = S¹`** (p. 374). Let the circle act on `X` with finitistic orbit
space, let `A ⊆ X` be closed and invariant, let `M` be a vector space over a field `K` of
characteristic zero, for example `M = K = ℚ`, and suppose that `∑ rk Ȟⁱ(X, A; M) < ∞`. Then the
following statements are equivalent:

(a) `(X, A)` is totally nonhomologous to zero;

(b) `G` acts trivially on `Ȟ^*(X, A; M)`, and every class of `Ȟ^*(X, A; M)` is the restriction of a
class of `Ȟ_G^*(X, A; M)`;

(c) `∑ rk Ȟⁱ(X, A; M) = ∑ rk Ȟⁱ(F, A ∩ F; M)`.

In the book the second condition of (b) is that the spectral sequence
`E₂^{s,t} = H^s(BG; Ȟ^t(X, A)) ⟹ Ȟ_G^{s+t}(X, A)` degenerates; it is stated here in terms of the
classes that lift, as in `theorem_VII_1_6`. The first condition of (b) holds for every action of the
connected group `S¹`. Ranks are `rankENat` in `ℕ∞`, and the sums are over all degrees. The
assumptions of the book that `X` is finitistic and that the number of orbit types is finite are not
needed. -/
theorem theorem_VII_1_6_circle {K : Type v} [Field K] [Algebra ℚ K] (M : ModuleCat.{v} K)
    (hsum : ∑' i, rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i) < ⊤) :
    List.TFAE [
      TotallyNonhomologous Circle (A : Set X) M,
      (∀ (g : Circle) (n : ℕ), smulCohomologyMap M n (smul_coe_subset A) g = 𝟙 _) ∧
        ∀ (n : ℕ) (y : Cech.cohomology PUnit.{1} X (A : Set X) M n),
          ∃ x : BorelCech.cohomology Circle X (A : Set X) M n,
            (fibreMap (G := Circle) (A : Set X) M n).hom x = y,
      ∑' i, rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i) =
        ∑' i, rankENat K (Cech.cohomology PUnit.{1} (CechBorel.fixedSub Circle X)
          (Subtype.val ⁻¹' (A : Set X)) M i)] := by
  tfae_have 1 → 2 := fun hT =>
    ⟨fun g n => smulCohomologyMap_eq_one_of_joined M n _ (PathConnectedSpace.joined 1 g), hT⟩
  tfae_have 2 → 1 := fun h => h.2
  tfae_have 3 ↔ 1 := tsum_rankENat_fixed_circle_eq_iff hB hA M hsum
  tfae_finish

omit hB hA

section Duality

variable {K : Type} [Field K] {n : ℕ} (hP : IsPoincareDualityPair K X (A : Set X) n)
  (hT : TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{0, 0} K))

include hP hT

include hB in
/-- **Theorem VII.6.1 for `G = S¹`** (p. 401). Let the circle act on `X` with finitistic orbit
space, let `(X, A)`, `A` invariant, be a Poincaré duality pair of formal dimension `n` over a field
`K` of characteristic zero, for example `K = ℚ`, and suppose that `X` is totally nonhomologous to
zero in `X_G` over `K`. Let `F₀` be the component of a point `x` of `F`. Then `F₀` is open in `F`,
and `(F₀, F₀ ∩ A)` is a Poincaré duality pair over `K` of a formal dimension `r ≤ n`, and `n − r` is
even. If `r = n`, then `F` is connected, and the restrictions `Ȟ^*(X; K) → Ȟ^*(F; K)` and
`Ȟ^*(X, A; K) → Ȟ^*(F, F ∩ A; K)` are isomorphisms.

In the book `X` and `X/S¹` are finitistic; the assumption that `X` is finitistic is not needed
here. -/
theorem theorem_VII_6_1_circle [Algebra ℚ K] (x : CechBorel.fixedSub Circle X) :
    IsClopen (connectedComponent x) ∧ ∃ r ≤ n,
      IsPoincareDualityPair K (connectedComponent x)
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' (A : Set X))) r ∧ Even (n - r) ∧
      (r = n → ConnectedSpace (CechBorel.fixedSub Circle X) ∧ ∀ i,
        Function.Bijective (relMap (k := K) (X := CechBorel.fixedSub Circle X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' (∅ : Set X))) i) ∧
        Function.Bijective (relMap (k := K) (X := CechBorel.fixedSub Circle X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' (A : Set X))) i)) :=
  isPoincareDualityPair_fixedPoints_circle hB hP hT x

/-- **Lemma VII.6.2 for `G = S¹`** (p. 401). Let the circle act on `X`, and let `(X, A)`, `A`
invariant, be a Poincaré duality pair over the field `K`. If `X` is totally nonhomologous to zero in
`X_G`, then `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`. No assumption on the orbit
space or on the characteristic of `K` is needed. -/
theorem lemma_VII_6_2_circle :
    TotallyNonhomologous Circle (A : Set X) (Smith.fieldCoeff.{0, 0} K) :=
  totallyNonhomologous_circle_pair hP hT

/-- **Lemma VII.6.3 for `G = S¹`** (p. 402). Let the circle act on `X`, let `(X, A)`, `A` invariant,
be a Poincaré duality pair over the field `K` of formal dimension `n`, and suppose that `X` is
totally nonhomologous to zero in `X_G`. Let `φ : Ȟ^*(X, A; K) → Ȟ_G^*(X, A; K)` be a cohomology
extension of the fibre, that is, a linear section of the restriction to the fibre, let `x ∈ F`, and
let `∑ tⁱ φ(aᵢ)` be a homogeneous element with `a₀ ≠ 0` and `d = deg a₀ < n`, so that
`deg aᵢ = d − 2i`. Then there is an element `α ∈ Ȟ_G^*(X, {x}; K)` of positive degree with
`0 ≠ i^*(α) ∈ Ȟ^*(X, {x}; K)` such that `0 ≠ α ∑ tⁱ φ(aᵢ)`.

This is the statement of the book without the factor `s` (p. 401, the case `p = 0`). Here
`tⁱ = circlePow K i` for the generator `t` of `H²(BS¹; K)`, and `circleSum φ d a` is the sum
`∑ tⁱ φ(aᵢ)`. -/
theorem lemma_VII_6_3_circle (φ : ∀ i, PairGroup K X (A : Set X) i →ₗ[K]
      BorelCech.cohomology Circle X (A : Set X) (Smith.fieldCoeff.{0, 0} K) i)
    (hφ : ∀ i a, (fibreMap (G := Circle) (A : Set X) _ i).hom (φ i a) = a)
    (x : fixedPoints Circle X) {d : ℕ} (hd : d < n)
    (a : ∀ i, PairGroup K X (A : Set X) (d - 2 * i)) (ha : a 0 ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + d = n)
      (α : BorelCech.cohomology Circle X ({x.1} : Set X) (Smith.fieldCoeff.{0, 0} K) j),
      (fibreMap (G := Circle) ({x.1} : Set X) _ j).hom α ≠ 0 ∧
      BorelCech.cup (Smith.smulPairing K _) (Set.subset_union_right (s := {x.1})) h α
        (circleSum φ d a) ≠ 0 :=
  exists_circle_class_vanishing_at_point hP hT φ hφ x hd a ha

end Duality

end CompactTransformationGroups

module

public import TopComb.Homology.RelativeSuspension
public import TopComb.GCW.SuspensionIso

/-!
# Chapter II, Section 3: the suspension of pairs

T. tom Dieck, *Transformation Groups*, Section II.3, pp. 113–114. The external homology product
with the canonical class `z ∈ H₁(I, ∂I)` is the map
`σ_z : Hₚ(Y, Q) → Hₚ₊₁((I, ∂I) × (Y, Q))`, `(I, ∂I) × (Y, Q) = (I × Y, ∂I × Y ∪ I × Q)`
(`TopComb.RelativeSuspension.suspension`), built from the prism operator of the homotopy
`(t, y) ↦ (t, y)` from the bottom end to the top end of the cylinder. The items are stated for the
first factor `(I, ∂I)` and this class `z`, the case the book uses; a pair is a space `Y` with a
subset `Q`, homology is singular homology with coefficients in an object `R` of an abelian
category with coproducts.

* (3.6): the boundary formula `∂(z × c) = ∂z × c - z × ∂c = i₁ c - i₀ c - z × ∂c`, on chains, and
  on absolute classes;
* (3.7): for a triple `S ⊆ Q ⊆ Y`, the boundary of the triple
  `(I × Y, ∂I × Y ∪ I × Q, ∂I × Y ∪ I × S)` after `σ_z` is `-σ_z` after the boundary of the triple
  `(Y, Q, S)` (the sign `(-1)ᵐ` with `m = 1`);
* p. 114: `σ_z` is an isomorphism (the suspension isomorphism), for every pair;
* (3.8), for a discrete group `G`: for a relative `G`-complex `(X, A)` with cylinder
  `(X*, A*) = (I, ∂I) × (X, A)` (`TopComb.RelGCWComplex.cylinder`), `σ_z` followed by the inclusion
  `(I × Xₙ, ∂I × Xₙ ∪ I × Xₙ₋₁) ⊆ (X*ₙ₊₁, X*ₙ)` (`TopComb.RelGCWComplex.cellularSuspension`)
  anticommutes with the cellular differentials, so `(-1)ⁿ i_* σ_z` is a chain map
  `C_*(X, A) → C_{*+1}(X*, A*)`.
* (3.9) The signed map gives an equivariant isomorphism in each degree. Its inverse induces
  suspension of cochains by precomposition, hence the suspension isomorphism on cohomology.
  The inclusion in (3.8) is an excision isomorphism by stretching collars of the two ends
  (`TopComb.RelGCWComplex.isIso_suspPairMap`).
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TopComb TopComb.RelativeSuspension

universe w v u

variable {Y : TopCat.{w}} (Q : Set Y) {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A]
  [Abelian A] (R : A)

/-- **Display II(3.6), on chains** (p. 113), for the factor `(I, ∂I)` and the class `z`: if `c` is
a chain of `Y` whose boundary is a chain `c'` of `Q`, the boundary of the chain `z × c` of `I × Y`
is the chain `i₁ c - i₀ c - z × c'` of `∂I × Y ∪ I × Q`. -/
theorem display_II_3_6 {B : A} (p : ℕ) {j : ℕ} (hj : (ComplexShape.down ℕ).next p = j)
    (c : B ⟶ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R).X p)
    (c' : B ⟶ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R).X j)
    (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).hom R).f j =
      c ≫ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R).d p j) :
    (c ≫ (topChain Q R).f p - c ≫ (botChain Q R).f p + c' ≫ (prismBase Q R).hom j p) ≫
        (SSet.chainComplexMap (TopPair.toSSetPair.obj (pair Q)).hom R).f p =
      (-(c ≫ (prism Q R).hom p (p + 1))) ≫
        ((TopPair.toSSetPair.obj (pair Q)).right.chainComplex R).d (p + 1) p :=
  chain_formula Q R p hj c c' hc

/-- **Display II(3.6), on absolute classes** (p. 113): for `a ∈ Hₚ(Y)` with image `[a]` in
`Hₚ(Y, Q)`, the boundary of `z × [a]` in `Hₚ(∂I × Y ∪ I × Q)` is `i₁ a - i₀ a`. -/
theorem display_II_3_6_homology (p : ℕ) :
    (TopPair.ofSubset Q).singularHomologyπ R p ≫ suspension Q R p ≫
        (pair Q).singularHomologyδ R (p + 1) p =
      HomologicalComplex.homologyMap (topChain Q R) p -
        HomologicalComplex.homologyMap (botChain Q R) p :=
  singularHomologyπ_suspension_δ Q R p

/-- **Display II(3.7)** (p. 114), for the factor `(I, ∂I)` and the class `z`: for `S ⊆ Q ⊆ Y`, the
boundary of the triple `(I × Y, ∂I × Y ∪ I × Q, ∂I × Y ∪ I × S)` after `σ_z` is `-σ_z` (of the
pair `(Q, S)`, followed by the inclusion) after the boundary of the triple `(Y, Q, S)`. -/
theorem display_II_3_7 {S : Set Y} (hSQ : S ⊆ Q) (p : ℕ) :
    suspension Q R (p + 1) ≫ (outerTriple hSQ).singularHomologyδ R (p + 2) (p + 1) rfl =
      -((innerTriple hSQ).singularHomologyδ R (p + 1) p rfl ≫
        TopPair.singularHomologyMap (innerIso hSQ) R p ≫ suspension (subQ Q S) R p ≫
          TopPair.singularHomologyMap (innerIncl hSQ) R (p + 1)) :=
  suspension_comp_outerTriple_δ R hSQ p

/-- **p. 114: the suspension isomorphism.** `σ_z : Hₚ(Y, Q) → Hₚ₊₁((I, ∂I) × (Y, Q))` is an
isomorphism, for every pair `(Y, Q)`. -/
theorem display_II_3_8_suspension (p : ℕ) : IsIso (suspension Q R p) :=
  isIso_suspension Q R p

section Cellular

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex G C D)
  (R : Type) [CommRing R]

/-- **Display II(3.8)** (p. 114), for discrete `G`: the composite
`Cₙ₊₁(X, A) → Cₙ₊₂(X*, A*) → Cₙ₊₁(X*, A*)` of the suspension of cellular chains and the
differential of the cylinder is minus the composite of the differential of `(X, A)` and the
suspension. The cellular chains are those of the classical CW structures with the same skeleta
(`TopComb.RelGCWComplex.toRelCWComplex`). -/
theorem display_II_3_8 (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    K.cellularSuspension R (n + 1) ≫
        TauCeti.cellularDifferential {p : GCyl X | p.2 ∈ C} (ModuleCat.of R R) (n + 1) =
      -(TauCeti.cellularDifferential C (ModuleCat.of R R) n ≫ K.cellularSuspension R n) :=
  K.cellularSuspension_d R n

/-- **Display II(3.8)** (p. 114). For discrete `G`, the signed maps `(-1)ⁿ i_* σ_z` are
equivariant isomorphisms commuting with the cellular differentials. -/
theorem display_II_3_8_signed (n : ℕ) :
    (K.signedCellularSuspensionIso R (n + 1)).hom ≫
        (K.cylinder.cellularChains R).d (n + 2) (n + 1) =
      (K.cellularChains R).d (n + 1) n ≫ (K.signedCellularSuspensionIso R n).hom :=
  K.signedCellularSuspensionIso_d R n

/-- **Display II(3.9)** (p. 114). For discrete `G`, the suspension gives
`𝔥ⁿ_G(X, A; M) ≅ 𝔥ⁿ⁺¹_G(X*, A*; M)` in every degree. -/
theorem display_II_3_9 (M : Rep R G) (n : ℕ) :
    Nonempty (K.cellularCohomology R M n ≅ K.cylinder.cellularCohomology R M (n + 1)) :=
  ⟨K.cellularCohomologySuspensionIso R M n⟩

end Cellular

end TomDieck

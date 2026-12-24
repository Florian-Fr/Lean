module

public import TopComb.EulerCharacteristicBundles.BundleFormula
public import TopComb.EulerCharacteristicBundles.BundleRetracts
public import TopComb.EulerCharacteristicBundles.Compactification
public import TopComb.EulerCharacteristicBundles.ProductFormula

/-!
# Chapter II, Section 8: bundles of retracts and their Euler characteristics

T. tom Dieck, *Transformation Groups*, II (8.13), Exercises 2, 3 and 4, p. 160.

* The Euler characteristic of a compact pair is defined by the ranks of integral Čech cohomology
  (`TopComb.Cech.eulerChar`); for Euclidean neighbourhood retracts Čech and singular cohomology
  agree. "`χ` is defined" is `TopComb.Cech.CohomologyFG`: the cohomology groups are finitely
  generated and vanish in large degrees.
* For a compact Hausdorff space `X` and a closed subspace `A` the cohomology of `X ∖ A` with compact
  support is the cohomology of the pair consisting of the one-point compactification of `X ∖ A` and
  the point at infinity.
* In Exercise 4 the map over `Y ∖ B` is a fibre bundle with a compact Lie group as structure group,
  given by a principal bundle which extends to a compact equivariant retract over `Y`.
-/

@[expose] public section

open Set TopComb MulAction Topology TopologicalSpace

namespace TomDieck

universe u

/-- **Exercise 2** of II (8.13) (p. 160). If `X` is a compact ENR, then `χ(X)` is defined: the
integral cohomology groups of `X` are finitely generated and vanish in large degrees, `χ(X)` is the
alternating sum of their ranks, and it is also the alternating sum of the dimensions of the
cohomology groups with coefficients in the field `𝔽_p`, for every prime `p`. -/
theorem exercise_II_8_13_2 {X : Type u} [TopologicalSpace X] [CompactSpace X] (hX : IsENR X) :
    Cech.CohomologyFG X ∅ Cech.intCoeff.{u} ∧
    (∃ N, ∀ n, N ≤ n → Cech.eulerChar X ∅ = ∑ j ∈ Finset.range n,
      (-1) ^ j * (Module.finrank ℤ (Cech.cohomology PUnit.{1} X ∅ Cech.intCoeff.{u} j) : ℤ)) ∧
    ∀ (p : ℕ) [Fact p.Prime], Cech.eulerChar X ∅ = gradedEulerChar (ZMod p)
      (fun j => (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  obtain ⟨N, hN⟩ := hX.cohomologyFG.2
  exact ⟨hX.cohomologyFG, ⟨N + 1, fun n hn => Cech.eulerChar_eq_sum n fun j hj =>
    hN j (Nat.lt_of_succ_le (hn.trans hj))⟩, fun p _ => Cech.eulerChar_eq_mod p hX.cohomologyFG⟩

/-- **Exercise 2** of II (8.13) (p. 160), in singular cohomology: `χ(X)` is the alternating sum of
the ranks of the singular cohomology groups of the compact ENR `X`. -/
theorem exercise_II_8_13_2_singular {X : Type} [TopologicalSpace X] (hX : IsENR X) :
    Cech.eulerChar X ∅ = ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank ℤ
      ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (Cech.intCoeff.{0}) j) : ℤ) :=
  hX.eulerChar_eq_singular

/-- **Exercise 4** of II (8.13) (p. 160), the product formula, for bundles with compact structure
group. Let `F : (X, A) → (Y, B)` be a map of compact pairs with `A = F⁻¹(B)`. Suppose that over
`Y ∖ B` the map `F` is the bundle with typical fibre `Z` associated with a principal `W`-bundle,
where `W` is a compact Lie group and `Z` a compact `W`-ENR. The principal bundle is given by a
compact `W`-ENR `V`, a closed `W`-subspace `V₀` which is a `W`-ENR and off which `W` acts freely,
and a map `β : V → Y` with `β⁻¹(B) = V₀` whose fibres off `B` are the orbits in `V ∖ V₀`; the
associated bundle by a map `α : V × Z → X` over `Y` whose fibres off `A` are the orbits in
`(V ∖ V₀) × Z`. Then `χ(X, A) = χ(Z) χ(Y, B)`. -/
theorem exercise_II_8_13_4 {W V Z X Y : Type u} [Group W] [TopologicalSpace W] [CompactSpace W]
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) [TopologicalSpace V] [CompactSpace V]
    [MulAction W V] [TopologicalSpace Z] [CompactSpace Z] [MulAction W Z] (hV : IsGENR W V)
    (hZ : IsGENR W Z) (V₀ : SubMulAction W V) (hV₀ : IsClosed (V₀ : Set V)) (hV₀E : IsGENR W V₀)
    (hfree : ∀ v ∉ V₀, ∀ w : W, w • v = v → w = 1) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (F : C(X, Y)) {A : Set X}
    {B : Set Y} (hB : IsClosed B) (hA : A = F ⁻¹' B) (β : C(V, Y)) (α : C(V × Z, X))
    (hβα : ∀ x, F (α x) = β x.1) (hβ₀ : β ⁻¹' B = V₀) (hβ : ∀ (w : W) v, β (w • v) = β v)
    (hα : ∀ (w : W) x, α (w • x) = α x) (hβs : ∀ y ∉ B, ∃ v, β v = y)
    (hαs : ∀ x ∉ A, ∃ z, α z = x) (hβi : ∀ v ∉ V₀, ∀ v', β v' = β v → ∃ w : W, w • v' = v)
    (hαi : ∀ x : V × Z, x.1 ∉ V₀ → ∀ x', α x' = α x → ∃ w : W, w • x' = x) :
    Cech.eulerChar X A = Cech.eulerChar Z ∅ * Cech.eulerChar Y B := by
  subst hA
  exact IsGENR.eulerChar_of_associatedBundle hW hV hZ V₀ hV₀ hV₀E hfree F hB β α hβα hβ₀ hβ hα
    hβs hαs hβi hαi

/-- **Exercise 4** of II (8.13) (p. 160), the product formula, for the trivial bundle
`X = Y × Z → Y` of compact ENRs and a closed subspace `B` of `Y` which is an ENR. -/
theorem exercise_II_8_13_4_product {Y Z : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] (hY : IsENR Y) (hZ : IsENR Z) {B : Set Y}
    (hBc : IsClosed B) (hB : IsENR B) :
    Cech.eulerChar (Y × Z) (Prod.fst ⁻¹' B) = Cech.eulerChar Z ∅ * Cech.eulerChar Y B := by
  rw [show (Prod.fst ⁻¹' B : Set (Y × Z)) = B ×ˢ univ from prod_univ.symm,
    (IsENR.eulerChar_prod_pair hY hZ hBc hB).2, mul_comm]

/-- **Exercise 4** of II (8.13) (p. 160), the Euler characteristic with compact support: for a
compact ENR `X` and a closed subspace `A` which is an ENR, `χ_c(X ∖ A)` exists and equals
`χ(X, A)`, also when it is computed with coefficients in the field `𝔽_p`. -/
theorem exercise_II_8_13_4_compactSupport {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (hX : IsENR X) {A : Set X} (hAc : IsClosed A) (hA : IsENR A) :
    Cech.CohomologyFG (OnePoint ↥Aᶜ) {OnePoint.infty} Cech.intCoeff.{u} ∧
    Cech.eulerChar X A = Cech.eulerChar (OnePoint ↥Aᶜ) {OnePoint.infty} ∧
    ∀ (p : ℕ) [Fact p.Prime], Cech.eulerChar X A = gradedEulerChar (ZMod p) (fun j =>
      (Cech.cohomology PUnit.{1} (OnePoint ↥Aᶜ) {OnePoint.infty}
        (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have := hX.metrizableSpace
  have h := (Cech.cohomologyFG_compactification_iff hAc).2 (hX.cohomologyFG_pair hAc hA)
  exact ⟨h, Cech.eulerChar_compactification hAc, fun p _ =>
    (Cech.eulerChar_compactification hAc).trans (Cech.eulerChar_eq_mod p h)⟩

/-- **Exercise 3** of II (8.13) (p. 160). Let `E → B` be a fibre bundle with typical fibre `F`. If
`F` and `B` are ENRs, then `E` is an ENR. -/
theorem exercise_II_8_13_3 {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] {p : E → B} (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet)
    (hF : IsENR F) (hB : IsENR B) : IsENR E :=
  .of_isFiberBundle hp hF hB

end TomDieck

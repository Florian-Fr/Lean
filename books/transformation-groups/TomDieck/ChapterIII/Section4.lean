module

public import TopComb.Cohomology.BorelGysin
public import TopComb.Cohomology.BorelTrivialAction
public import TopComb.Cohomology.CyclicClassifyingSpace
public import TopComb.Cohomology.RotationCircle

/-!
# Chapter III, Section 4: Borel cohomology for cyclic groups

tom Dieck, *Transformation Groups*, III.4: the display (4.1) (p. 197): for a cyclic group
`H ≅ ℤ/k`, the reduced cohomology `H̃*(BH; M)` vanishes exactly when multiplication by `k` is an
isomorphism of the coefficient group `M`; the Gysin sequence (4.4) (p. 198); the display (4.5)
(p. 198), `H*_G(X × SV) ≅ H*((X × SV)/G)`; and the Künneth count (4.19) (p. 201). `BH` is
Milnor's classifying space `TauCeti.classifyingSpace H`, `X_G` the Borel construction of the
vendored PaperLib, and cohomology is singular cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti TopComb

namespace TomDieck

/-- **Display (4.1)** (p. 197): for a finite cyclic group `H` of order `k` and an abelian group
`M`, `H̃*(BH; M) = 0` (that is, `Hⁱ(BH; M) = 0` for all `i > 0`) if and only if multiplication
by `k` is an isomorphism of `M`. -/
theorem display_III_4_1 {H : Type} [CommGroup H] [Fintype H] [IsCyclic H] (M : Type)
    [AddCommGroup M] :
    (∀ i, 0 < i → Subsingleton ((TopCat.of (classifyingSpace H)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) i)) ↔
      Function.Bijective fun x : M => (Nat.card H : ℤ) • x :=
  subsingleton_classifyingSpace_singularCohomology_pos_iff ℤ M

section Gysin

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

attribute [local instance] borelContinuousConstSMul

/-- **Display (4.4)** (p. 198), the Gysin sequence: for a complex representation `V` of `G` with
`dim_ℝ V = r ≥ 2`, a field `k` and a `k`-module `M`, there is a Thom class `t` (Display (1.10))
whose Euler class `e ∈ Hʳ_G(X; k)` makes

`Hⁿ_G(X × V₀) --ψ--> Hᵖ_G(X) --(⌣ e)--> Hᵖ⁺ʳ_G(X) --pr^*--> Hᵖ⁺ʳ_G(X × V₀)`, `n + 1 = p + r`,

exact at `Hᵖ_G(X)` and at `Hᵖ⁺ʳ_G(X)`, where `V₀ = V ∖ {0}` and `ψ` is the connecting map of the
pair `(V × X, V₀ × X)` followed by the inverse of the Thom isomorphism. In the book `G ⊆ S¹`,
`V = ℂ`, `r = 2`, `e = t` acts through `H*(BG)`, and `SV` is the unit circle. -/
theorem display_III_4_4 (k : Type) [Field k] (hV : 1 ≤ Module.finrank ℂ V) :
    ∃ (t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) (Module.finrank ℝ V))
      (ht : ∀ (M : ModuleCat.{0} k) (p m : ℕ) (h : p + Module.finrank ℝ V = m),
        Function.Bijective (borelThomMap M t p m h)),
      ∀ (M : ModuleCat.{0} k) (n p : ℕ) (hn : n + 1 = p + Module.finrank ℝ V),
        Function.Exact (borelGysinMap M (ht M) n p hn) (borelEulerCup M t p (n + 1) hn.symm) ∧
          Function.Exact (borelEulerCup M t p (n + 1) hn.symm)
            (borelGysinRestrict (V := V) M (n + 1)) := by
  obtain ⟨t, ht⟩ := exists_bijective_borelThom (G := G) (X := X) k hV
  exact ⟨t, ht, fun M n p hn ↦ ⟨exact_borelGysinMap_borelEulerCup M (ht M) n p hn,
    exact_borelEulerCup_borelGysinRestrict M (ht M) p (n + 1) hn.symm⟩⟩

end Gysin

section Free

open RotationCircle

variable {m : ℕ} [NeZero m] {X : Type} [TopologicalSpace X]
  [MulAction (Multiplicative (ZMod m)) X] [ContinuousConstSMul (Multiplicative (ZMod m)) X]
  [T2Space X] [LocallyCompactSpace X]

/-- **Display (4.5)** (p. 198): for `G = ℤ/m` acting on `SV`, the unit circle of `V = ℂ`, by the
`m`-th roots of unity (`TopComb.RotationCircle m`), the diagonal action on `X × SV` is free and
`H*_G(X × SV) ≅ H*((X × SV)/G)`, induced by the projection `(X × SV)_G → (X × SV)/G`. Stated for
a locally compact Hausdorff `G`-space `X` and coefficients in a field `k`. -/
theorem display_III_4_5 (k : Type) [Field k] (n : ℕ) :
    (∀ (g : Multiplicative (ZMod m)) (y : X × RotationCircle m), g • y = y → g = 1) ∧
      Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom (AlgebraicTopology.borelQuotientProj
          (isQuotientCoveringMap_prod (m := m) (X := X)))) n) :=
  ⟨fun g y h => eq_one_of_smul_eq m g y.2 (congrArg Prod.snd h),
    bijective_borelCohomology_prod k n⟩

end Free

section Kunneth

variable (p : ℕ) [Fact p.Prime] {F : Type} [TopologicalSpace F]
  [MulAction (Multiplicative (ZMod p)) F]

/-- **Display (4.19)** (p. 201), `p ≠ 0`: for `G = ℤ/p` acting trivially on `F` (in the book
`F = X^G`) and `K = 𝔽_p`, the Künneth theorem gives
`dim Hᵏ_G(F) = ∑_{i ≤ k} dim Hⁱ(F)`; when `Hⁱ(F) = 0` for `i > k`, the right side is
`dim ⨁ᵢ Hⁱ(F)`. Stated for single spaces (`A = ∅`), with `Hⁱ(F; 𝔽_p)` finite-dimensional for
`i ≤ k`. -/
theorem display_III_4_19 (hF : ∀ (g : Multiplicative (ZMod p)) (x : F), g • x = x) (k : ℕ)
    (hfin : ∀ i ≤ k, FiniteDimensional (ZMod p) ((TopCat.of F).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) i)) :
    Module.finrank (ZMod p)
        ((TopCat.of (AlgebraicTopology.borelSpace (Multiplicative (ZMod p)) F)).singularCohomology
          (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) k) =
      ∑ i ∈ Finset.range (k + 1), Module.finrank (ZMod p) ((TopCat.of F).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) i) :=
  finrank_borelCohomology_trivial_zmod p hF k hfin

end Kunneth

end TomDieck

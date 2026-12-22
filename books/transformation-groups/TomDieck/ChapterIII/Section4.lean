module

public import TopComb.Cohomology.BorelCyclicLocalization
public import TopComb.Cohomology.BorelGysin
public import TopComb.Cohomology.BorelLocalizationCyclic
public import TopComb.Cohomology.BorelTrivialAction
public import TopComb.Cohomology.CyclicClassifyingSpace
public import TopComb.Cohomology.RotationCircle

/-!
# Chapter III, Section 4: Borel cohomology for cyclic groups

This section of tom Dieck, *Transformation Groups*, treats cyclic Borel cohomology. The display
(4.1) characterizes vanishing of the reduced cohomology of `BH` for finite cyclic `H`. We give
the localization theorem (4.2) for `ℤ/p`, cup product (4.3), the Gysin sequence (4.4), the
comparison with cohomology of the free quotient (4.5), high-degree periodicity, localization
and restriction to fixed points (4.7)–(4.9), and the Künneth count (4.19). Here `BH` is Milnor's
classifying space `TauCeti.classifyingSpace H`, `X_G` is the Borel construction of the vendored
PaperLib, and cohomology is singular cohomology.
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

section Localization

open CyclicCohomologyRing

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} {X : Type} [TopologicalSpace X] [T2Space X]
  [MulAction (Multiplicative (ZMod p)) X] [ContinuousConstSMul (Multiplicative (ZMod p)) X]

/-- **Theorem (4.2)** (p. 198), for `G = ℤ/p` and coefficients in `K = 𝔽_p`: let
`t ∈ H²(BG; 𝔽_p)` be nonzero and `S = {1, t, t², …}`. Then `𝔉(S)` consists of the trivial group
(the book: `𝔉 = 𝔉(S)`, and `FX = X^G`), and if `X ∖ X^G` is of finite `S`-type and `X^G` is taut,
the inclusion `X^G → X` induces `S⁻¹H*_G(X; M) ≅ S⁻¹H*_G(X^G; M)` for every `𝔽_p`-module `M`.
Stated for single spaces (`A = ∅`), a Hausdorff `G`-space `X` with `X^G` taut and `X ∖ X^G` of
finite `S`-type in the sense of (3.2), and the elementwise form of `S⁻¹` of (3.6) (the book:
pairs of finite-dimensional `G`-complexes of finite orbit type, `G = ℤ/m` and any `M`). -/
theorem theorem_III_4_2 (ht : t ≠ 0) (M : ModuleCat.{0} (ZMod p))
    (htaut : IsBorelTaut M (fixedSetSubMulAction (Multiplicative (ZMod p)) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Multiplicative (ZMod p)) X))) :
    (∀ H : Subgroup (Multiplicative (ZMod p)),
      H ∈ borelFamily (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} ↔ H = ⊥) ∧
    IsBorelLocalIso M {a | BorelClass.Powers ⟨2, t⟩ a}
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Multiplicative (ZMod p)) X)) :=
  ⟨borelFamily_powers_zmod p ht, borelLocalization_fixedPoints_zmod p M htaut hfin⟩

end Localization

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

section HighDegrees

open AlgebraicTopology CyclicCohomologyRing
open TopComb.BorelCyclicDegrees (toLocalized)

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
  [MulAction (Multiplicative (ZMod p)) X]

/-- **Display (4.3)** (p. 198) for `G = ℤ/p`, `K = 𝔽_p`: left cup product by the pullback of
`t ∈ H²(BG; K)` along the projection `X_G → BG`. -/
abbrev display_III_4_3 (t : Coh p 2) (r : ℕ) :
    borelCohomology (Multiplicative (ZMod p)) X (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p)
      (ModuleCat.of (ZMod p) (ZMod p)) r →ₗ[ZMod p]
    borelCohomology (Multiplicative (ZMod p)) X (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p)
      (ModuleCat.of (ZMod p) (ZMod p)) (r + 2) :=
  borelCupAction (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) 2 r (r + 2) (add_comm _ _) t

variable [ContinuousConstSMul (Multiplicative (ZMod p)) X] {n : ℕ}
  (hX : ∀ i, n < i → Subsingleton ((TopCat.of X).singularCohomology
    (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) i))
  {t : Coh p 2} (ht : t ≠ 0)

include hX ht

/-- **Lemma (4.7)** (p. 198), `G = ℤ/p`, `K = 𝔽_p`. If `Hⁱ(X; K)` vanishes above degree `n`,
then (4.3) for any nonzero `t` is bijective for `r > n` and surjective for `r ≥ n`. -/
theorem lemma_III_4_7 (r : ℕ) :
    (n < r → Function.Bijective (display_III_4_3 p X t r)) ∧
      (n ≤ r → Function.Surjective (display_III_4_3 p X t r)) :=
  BorelCyclicDegrees.high_degree p X hX ht r

/-- **Proposition (4.8)** (p. 199), `G = ℤ/p`, `K = 𝔽_p`. For `S` the powers of `t`, the map
`Hʳ_G(X) → (S⁻¹H*_G(X))ʳ` is bijective above degree `n` and surjective from degree `n` on.
The target is the direct limit under (4.3) in degrees `r, r+2, r+4, …`. -/
theorem proposition_III_4_8 (r : ℕ) :
    (n < r → Function.Bijective (toLocalized p X t r)) ∧
      (n ≤ r → Function.Surjective (toLocalized p X t r)) :=
  BorelCyclicDegrees.high_degree_localization p X hX ht r

/-- **Proposition (4.9)** (p. 199), `G = ℤ/p`, `K = 𝔽_p`. The restriction
`Hʳ_G(X) → Hʳ_G(X^G)` is bijective for `r > n` and surjective for `r ≥ n`. As in (4.2) we take
single Hausdorff spaces and assume tautness of `X^G` and finite `S`-type of its complement. -/
theorem proposition_III_4_9 [T2Space X]
    (htaut : IsBorelTaut (ModuleCat.of (ZMod p) (ZMod p))
      (fixedSetSubMulAction (Multiplicative (ZMod p)) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Multiplicative (ZMod p)) X))) (r : ℕ) :
    (n < r → Function.Bijective (BorelCyclicDegrees.fixedRestriction p X r)) ∧
      (n ≤ r → Function.Surjective (BorelCyclicDegrees.fixedRestriction p X r)) :=
  BorelCyclicDegrees.high_degree_fixed p X hX ht htaut hfin r

end HighDegrees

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

module

public import TopComb.WreathSquareSpectral.RestrictionDimensions
public import ConfigurationSpacesModTwo.Section3Spectral

/-!
# Section 3.3: the morphism (30) and the comparison of the second pages

All coefficients are in `𝔽₂`. The inclusion `S^{d-1} → S^∞` induces the map (29) from
`(X × X) ×_{ℤ/2} S^{d-1}` to `(X × X) ×_{ℤ/2} S^∞` and the morphism (30) of bundles over
`ℝP^{d-1} → ℝP^∞`. The induced morphism of the Serre spectral sequences, from the one over `ℝP^∞`
to the one over `ℝP^{d-1}`, is `restrictionMap X (d - 1)`, and `E₂^{r,s}(id)` is
`restrictionPageMap X (d - 1) r s`.

The space `X` is an arbitrary space, and `d ≥ 1`; for `d = 1` the base `ℝP⁰` is a point. In the
columns `r ≥ d` the terms `E₂^{r,s}(d)` are zero. So `E₂^{r,s}(id)` is a monomorphism there exactly
when `E₂^{r,s}(∞) = 0`; the statement on monomorphisms is given for `r ≤ d - 1`.
-/

@[expose] public section

open TopComb TopComb.Height TopComb.WreathSquareSpectral TopComb.Examples
open TopComb.WreathSquareSpectral.IsAssociatedBundle (SecondPage singularProj)
open CategoryTheory Module

namespace ConfigurationSpacesModTwo

variable (X : Type) [TopologicalSpace X]

/-- **The morphism (30)**: the map (29) is a map over the inclusion `ℝP^{d-1} → ℝP^∞`. -/
theorem equation_30 (d : ℕ) (w : WreathSquare X (d - 1)) :
    InfiniteWreathSquare.toProjective X (InfiniteWreathSquare.ofFinite X (d - 1) w) =
      InfiniteSphere.ofProjective (d - 1) (WreathSquare.toProjective X (d - 1) w) :=
  toProjective_ofFinite X (d - 1) w

/-- **The morphism of spectral sequences** is given by the composition with the map (29): the
element of `E_m^{r,s}(∞)`, `m ≥ 1`, that is represented by a cochain `x` of the total space is
mapped to the element represented by the composition of `x` with (29). -/
theorem morphism_of_spectral_sequences (d m : ℕ) (hm : 1 ≤ m) (r s n : ℕ) (h : r + s = n)
    (x : filteredCochains (ZMod 2) (singularProj (InfiniteWreathSquare.toProjective X)) m r n) :
    ((restrictionMap X (d - 1)).hom m (by exact_mod_cast hm)).f ((r : ℤ), (s : ℤ))
        (filteredPageClass (ZMod 2) (singularProj (InfiniteWreathSquare.toProjective X)) m hm
          r s n h x) =
      filteredPageClass (ZMod 2) (singularProj (WreathSquare.toProjective X (d - 1))) m hm r s n h
        (bundlePull (InfiniteWreathSquare.ofFinite X (d - 1))
          (InfiniteSphere.ofProjective (d - 1)) (toProjective_ofFinite X (d - 1)) m r n x) :=
  baseChangeMap_filteredPageClass _ _ _ m hm r s n h x

/-- **The homomorphisms `E₂^{r,s}(id) : E₂^{r,s}(∞) → E₂^{r,s}(d)`** are isomorphisms for
`r < d - 1`, monomorphisms for `r = d - 1`, and for `r > d - 1` the target `E₂^{r,s}(d)` is zero. In
particular they are epimorphisms for `r ≠ d - 1`. -/
theorem comparison_of_second_pages {d : ℕ} (hd : 1 ≤ d) (r s : ℕ) :
    (r < d - 1 → Function.Bijective (restrictionPageMap X (d - 1) r s)) ∧
    (r ≤ d - 1 → Function.Injective (restrictionPageMap X (d - 1) r s)) ∧
    (d ≤ r → Subsingleton (SecondPage (WreathSquare.toProjective X (d - 1)) r s)) ∧
    (r ≠ d - 1 → Function.Surjective (restrictionPageMap X (d - 1) r s)) :=
  ⟨fun hr ↦ bijective_restrictionMap X hr s, fun hr ↦ injective_restrictionMap X hr s,
    fun hr ↦ subsingleton_finitePage X (d - 1) (by omega) s,
    fun hr ↦ surjective_restrictionMap X hr s⟩

/-- In the columns `r ≥ d` the homomorphism `E₂^{r,0}(id)` is not injective if `X` is nonempty: its
source is isomorphic to `H⁰(X; 𝔽₂)`, and its target is zero. -/
theorem comparison_high_columns [Nonempty X] {d r : ℕ} (hd : 1 ≤ d) (hr : d ≤ r) :
    ¬ Function.Injective (restrictionPageMap X (d - 1) r 0) :=
  not_injective_restrictionMap X (by omega)

/-- **The number `b(d, X)`** for the row `s`; it does not depend on `d`. With
`hᵢ = rank Hⁱ(X; 𝔽₂)` it is the sum of the products `hᵢ hⱼ` over `0 ≤ i < j`, `i + j = s`, and for
even `s` the number `(h² - h) / 2` with `h = h_{s/2}` is added. -/
noncomputable def comparisonRank (s : ℕ) : ℕ :=
  (∑ x ∈ Finset.antidiagonal s with x.1 < x.2,
      finrank (ZMod 2) (H X x.1) * finrank (ZMod 2) (H X x.2)) +
    if Even s then (finrank (ZMod 2) (H X (s / 2)) ^ 2 - finrank (ZMod 2) (H X (s / 2))) / 2 else 0

/-- **The column `r = d - 1`**: `E₂^{d-1,s}(d) ≅ E₂^{d-1,s}(∞) ⊕ 𝔽₂^{b(d,X)}` for `d ≥ 1` and a
space `X` with finite dimensional groups `Hⁱ(X; 𝔽₂)`. -/
theorem comparison_last_column [∀ i, Module.Finite (ZMod 2) (H X i)] {d : ℕ} (_ : 1 ≤ d) (s : ℕ) :
    Nonempty (SecondPage (WreathSquare.toProjective X (d - 1)) (d - 1) s ≃ₗ[ZMod 2]
      SecondPage (InfiniteWreathSquare.toProjective X) (d - 1) s ×
        (Fin (comparisonRank X s) → ZMod 2)) :=
  nonempty_topColumn_equiv_pi X (d - 1) s

/-- **Corollary 3.5 by comparison.** Theorem 3.4 and the morphism (30) imply that the Serre spectral
sequence of the bundle over `ℝP^{d-1}` collapses at the term `E₂`: the columns `r < d - 1` are
images of the columns over `ℝP^∞`, and the differentials that start in the columns `r ≥ d - 1` have
the target zero. -/
theorem corollary_3_5_by_comparison (d : ℕ) : Collapses (WreathSquare.toProjective X (d - 1)) :=
  collapses_of_degenerates (degenerates_of_restrictionMap X (d - 1) (theorem_3_4 X).1)

end ConfigurationSpacesModTwo

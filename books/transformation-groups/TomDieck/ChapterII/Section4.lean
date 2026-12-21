module

public import TopComb.EquivariantHomotopy.NormMap

/-!
# Chapter II, Section 4: the classification theorem of Hopf

T. tom Dieck, *Transformation Groups*, Section II.4, p. 123: the norm homomorphism
`N : Hom(M₁, M₂) → Hom_W(M₁, M₂)`, `N f = Σ_w w f w⁻¹`, for a finite group `W` and
`ℤW`-modules `M₁`, `M₂` (`TopComb.normMap`), and its Lemma (4.5). A `ℤW`-module is an abelian group
with a distributive action of `W`; `Hom` are the additive maps, `Hom_W` the equivariant ones.
-/

@[expose] public section

namespace TomDieck

open TopComb

variable {W : Type*} [Group W] [Fintype W]
  {M₀ M₁ M₂ M₃ : Type*} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [DistribMulAction W M₀] [DistribMulAction W M₁] [DistribMulAction W M₂] [DistribMulAction W M₃]

/-- **Lemma II(4.5)(i)** (p. 123). If `u` and `v` are `ℤW`-linear, then `N(u f v) = u N(f) v`. -/
theorem lemma_II_4_5_i (u : M₂ →+[W] M₃) (f : M₁ →+ M₂) (v : M₀ →+[W] M₁) :
    ∀ x, normMap W ((u : M₂ →+ M₃).comp (f.comp (v : M₀ →+ M₁))) x = u (normMap W f (v x)) :=
  normMap_comp_comp u f v

/-- **Lemma II(4.5)(ii)** (p. 123). If `M₁` is a free `ℤW`-module, then `N` is surjective. The
free module is given by a `ℤ`-basis `e` indexed by `W × ι` on which `W` acts by
`w e(w', i) = e(w w', i)` (the basis `{w b_i}` of a free `ℤW`-module with basis `(b_i)`). -/
theorem lemma_II_4_5_ii {ι : Type*} (e : Module.Basis (W × ι) ℤ M₁)
    (he : ∀ (w w' : W) (i : ι), w • e (w', i) = e (w * w', i)) :
    Function.Surjective (normMap W : (M₁ →+ M₂) → (M₁ →+[W] M₂)) :=
  fun φ ↦ normMap_surjective e he φ

end TomDieck

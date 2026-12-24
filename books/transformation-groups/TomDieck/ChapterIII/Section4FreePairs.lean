module

public import TopComb.Cohomology.RotationCircle
public import TopComb.FreeCyclicOrbits.FreeOrbitPairs

/-!
# Chapter III, Section 4. Display (4.5) for finite groups

T. tom Dieck, *Transformation Groups*, III (4.5), p. 198: `Hⁱ_G(X × SV) ≅ Hⁱ((X × SV)/G)`, since
`SV` is a free `G`-space. We state it for `G = ℤ/m` acting on the unit circle `SV` of `V = ℂ` by the
`m`-th roots of unity, for pairs of `G`-spaces and coefficients in any module, without conditions
on the spaces. More generally `G` can be a finite group and `SV` a free Hausdorff `G`-space. For
`G = S¹` see `TomDieck.ChapterIII.Section4CircleMore`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.FreeOrbits AlgebraicTopology
open TopComb.PairLocalization (rel)

namespace TomDieck

variable {R₀ : Type} [CommRing R₀] (M : ModuleCat.{0} R₀) {X : Type} [TopologicalSpace X]

/-- **Display (4.5)** (p. 198) for a finite group `G`, a pair `(X, A)` of `G`-spaces and a free
Hausdorff `G`-space `W`, for instance the unit sphere of a representation on which `G` acts freely:
the diagonal action on `X × W` is free, and the projection `(X × W)_G → (X × W)/G`,
`[e, x, w] ↦ [x, w]`, induces isomorphisms
`Hⁱ((X × W)/G, (A × W)/G; M) ≅ Hⁱ_G(X × W, A × W; M)`. -/
theorem display_III_4_5_finite_pair {G W : Type} [Group G] [Finite G] [TopologicalSpace W]
    [T2Space W] [MulAction G W] [ContinuousConstSMul G W]
    (hfree : ∀ (g : G) (w : W), g • w = w → g = 1) [MulAction G X] [ContinuousConstSMul G X]
    (A : SubMulAction G X) (i : ℕ) :
    (∀ (g : G) (y : X × W), g • y = y → g = 1) ∧
      Function.Bijective (rel M (orbitProj (FreeOrbits.prodLeft W A)
        (wandering_of_finite hfree).prodLeft) i) :=
  ⟨fun g y h ↦ hfree g y.2 (congrArg Prod.snd h),
    bijective_orbitProj_prodLeft M (wandering_of_finite hfree) A i⟩

section Cyclic

variable {m : ℕ} [NeZero m] [MulAction (Multiplicative (ZMod m)) X]
  [ContinuousConstSMul (Multiplicative (ZMod m)) X]

/-- **Display (4.5)** (p. 198) for `G = ℤ/m` and a pair `(X, A)` of `G`-spaces. Let `SV` be the unit
circle of `V = ℂ`, on which `G` acts by the `m`-th roots of unity. The diagonal action on `X × SV`
is free, and the projection `(X × SV)_G → (X × SV)/G` induces isomorphisms
`Hⁱ((X × SV)/G, (A × SV)/G; M) ≅ Hⁱ_G(X × SV, A × SV; M)`. -/
theorem display_III_4_5_cyclic_pair (A : SubMulAction (Multiplicative (ZMod m)) X) (i : ℕ) :
    (∀ (g : Multiplicative (ZMod m)) (y : X × RotationCircle m), g • y = y → g = 1) ∧
      Function.Bijective (rel M (orbitProj (FreeOrbits.prodLeft (RotationCircle m) A)
        (wandering_of_finite (RotationCircle.eq_one_of_smul_eq m)).prodLeft) i) :=
  display_III_4_5_finite_pair M (RotationCircle.eq_one_of_smul_eq m) A i

variable (m X) in
/-- **Display (4.5)** (p. 198) for `G = ℤ/m` and a single `G`-space `X`, with coefficients in any
module: the projection induces isomorphisms `Hⁱ((X × SV)/G; M) ≅ Hⁱ_G(X × SV; M)`. -/
theorem display_III_4_5_cyclic (i : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of R₀ R₀) (k := R₀) (M := M)
      (TopCat.ofHom (borelQuotientProj ((wandering_of_finite
        (RotationCircle.eq_one_of_smul_eq m)).prodLeft (X := X)).isQuotientCoveringMap)) i) :=
  bijective_quotientProj
    ((wandering_of_finite (RotationCircle.eq_one_of_smul_eq m)).prodLeft (X := X)) M i

end Cyclic

end TomDieck

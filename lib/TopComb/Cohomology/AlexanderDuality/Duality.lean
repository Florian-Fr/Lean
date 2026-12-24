module

public import TopComb.Cohomology.AlexanderDuality.CompactSupport
public import TopComb.Cohomology.PoincareDuality

@[expose] public section

/-!
# Alexander–Lefschetz duality in Čech cohomology

Let `Y` be a second countable `n`-manifold without boundary with a homological orientation, `Z` a
compact Hausdorff space, `j : Y → Z` an open embedding and `C = Z ∖ j(Y)`. For every abelian group
`F` and `p + q = n`, the composite of `Ȟ^p(Z, C; F) ≅ H^p_c(Y; F)` and the cap product with the
orientation is an isomorphism

`Ȟ^p(Z, C; F) ≅ H_q(Y; F)`

(`AlexanderDuality.duality`, `AlexanderDuality.bijective_duality`), and `Ȟ^p(Z, C; F) = 0` for
`p > n`. It is natural for open embeddings `i : U → Y`: the restriction
`Ȟ^p(Z, Z ∖ U; F) → Ȟ^p(Z, Z ∖ Y; F)` corresponds to `i_* : H_q(U; F) → H_q(Y; F)`
(`AlexanderDuality.duality_naturality`). Examples of `(Z, C)`:

* a compact oriented manifold `Z = M` and a closed set `C = A`: `Ȟ^p(M, A; F) ≅ H_q(M ∖ A; F)`
  (`AlexanderDuality.complDuality`), natural for inclusions of closed sets
  (`AlexanderDuality.complDuality_naturality`);
* a compact manifold with boundary `Z` and `C = ∂Z`;
* the one-point compactification `Z = Y ∪ {∞}` and `C = {∞}`.

If `Ȟ^p(M; F) = 0 = Ȟ^{p+1}(M; F)`, then `Ȟ^p(A; F) ≅ Ȟ^{p+1}(M, A; F) ≅ H_q(M ∖ A; F)` for
`p + 1 + q = n` (`AlexanderDuality.bijective_alexanderDuality`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti

namespace TopComb.AlexanderDuality

open Cech

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- The singular homology group `H_q(Y; F)`. -/
abbrev singularHomology (F : ModuleCat.{0} ℤ) (q : ℕ) (Y : TopCat.{0}) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj F).obj Y

/-- The homomorphism `f_* : H_q(X; F) → H_q(Y; F)`. -/
abbrev singularHomologyMap (F : ModuleCat.{0} ℤ) (q : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularHomology F q X ⟶ singularHomology F q Y :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj F).map f

section Duality

variable {Y E : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y]
  {n : ℕ} (o : HomologicalOrientation Y E n) (hn : finrank ℝ E = n) (F : ModuleCat.{0} ℤ)
  {Z : TopCat.{0}} [CompactSpace Z] [T2Space Z] {j : TopCat.of Y ⟶ Z} (hj : IsOpenEmbedding j)
  {C : Set Z} (hC : (range j)ᶜ = C) (p q : ℕ)

include hn in
omit [T2Space Y] [SecondCountableTopology Y] in
theorem isLocallyEuclidean_of_finrank_eq : IsLocallyEuclidean n Y :=
  isLocallyEuclidean_iff.2 fun x => hn ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x

/-- **The duality map** `Ȟ^p(Z, C; F) → H_q(Y; F)`, `p + q = n`, for an open embedding
`j : Y → Z` of an oriented `n`-manifold into a compact Hausdorff space with `Z ∖ j(Y) = C`. -/
def duality (h : p + q = n) :
    cohomology PUnit.{1} Z C F p ⟶ singularHomology F q (TopCat.of Y) :=
  toCompactSupport F p hj hC ≫ o.dualityMap hn F p q h

/-- **Alexander–Lefschetz duality**: for an open embedding `j : Y → Z` of a second countable
oriented `n`-manifold `Y` into a compact Hausdorff space `Z` with `Z ∖ j(Y) = C`, the duality map
`Ȟ^p(Z, C; F) → H_q(Y; F)`, `p + q = n`, is bijective. -/
theorem bijective_duality (h : p + q = n) :
    Function.Bijective (duality o hn F hj hC p q h) := by
  have h₁ := bijective_toCompactSupport F p hj hC (Y := TopCat.of Y)
    (isLocallyEuclidean_of_finrank_eq (Y := Y) hn)
  have h₂ := bijective_dualityMap o hn F p q h
  have e : ⇑(duality o hn F hj hC p q h) =
      ⇑(o.dualityMap hn F p q h) ∘ ⇑(toCompactSupport F p hj hC) := by
    funext x
    rw [duality, ConcreteCategory.comp_apply]
    rfl
  rw [e]
  exact h₂.comp h₁

include o hn hj hC in
/-- **Relative Čech cohomology above the dimension**: `Ȟ^p(Z, C; F) = 0` for `p > n` when
`Z ∖ C` is an oriented `n`-manifold. -/
theorem subsingleton_cohomology_of_lt (h : n < p) :
    Subsingleton (cohomology PUnit.{1} Z C F p) := by
  have h₁ := bijective_toCompactSupport F p hj hC (Y := TopCat.of Y)
    (isLocallyEuclidean_of_finrank_eq (Y := Y) hn)
  have := ModuleCat.subsingleton_of_isZero ((hasCompactSupportDuality o hn F).2 p h)
  exact h₁.1.subsingleton

omit [SecondCountableTopology Y] in
/-- **Naturality of duality for open embeddings**: for an open embedding `i : U → Y` with the
induced orientation on `U`, the restriction `Ȟ^p(Z, Z ∖ U; F) → Ȟ^p(Z, Z ∖ Y; F)` corresponds to
`i_* : H_q(U; F) → H_q(Y; F)`. -/
theorem duality_naturality {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    {i : C(U, Y)} (hi : IsOpenEmbedding i) (hij : IsOpenEmbedding (TopCat.ofHom i ≫ j))
    {D : Set Z} (hD : (range (TopCat.ofHom i ≫ j))ᶜ = D) (hCD : C ⊆ D) (h : p + q = n) :
    restrictMap F p hCD ≫ duality o hn F hj hC p q h =
      duality (o.comap hi) hn F hij hD p q h ≫ singularHomologyMap F q (TopCat.ofHom i) := by
  rw [duality, duality, ← Category.assoc,
    toCompactSupport_naturality F p (i := TopCat.ofHom i) hi hj hij hC hD hCD, Category.assoc,
    o.compactSupportCohomologyExtend_dualityMap hn F hi p q h, Category.assoc]

end Duality

end TopComb.AlexanderDuality

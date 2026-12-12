module

public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct

@[expose] public section

/-!
# Detecting cup products on a product by one homology class

For homology classes `x ∈ Hₚ(X; k)` and `y ∈ H_q(Y; k)` there is a class `z ∈ Hₙ(X × Y; k)`,
`n = p + q`, the homology cross product of `x` and `y`, such that
`⟨pr₁^* a ⌣ pr₂^* b, z⟩ = ⟨a, x⟩ ⟨b, y⟩` for `a ∈ Hᵖ(X)`, `b ∈ H^q(Y)`, and
`⟨pr₁^* a ⌣ pr₂^* b, z⟩ = 0` for classes of degrees `p' ≠ p`, `q'` with `p' + q' = n`
(`TopCat.exists_singularKronecker_singularCup_detect`). The proof follows Tau Ceti's
`TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul` and adds the vanishing statement,
from `TopCat.singularHomologyCross_comp_singularKronecker_singularCross_of_ne`.

Over `F₂` this gives the binomial theorem for heights at least `p` and `q`
(`Height.binomial_mono_ne_zero`): if `aᵖ ≠ 0` on `X`, `b^q ≠ 0` on `Y` and `C(p+q, p)` is odd, then
`(pr₁^* a + pr₂^* b)^{p+q} ≠ 0` on `X × Y`. Only the term `C(p+q, p) pr₁^* aᵖ ⌣ pr₂^* b^q` of the
binomial expansion pairs nontrivially with the cross product of classes detecting `aᵖ` and `b^q`;
no upper bound on the heights is needed.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open AlgebraicTopology

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

universe w
variable {k : Type w} [CommRing k] (X Y : TopCat.{w})

set_option maxHeartbeats 800000 in
/-- **Detection by the homology cross product.** The class `z` corresponding to the homology
cross product of `x` and `y` evaluates the cup product of pullbacks of classes of degrees `p`, `q`
as the product of the evaluations on `x` and `y`, and evaluates it to zero in other bidegrees. -/
theorem exists_singularKronecker_singularCup_detect {p q n : ℕ} (h : p + q = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) :
    ∃ z : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj (X ⊗ Y),
      (∀ (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
        (b : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q),
        (X ⊗ Y).singularKronecker k n ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p q n h
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) p a)
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) q b)) z =
        X.singularKronecker k p a x * Y.singularKronecker k q b y) ∧
      (∀ (p' q' : ℕ) (h' : p' + q' = n), p ≠ p' →
        ∀ (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p')
        (b : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q'),
        (X ⊗ Y).singularKronecker k n ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p' q' n h'
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) p' a)
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) q' b)) z = 0) := by
  let e := ((SSet.chainComplexFunctor (ModuleCat.{w} k)).map (λ_ (𝟙_ (ModuleCat.{w} k))).inv).app
    (toSSet.obj (X ⊗ Y))
  have hD : e ≫ (X ⊗ Y).alexanderWhitneyDiagonal
      (𝟙 (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))) =
      (X ⊗ Y).alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{w} k))).inv := by
    simp [e, TauCeti.alexanderWhitneyDiagonal_def]
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (homologyMap e n)).2
    (singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q n h (x ⊗ₜ y))
  refine ⟨z, fun a b => ?_, fun p' q' h' hp a b => ?_⟩
  · have hcup := TauCeti.ChainComplex.cup_precomp (k := k)
      ((X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))))
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom e p q n h
      (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) p a)
      (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) q b)
    rw [hD, ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
      ← TauCeti.singularCross_eq_singularCup] at hcup
    have hxy := ConcreteCategory.congr_hom
      (singularHomologyCross_comp_singularKronecker_singularCross
        (μ := (λ_ (𝟙_ (ModuleCat.{w} k))).hom) (k := k) X Y p q n h a b) (x ⊗ₜ y)
    simp only [ConcreteCategory.comp_apply, singularKronecker_def] at hxy
    rw [hcup, singularKronecker_def]
    refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e n _) _).trans ?_
    rw [ConcreteCategory.comp_apply, hz]
    refine hxy.trans ?_
    simp [ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, singularKronecker_def]
  · have hcup := TauCeti.ChainComplex.cup_precomp (k := k)
      ((X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))))
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom e p' q' n h'
      (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) p' a)
      (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) q' b)
    rw [hD, ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
      ← TauCeti.singularCross_eq_singularCup] at hcup
    have hxy := ConcreteCategory.congr_hom
      (singularHomologyCross_comp_singularKronecker_singularCross_of_ne
        (μ := (λ_ (𝟙_ (ModuleCat.{w} k))).hom) (k := k) X Y p q h h' hp a b) (x ⊗ₜ y)
    simp only [ConcreteCategory.comp_apply, singularKronecker_def] at hxy
    rw [hcup, singularKronecker_def]
    refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e n _) _).trans ?_
    rw [ConcreteCategory.comp_apply, hz]
    exact hxy

end TopCat

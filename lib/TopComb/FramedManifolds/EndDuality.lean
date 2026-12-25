module

public import TopComb.FramedManifolds.CapInjective
public import TopComb.FramedManifolds.IntegralModel

@[expose] public section

/-!
# The classes of a cylindrical end that extend

Let `M` be an oriented `(m + 1)`-manifold, `K ⊆ M` a compact set such that `U = M ∖ K` can be pushed
out of every compact set, and `k` a field. There is a class `z ∈ Hₘ(U; ℤ)`, the boundary of the
fundamental class, with the following property: if `p + q = m` and `a ∈ Hᵖ(U; k)` satisfies
`⟨a ⌣ b|U, z⟩ = 0` for all `b ∈ H^q(M; k)`, then `a` is the restriction of a class of `M`
(`TopComb.FramedManifolds.exists_endClass`).
-/

noncomputable section

open CategoryTheory Limits Module MonoidalCategory Set TauCeti Topology TopologicalSpace
  HomologicalComplex

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.FramedManifolds

set_option quotPrecheck false in
/-- The coefficients of the fundamental classes. -/
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

/-- **The Alexander–Whitney diagonal is natural in the coefficients** of the first factor. -/
theorem chainMap_comp_alexanderWhitneyDiagonal {C : Type*} [Category C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts.{0} C] (X : TopCat.{0})
    {T T' R R' S : C} (u : T ⟶ R ⊗ S) (u' : T' ⟶ R' ⊗ S) (e : T ⟶ T') (f : R ⟶ R')
    (h : e ≫ u' = u ≫ (f ⊗ₘ 𝟙 S)) :
    ((SSet.chainComplexFunctor C).map e).app (TopCat.toSSet.obj X) ≫ X.alexanderWhitneyDiagonal u' =
      X.alexanderWhitneyDiagonal u ≫ HomologicalComplex.tensorHom
        (((SSet.chainComplexFunctor C).map f).app (TopCat.toSSet.obj X)) (𝟙 _) := by
  ext n σ
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    TopCat.ιChainComplex_alexanderWhitneyDiagonal_f,
    TopCat.ιChainComplex_alexanderWhitneyDiagonal_f_assoc, reassoc_of% h, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine congrArg (u ≫ ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Category.assoc, HomologicalComplex.ι_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

section Coefficients

variable {k : Type} [CommRing k] {X Y : TopCat.{0}} {n p q : ℕ}

/-- The map on the cohomology of `Hom(-, F)` induced by a map of chain complexes. -/
def dualMap (F : ModuleCat.{0} ℤ) {A B : ChainComplex (ModuleCat.{0} ℤ) ℕ} (c : A ⟶ B) (n : ℕ) :
    (B.linearYonedaObj ℤ F).homology n ⟶ (A.linearYonedaObj ℤ F).homology n :=
  homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor ℤ F).map c.op) n

theorem dualMap_id (F : ModuleCat.{0} ℤ) (A : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    dualMap F (𝟙 A) n = 𝟙 _ := by
  simp only [dualMap, op_id, CategoryTheory.Functor.map_id]
  exact homologyMap_id _ n

theorem dualMap_comp (F : ModuleCat.{0} ℤ) {A B C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (c : A ⟶ B)
    (d : B ⟶ C) (n : ℕ) : dualMap F (c ≫ d) n = dualMap F d n ≫ dualMap F c n := by
  simp only [dualMap, op_comp, Functor.map_comp]
  exact homologyMap_comp _ _ n

theorem bijective_dualMap (F : ModuleCat.{0} ℤ) {A B : ChainComplex (ModuleCat.{0} ℤ) ℕ} (c : A ≅ B)
    (n : ℕ) : Function.Bijective (dualMap F c.hom n) := by
  have h₁ := dualMap_comp F c.hom c.inv n
  have h₂ := dualMap_comp F c.inv c.hom n
  rw [c.hom_inv_id, dualMap_id] at h₁
  rw [c.inv_hom_id, dualMap_id] at h₂
  refine ⟨Function.LeftInverse.injective (g := dualMap F c.inv n) fun x => ?_,
    Function.RightInverse.surjective (g := dualMap F c.inv n) fun x => ?_⟩
  · exact (ConcreteCategory.congr_hom h₂ x).symm
  · exact (ConcreteCategory.congr_hom h₁ x).symm

/-- The isomorphism of `ℤ` with the coefficients of the fundamental classes. -/
def liftIso : ModuleCat.of ℤ ℤ ≅ ℤ₀ := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso

/-- The isomorphism of the integral singular chains induced by the isomorphism of the
coefficients. -/
def liftChain (X : TopCat.{0}) : (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ) ≅
    (TopCat.toSSet.obj X).chainComplex ℤ₀ :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso liftIso).app (TopCat.toSSet.obj X)

/-- The change of the chain coefficients on cohomology. -/
def unlift (X : TopCat.{0}) (n : ℕ) : X.singularCohomology ℤ₀ ℤ (intCoeff k) n ⟶
    X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (intCoeff k) n :=
  dualMap (intCoeff k) (liftChain X).hom n

theorem bijective_unlift : Function.Bijective (unlift (k := k) X n) :=
  bijective_dualMap (intCoeff k) (liftChain X) n

theorem unlift_pullback (f : X ⟶ Y) (a : Y.singularCohomology ℤ₀ ℤ (intCoeff k) n) :
    unlift X n (TopCat.singularCohomologyMap f n a) =
      TopCat.singularCohomologyMap f n (unlift Y n a) := by
  have h₁ : (liftChain X).hom ≫ SSet.chainComplexMap (TopCat.toSSet.map f) ℤ₀ =
      SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) ≫ (liftChain Y).hom :=
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map liftIso.hom).naturality
      (TopCat.toSSet.map f)).symm
  have h₂ := (dualMap_comp (intCoeff k) _ _ n).symm.trans
    ((congrArg (fun φ => dualMap (intCoeff k) φ n) h₁).trans (dualMap_comp (intCoeff k) _ _ n))
  exact ConcreteCategory.congr_hom h₂ a

theorem unlift_cup (h : p + q = n) (a : X.singularCohomology ℤ₀ ℤ (intCoeff k) p)
    (b : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (intCoeff k) q) :
    unlift X n (X.singularCup ℤ (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ ℤ₀).inv (mulPairing k)
      p q n h a b) =
      X.singularCup ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv (mulPairing k) p q n h (unlift X p a) b := by
  have hu : liftIso.hom ≫ (ρ_ ℤ₀).inv =
      (λ_ (ModuleCat.of ℤ ℤ)).inv ≫ (liftIso.hom ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{0} ℤ))) := by
    have h₁ : (λ_ (ModuleCat.of ℤ ℤ)).inv = (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).inv := unitors_inv_equal
    have h₂ := rightUnitor_inv_naturality (C := ModuleCat.{0} ℤ) liftIso.hom
    rw [h₁]
    exact h₂.trans (congrArg _ (tensorHom_id _ _).symm)
  have hD : (liftChain X).hom ≫ X.alexanderWhitneyDiagonal (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ ℤ₀).inv =
      X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv ≫
        HomologicalComplex.tensorHom (liftChain X).hom (𝟙 _) :=
    chainMap_comp_alexanderWhitneyDiagonal X _ _ liftIso.hom liftIso.hom hu
  have h₁ := TauCeti.ChainComplex.cup_naturality (k := ℤ) (μ := mulPairing k)
    (X.alexanderWhitneyDiagonal (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ ℤ₀).inv)
    (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv) (liftChain X).hom
    (liftChain X).hom (𝟙 _) hD
    p q n h a b
  rw [singularCup_def, singularCup_def]
  refine h₁.symm.trans ?_
  exact congrArg (TauCeti.ChainComplex.cup ℤ (X.alexanderWhitneyDiagonal
    (λ_ (ModuleCat.of ℤ ℤ)).inv) (mulPairing k) p q n h (unlift X p a))
      (ConcreteCategory.congr_hom (dualMap_id (intCoeff k) _ q) b)

theorem kronecker_unlift (a : X.singularCohomology ℤ₀ ℤ (intCoeff k) n)
    (w : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj X) :
    X.singularKronecker ℤ n (unlift X n a) w =
      X.singularKronecker ℤ n a (homologyMap (liftChain X).hom n w) := by
  rw [TopCat.singularKronecker_def, TopCat.singularKronecker_def]
  exact ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.kronecker_naturality (k := ℤ) (liftChain X).hom n a) w

end Coefficients

section EndClass

variable {k : Type} [Field k] {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- The inclusion of a subspace as a map. -/
abbrev inclMap {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- **The classes of a cylindrical end that extend**: let `M` be an oriented `(m + 1)`-manifold and
`K` a compact set such that `U = M ∖ K` can be pushed out of every compact set by a homotopy of `M`
that preserves `U`. There is a class `z ∈ Hₘ(U; ℤ)` such that a class `a ∈ Hᵖ(U; k)` is the
restriction of a class of `M` if `⟨a ⌣ b|U, z⟩ = 0` for all `b ∈ H^q(M; k)`, `p + q = m`. -/
theorem exists_endClass (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (K : Compacts M) (hK : ∀ K' : Set M, IsCompact K' →
      ∃ (g : C(M, M)) (H : (ContinuousMap.id M).Homotopy g),
        (∀ t, ∀ x ∉ K, H (t, x) ∉ K) ∧ ∀ x ∉ K, g x ∉ K') {m : ℕ} (hm : m + 1 = n) :
    ∃ z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ((K : Set M)ᶜ : Set M)),
      ∀ {p q : ℕ} (h : p + q = m) (a : AbsH k ((K : Set M)ᶜ : Set M) p),
        (∀ b : AbsH k M q, evalInt z (cohomologyCup h a (absPull (inclMap _) q b)) = 0) →
          ∃ c : AbsH k M p, absPull (inclMap _) p c = a := by
  let U : TopCat.{0} := TopCat.of ((K : Set M)ᶜ : Set M)
  let i : U ⟶ TopCat.of M := TopCat.ofHom (inclMap _)
  let z₀ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj ℤ₀).obj U :=
    boundaryClass o hn K hm
  obtain ⟨z, hz⟩ : ∃ z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj U, homologyMap (liftChain U).hom m z = z₀ :=
    ((ConcreteCategory.isIso_iff_bijective _).1
      ((homologyMapIso (liftChain U) m).isIso_hom)).2 z₀
  refine ⟨z, fun {p q} h a ha => ?_⟩
  obtain ⟨a₀, ha₀⟩ := (bijective_unlift (k := k) (X := U) (n := p)).2 (toInt p a)
  let y : IntHomology k U q := U.singularCap ℤ (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ ℤ₀).inv
    (ρ_ (intCoeff k)).hom p q m h a₀ z₀
  have hy : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (intCoeff k)).map i y = 0 := by
    by_contra hne
    obtain ⟨β, hβ⟩ := exists_evalExtend_ne_zero _ hne
    obtain ⟨b, rfl⟩ := (bijective_toInt (k := k) (X := M) (n := q)).2 β
    refine hβ ?_
    have h₁ := ConcreteCategory.congr_hom (evalExtend_pullback i (toInt q b)) y
    have h₂ := ConcreteCategory.congr_hom (cap_evalExtend (X := U) (ρ_ ℤ₀).inv h a₀
      (TopCat.singularCohomologyMap i q (toInt q b))) z₀
    have h₃ := ha b
    have h₄ : toInt m (cohomologyCup h a (absPull (inclMap _) q b)) = unlift U m
        (U.singularCup ℤ (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ ℤ₀).inv (mulPairing k) p q m h a₀
          (TopCat.singularCohomologyMap i q (toInt q b))) := by
      rw [unlift_cup, ha₀, toInt_cohomologyCup, toInt_absPull]
      rfl
    have h₅ := (kronecker_unlift _ z).symm.trans
      ((congrArg (fun x : IntH k ((K : Set M)ᶜ : Set M) m =>
        (U.singularKronecker ℤ m x) z) h₄).symm.trans h₃)
    exact (h₁.symm.trans h₂).trans ((congrArg _ hz.symm).trans h₅)
  obtain ⟨c₀, hc₀⟩ := exists_restriction_of_cap_eq_zero o hn (intCoeff k) K hK h hm a₀ hy
  obtain ⟨c, hc⟩ := (bijective_toInt (k := k) (X := M) (n := p)).2 (unlift _ p c₀)
  refine ⟨c, bijective_toInt.1 ?_⟩
  rw [toInt_absPull, hc, ← ha₀, ← hc₀]
  exact (unlift_pullback i c₀).symm

end EndClass

end TopComb.FramedManifolds

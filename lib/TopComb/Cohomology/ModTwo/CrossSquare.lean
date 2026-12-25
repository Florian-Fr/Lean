module

public import TopComb.Cohomology.ModTwo.BinomialCupPower
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross

@[expose] public section

/-!
# The class `a × a` and the exchange of the two factors

The external product `cross h a b = pr₁^* a ⌣ pr₂^* b ∈ Hⁿ(X × Y; 𝔽₂)` of `a ∈ Hᵖ(X; 𝔽₂)` and
`b ∈ H^q(Y; 𝔽₂)`, `p + q = n`, is natural (`pull_prodMap_cross`), satisfies `τ^* (a × b) = b × a`
for the exchange `τ : Y × X → X × Y` (`pull_swap_cross`), and is nonzero if `a` and `b` are
(`cross_ne_zero`).

**The class `a × a` is not of the form `b + τ^* b`** for `a ≠ 0`, for every space `X`
(`cross_self_ne_add_swap`): if `ξ ∈ Hₙ(X; 𝔽₂)` is a homology class with `⟨a, ξ⟩ = 1`, then
`⟨a × a, ξ × ξ⟩ = 1`, and `⟨b + τ^* b, ξ × ξ⟩ = 2 ⟨b, ξ × ξ⟩ = 0`, since `τ_* (ξ × ξ) = ξ × ξ`.
-/

noncomputable section

namespace TopComb.Height

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti TopCat
open TopComb.Postnikov (pull pull_comp)
open scoped TensorProduct

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {p q n : ℕ}

/-- **The external product** `a × b = pr₁^* a ⌣ pr₂^* b` of mod-2 cohomology classes. -/
def cross (h : p + q = n) (a : H X p) (b : H Y q) : H (X × Y) n :=
  cup h (pull (ContinuousMap.fst : C(X × Y, X)) R p a)
    (pull (ContinuousMap.snd : C(X × Y, Y)) R q b)

/-- The external product of two nonzero classes is nonzero. -/
theorem cross_ne_zero (h : p + q = n) {a : H X p} {b : H Y q} (ha : a ≠ 0) (hb : b ≠ 0) :
    cross h a b ≠ 0 := external_cup_ne_zero h a b ha hb

/-- Pullbacks commute with cup products. -/
theorem pull_cup (f : C(X, Y)) (h : p + q = n) (a : H Y p) (b : H Y q) :
    pull f R n (cup h a b) = cup h (pull f R p a) (pull f R q b) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) F (λ_ R).inv (λ_ R).hom p q n h a b).symm

/-- The cup product of mod-2 classes is commutative. -/
theorem cup_comm (h : p + q = n) (h' : q + p = n) (a : H X p) (b : H X q) :
    cup h a b = cup h' b a := by
  apply cupAction_injective
  rw [cupAction_product, cupAction_product]
  exact cupAction_commute a b

/-- Naturality of the external product. -/
theorem pull_prodMap_cross (f : C(X, X')) (g : C(Y, Y')) (h : p + q = n) (a : H X' p)
    (b : H Y' q) :
    pull (f.prodMap g) R n (cross h a b) = cross h (pull f R p a) (pull g R q b) := by
  rw [cross, cross, pull_cup]
  congr 1
  · exact congrArg _ (((pull_comp (f.prodMap g) .fst R p a).symm.trans
      (pull_comp (ContinuousMap.fst : C(X × Y, X)) f R p a)))
  · exact ((pull_comp (f.prodMap g) .snd R q b).symm.trans
      (pull_comp (ContinuousMap.snd : C(X × Y, Y)) g R q b))

/-- The exchange of the factors sends `a × b` to `b × a`. -/
theorem pull_swap_cross (h : p + q = n) (h' : q + p = n) (a : H X p) (b : H Y q) :
    pull (.prodSwap : C(Y × X, X × Y)) R n (cross h a b) = cross h' b a := by
  rw [cross, cross, pull_cup, cup_comm h h']
  congr 1
  · exact congrArg _ (pull_comp (.prodSwap : C(Y × X, X × Y)) .snd R q b).symm
  · exact (pull_comp (.prodSwap : C(Y × X, X × Y)) .fst R p a).symm

/-- The evaluation of an external product on a homology cross product is
`⟨a × b, x × y⟩ = ⟨a, x⟩ ⟨b, y⟩`. -/
theorem kronecker_cross (h : p + q = n) (a : H X p) (b : H Y q)
    (x : ((singularChains F).obj (TopCat.of X)).homology p)
    (y : ((singularChains F).obj (TopCat.of Y)).homology q) :
    (TopCat.of (X × Y)).singularKronecker F n (cross h a b)
        (singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of Y) p q n h x y) =
      (show F from (TopCat.of X).singularKronecker F p a x) *
        (show F from (TopCat.of Y).singularKronecker F q b y) := by
  let Z := TopCat.of X ⊗ TopCat.of Y
  let e := ((SSet.chainComplexFunctor (ModuleCat.{0} F)).map (λ_ (𝟙_ (ModuleCat.{0} F))).inv).app
    (toSSet.obj Z)
  have hD : e ≫ Z.alexanderWhitneyDiagonal (𝟙 (𝟙_ (ModuleCat.{0} F) ⊗ 𝟙_ _)) =
      Z.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} F))).inv := by
    simp [e, TauCeti.alexanderWhitneyDiagonal_def]
  let w := singularHomologyCross (TopCat.of X) (TopCat.of Y)
    (𝟙_ (ModuleCat.{0} F)) (𝟙_ _) p q n h (x ⊗ₜ y)
  let z := singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of Y) p q n h x y
  have hz : HomologicalComplex.homologyMap e n z = w := by
    have h1 : z = ((singularHomologyFunctor (ModuleCat.{0} F) n).map (λ_ (𝟙_ _)).hom).app Z w :=
      singularHomologyCrossBilinear_apply F (TopCat.of X) (TopCat.of Y) p q n h x y
    rw [h1]
    change (((singularHomologyFunctor (ModuleCat.{0} F) n).map (λ_ (𝟙_ _)).hom).app Z ≫
      ((singularHomologyFunctor (ModuleCat.{0} F) n).map (λ_ (𝟙_ _)).inv).app Z) w = w
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  have hcup := TauCeti.ChainComplex.cup_precomp (k := F)
    (Z.alexanderWhitneyDiagonal (𝟙 (𝟙_ (ModuleCat.{0} F) ⊗ 𝟙_ _))) (λ_ (𝟙_ _)).hom e p q n h
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y)) p a)
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y)) q b)
  rw [hD, ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
    ← TauCeti.singularCross_eq_singularCup] at hcup
  have hxy := ConcreteCategory.congr_hom
    (singularHomologyCross_comp_singularKronecker_singularCross
      (μ := (λ_ (𝟙_ (ModuleCat.{0} F))).hom) (k := F) (TopCat.of X) (TopCat.of Y) p q n h a b)
    (x ⊗ₜ y)
  change (Z.singularKronecker F n (cross h a b)) z = _
  rw [show cross h a b = _ from hcup, singularKronecker_def]
  refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e n _) _).trans ?_
  let K := Z.singularKronecker F n
    (TauCeti.singularCross F (TopCat.of X) (TopCat.of Y) (λ_ (𝟙_ (ModuleCat.{0} F))).hom
      p q n h a b)
  have hK := LinearMap.congr_fun (Z.singularKronecker_def (R := 𝟙_ (ModuleCat.{0} F) ⊗ 𝟙_ _) F n)
    (TauCeti.singularCross F (TopCat.of X) (TopCat.of Y) (λ_ (𝟙_ (ModuleCat.{0} F))).hom
      p q n h a b)
  refine Eq.trans ?_ ((congrArg (ConcreteCategory.hom K) hz).trans (hxy.trans ?_))
  · rw [show K = _ from hK]
    rfl
  · exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply (R := F) (M := ModuleCat.of F F) _ _

/-- The homology class `x × x` is invariant under the exchange of the two factors. -/
theorem swap_cross_self (x : ((singularChains F).obj (TopCat.of X)).homology p) (h : p + p = n) :
    ((singularHomologyFunctor (ModuleCat.{0} F) n).obj R).map
        (TopCat.ofHom (.prodSwap : C(X × X, X × X)))
        (singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of X) p p n h x x) =
      singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of X) p p n h x x := by
  let z := singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of X) p p n h x x
  have hz := singularHomologyCrossBilinear_apply F (TopCat.of X) (TopCat.of X) p p n h x x
  have h1 := ConcreteCategory.congr_hom (singularHomologyCross_comp_map_leftUnitor_comp_map_braiding
    (C := ModuleCat.{0} F) (TopCat.of X) (TopCat.of X) p p n h) (x ⊗ₜ x)
  change ((singularHomologyFunctor (ModuleCat.{0} F) n).obj R).map
    (TopCat.ofHom (.prodSwap : C(X × X, X × X)))
      (singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of X) p p n h x x) = z
  rw [hz]
  refine h1.trans ?_
  rcases neg_one_pow_eq_or ℤ (p * p) with he | he <;> rw [he]
  · rw [one_zsmul]
    exact hz.symm
  · rw [neg_one_zsmul]
    refine (congrArg Neg.neg hz.symm).trans ?_
    calc -z = (-1 : F) • z := (neg_one_smul F z).symm
      _ = z := by rw [CharTwo.neg_eq, one_smul]

/-- **For `a ≠ 0` the class `a × a` is not of the form `b + τ^* b`**, where `τ` exchanges the two
factors of `X × X`. -/
theorem cross_self_ne_add_swap (h : p + p = n) {a : H X p} (ha : a ≠ 0) (b : H (X × X) n) :
    cross h a a ≠ b + pull (.prodSwap : C(X × X, X × X)) R n b := by
  obtain ⟨x, hx⟩ := exists_kronecker_ne_zero a ha
  intro he
  have h1 := kronecker_cross h a a x x
  rw [he, map_add] at h1
  have h2 := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality
    (TopCat.ofHom (.prodSwap : C(X × X, X × X))) F n b)
    (singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of X) p p n h x x)
  have h3 := h2.trans
    (congrArg ((TopCat.of (X × X)).singularKronecker F n b) (swap_cross_self x h))
  have h4 := (congrArg₂ (fun s t : F ↦ s + t) rfl h3).symm.trans h1
  rw [CharTwo.add_self_eq_zero] at h4
  exact mul_ne_zero hx hx h4.symm

end TopComb.Height

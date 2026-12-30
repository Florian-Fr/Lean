module

public import TopComb.EquivariantDiagonal.ManifoldEvaluation
public import TopComb.EquivariantDiagonal.ShuffleSwap
public import TopComb.TopologicalPach.IntersectionChain

/-!
# The cross product of singular chains modulo two

For spaces `X` and `Y` the shuffle product is a bilinear map
`cross : C_p(X) × C_q(Y) → C_{p+q}(X × Y)` on singular chains with coefficients in `ℤ/2`. This file
collects the properties at the level of chains that are used for equivariant cochains of a square:

* the boundary formula `∂(x × y) = ∂x × y + x × ∂y` (`bd_cross`);
* naturality (`push_cross`);
* symmetry: the exchange of the factors maps `x × y` to `y × x` (`push_swap_cross`);
* supports: the product of chains in `A` and `B` is a chain in `A × B` (`cross_mem_supp`);
* the product of two points is a point (`cross_pt`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TauCeti Simplicial Opposite HomologicalComplex
open TopComb TopComb.InvolutionDegree TensorProduct

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {p q n : ℕ}

/-- The cross product `C_p(X) × C_q(Y) → C_n(X × Y)`, `n = p + q`, of singular chains modulo two,
given by the shuffle map. -/
def cross (h : p + q = n) : Chain X p →ₗ[ZMod 2] Chain Y q →ₗ[ZMod 2] Chain (X × Y) n :=
  TensorProduct.curry
    (ιTensorObj ((singularChains (ZMod 2)).obj (TopCat.of X))
      ((singularChains (ZMod 2)).obj (TopCat.of Y)) p q n h ≫
        (singularCrossProduct (ZMod 2) (TopCat.of X) (TopCat.of Y)).f n).hom

/-- A chain as a homomorphism on the coefficients. -/
abbrev el (x : Chain X p) : TopologicalPach.coeffTwo ⟶
    (TopologicalPach.schains (TopCat.of X)).X p :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ x)

theorem el_comp (x : Chain X p) (f : (TopologicalPach.schains (TopCat.of X)).X p ⟶
    (TopologicalPach.schains (TopCat.of Y)).X q) :
    el x ≫ f = el (X := Y) (f.hom x) :=
  ModuleCat.hom_ext (LinearMap.ext fun a ↦ map_smul f.hom a x)

theorem shufflePair_el (h : p + q = n) (x : Chain X p) (y : Chain Y q) :
    TopologicalPach.shufflePair (el x) (el y) n ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) =
      cross h x y := by
  unfold TopologicalPach.shufflePair RelativeProduct.tensorChain
  rw [dite_eq_left h]
  change cross h ((1 : ZMod 2) • x) ((1 : ZMod 2) • y) = _
  rw [one_smul, one_smul]

theorem shufflePair_el_ne (h : p + q ≠ n) (x : Chain X p) (y : Chain Y q) :
    TopologicalPach.shufflePair (el x) (el y) n ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) = 0 := by
  unfold TopologicalPach.shufflePair RelativeProduct.tensorChain
  rw [dite_eq_right h, zero_comp]
  rfl

/-- The cross product is natural. -/
theorem push_cross (f : C(X, X')) (g : C(Y, Y')) (h : p + q = n) (x : Chain X p) (y : Chain Y q) :
    push (f.prodMap g) n (cross h x y) = cross h (push f p x) (push g q y) := by
  have h1 := TopologicalPach.shufflePair_map (TopCat.ofHom f) (TopCat.ofHom g) (el x) (el y) n
  rw [el_comp, el_comp] at h1
  rw [← shufflePair_el h, ← shufflePair_el h]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) _

theorem neg_one_pow_smul_two {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (k : ℕ) (x : A) :
    (-1 : ℤ) ^ k • x = x := by
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_smul]
  · rw [h1, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) x,
      show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem bd_shufflePair {i j : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
    (hj : (ComplexShape.down ℕ).next q = j) (h : p + q = n + 1) (x : Chain X p) (y : Chain Y q) :
    bd (X × Y) n (cross h x y) =
      TopologicalPach.shufflePair (el ((((singularChains (ZMod 2)).obj (TopCat.of X)).d p i).hom x))
          (el y) n ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) +
        TopologicalPach.shufflePair (el x)
          (el ((((singularChains (ZMod 2)).obj (TopCat.of Y)).d q j).hom y)) n
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) := by
  have h1 := TopologicalPach.shufflePair_d hi hj h (el x) (el y)
  rw [el_comp, el_comp] at h1
  rw [← shufflePair_el h]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) _).trans ?_
  rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    neg_one_pow_smul_two]

/-- **The boundary formula** `∂(x × y) = ∂x × y + x × ∂y` in positive degrees. -/
theorem bd_cross (h : p + 1 + (q + 1) = n + 1) (x : Chain X (p + 1)) (y : Chain Y (q + 1)) :
    bd (X × Y) n (cross h x y) =
      cross (by omega) (bd X p x) y + cross (by omega) x (bd Y q y) := by
  rw [bd_shufflePair (ChainComplex.next_nat_succ p) (ChainComplex.next_nat_succ q) h,
    shufflePair_el (by omega), shufflePair_el (by omega)]

/-- The boundary formula for a chain of degree zero in the first factor. -/
theorem bd_cross_zero_left (h : 0 + (q + 1) = n + 1) (x : Chain X 0) (y : Chain Y (q + 1)) :
    bd (X × Y) n (cross h x y) = cross (by omega) x (bd Y q y) := by
  rw [bd_shufflePair (i := 0) (by simp) (ChainComplex.next_nat_succ q) h,
    shufflePair_el_ne (by omega), shufflePair_el (by omega), zero_add]

/-- The boundary formula for a chain of degree zero in the second factor. -/
theorem bd_cross_zero_right (h : p + 1 + 0 = n + 1) (x : Chain X (p + 1)) (y : Chain Y 0) :
    bd (X × Y) n (cross h x y) = cross (by omega) (bd X p x) y := by
  rw [bd_shufflePair (j := 0) (ChainComplex.next_nat_succ p) (by simp) h,
    shufflePair_el (by omega), shufflePair_el_ne (by omega), add_zero]

/-- The product of a chain in `A` and a chain in `B` is a chain in `A × B`. -/
theorem cross_mem_supp (h : p + q = n) {A : Set X} {B : Set Y} {x : Chain X p} {y : Chain Y q}
    (hx : x ∈ InvolutionDegree.supp A p) (hy : y ∈ InvolutionDegree.supp B q) :
    cross h x y ∈ InvolutionDegree.supp (A ×ˢ B) n := by
  obtain ⟨x', rfl⟩ := mem_supp_iff_exists.1 hx
  obtain ⟨y', rfl⟩ := mem_supp_iff_exists.1 hy
  rw [← push_cross]
  exact push_mem_supp (A := univ) (fun z _ ↦ mk_mem_prod z.1.2 z.2.2) (mem_supp_univ _)

/-! ### Values on simplices -/

/-- The coefficient object of the shuffle map. -/
abbrev unitTwo : ModuleCat.{0} (ZMod 2) := 𝟙_ (ModuleCat.{0} (ZMod 2)) ⊗ 𝟙_ (ModuleCat.{0} (ZMod 2))

theorem neg_id_unitTwo : -𝟙 unitTwo = 𝟙 unitTwo := by
  have h : ∀ x : unitTwo, (-1 : ℤ) ^ 1 • x = x := fun x ↦ neg_one_pow_smul_two 1 x
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine Eq.trans ?_ (h x)
  rw [pow_one, neg_one_smul]
  rfl

/-- The map of simplicial sets into the singular simplices of a product that is given by a singular
simplex in each factor. -/
abbrev pairMap (σ : Simp X p) (τ : Simp Y q) :
    (Δ[p] : SSet.{0}) ⊗ Δ[q] ⟶ TopCat.toSSet.obj (TopCat.of X ⊗ TopCat.of Y) :=
  (SSet.yonedaEquiv.symm σ ⊗ₘ SSet.yonedaEquiv.symm τ) ≫
    Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of X) (TopCat.of Y)

/-- The change of coefficients. -/
abbrev coeffChange (K : SSet.{0}) (n : ℕ) :
    (K.chainComplex unitTwo).X n ⟶ (K.chainComplex (𝟙_ (ModuleCat.{0} (ZMod 2)))).X n :=
  (((SSet.chainComplexFunctor (ModuleCat.{0} (ZMod 2))).map
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom).app K).f n

/-- The cross product of two singular simplices is the image of the shuffle chain. -/
theorem cross_simplexChain (h : p + q = n) (σ : Simp X p) (τ : Simp Y q) :
    cross h (simplexChain σ) (simplexChain τ) =
      ((SSet.shuffleChain unitTwo p q n h ≫ (SSet.chainComplexMap (pairMap σ τ) unitTwo).f n) ≫
        coeffChange _ n).hom ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) := by
  have h1 := TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f (C := ModuleCat.{0} (ZMod 2))
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (𝟙_ (ModuleCat.{0} (ZMod 2))) σ τ h
  rw [← h1, cross, singularCrossProduct_def]
  rfl

theorem pairMap_swap (σ : Simp X p) (τ : Simp Y q) :
    pairMap σ τ ≫ TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.prodSwap : C(X × Y, Y × X))) =
      exch (Δ[p] : SSet.{0}) Δ[q] ≫ pairMap τ σ := by
  have h : Mono (CartesianMonoidalCategory.prodComparison TopCat.toSSet (TopCat.of Y)
      (TopCat.of X)) := inferInstance
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison TopCat.toSSet (TopCat.of Y)
      (TopCat.of X))]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      Functor.Monoidal.μ_fst, CartesianMonoidalCategory.tensorHom_fst]
    rw [← Functor.map_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Functor.Monoidal.μ_snd TopCat.toSSet
      (TopCat.of X) (TopCat.of Y))).trans ?_)
    rw [CartesianMonoidalCategory.tensorHom_snd]
    rfl
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
      Functor.Monoidal.μ_snd, CartesianMonoidalCategory.tensorHom_snd]
    rw [← Functor.map_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Functor.Monoidal.μ_fst TopCat.toSSet
      (TopCat.of X) (TopCat.of Y))).trans ?_)
    rw [CartesianMonoidalCategory.tensorHom_fst]
    rfl

/-- The exchange of the factors maps `x × y` to `y × x`. -/
theorem push_swap_cross (h : p + q = n) (h' : q + p = n) (x : Chain X p) (y : Chain Y q) :
    push ContinuousMap.prodSwap n (cross h x y) = cross h' y x := by
  have hs : ∀ (σ : Simp X p) (τ : Simp Y q), push ContinuousMap.prodSwap n
      (cross h (simplexChain σ) (simplexChain τ)) =
        cross h' (simplexChain τ) (simplexChain σ) := by
    intro σ τ
    rw [cross_simplexChain, cross_simplexChain]
    have h1 := (((SSet.chainComplexFunctor (ModuleCat.{0} (ZMod 2))).map
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom).naturality (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.prodSwap : C(X × Y, Y × X)))))
    have h2 := congrArg (fun f ↦ HomologicalComplex.Hom.f f n) h1
    have h3 : (SSet.shuffleChain unitTwo p q n h ≫
        (SSet.chainComplexMap (pairMap σ τ) unitTwo).f n) ≫
          (SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.prodSwap : C(X × Y, Y × X)))) unitTwo).f n =
        SSet.shuffleChain unitTwo q p n h' ≫
          (SSet.chainComplexMap (pairMap τ σ) unitTwo).f n := by
      rw [Category.assoc, SSet.chainComplexMap_f_comp, pairMap_swap, ← SSet.chainComplexMap_f_comp,
        ← Category.assoc, shuffleChain_swap neg_id_unitTwo n p q h h']
    have h4 : ((SSet.shuffleChain unitTwo p q n h ≫
        (SSet.chainComplexMap (pairMap σ τ) unitTwo).f n) ≫
          (SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.prodSwap : C(X × Y, Y × X)))) unitTwo).f n) ≫
              coeffChange _ n =
        ((SSet.shuffleChain unitTwo p q n h ≫
          (SSet.chainComplexMap (pairMap σ τ) unitTwo).f n) ≫ coeffChange _ n) ≫
            ((singularChains (ZMod 2)).map
              (TopCat.ofHom (ContinuousMap.prodSwap : C(X × Y, Y × X)))).f n :=
      (Category.assoc _ _ _).trans ((congrArg ((SSet.shuffleChain unitTwo p q n h ≫
        (SSet.chainComplexMap (pairMap σ τ) unitTwo).f n) ≫ ·) h2).trans
          (Category.assoc _ _ _).symm)
    rw [← h3]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h4) _).symm
  have h1 : (cross h).compr₂ (push (ContinuousMap.prodSwap : C(X × Y, Y × X)) n) =
      (cross h').flip :=
    singularChains_linearMap_ext fun σ ↦ singularChains_linearMap_ext fun τ ↦ hs σ τ
  exact LinearMap.congr_fun (LinearMap.congr_fun h1 x) y

/-- The product of two points. -/
theorem cross_pt (x : X) (y : Y) :
    cross (rfl : 0 + 0 = 0) (simplexChain (pt x)) (simplexChain (pt y)) =
      simplexChain (pt (x, y)) := by
  have hx : ∀ (Z : Type) [TopologicalSpace Z] (z : Z),
      simplexChain (pt z) = push (.const Unit z) 0 (simplexChain (pt ())) := fun Z _ z ↦ by
    rw [push_simplexChain, push_pt]
    rfl
  have hc : cross (rfl : 0 + 0 = 0) (simplexChain (pt ())) (simplexChain (pt ())) =
      simplexChain (pt ((), ())) := by
    have h1 : ∀ c : Chain (Unit × Unit) 0,
        singularAugment (ZMod 2) (TopCat.of (Unit × Unit)) c • simplexChain (pt ((), ())) = c := by
      have h2 : (singularAugment (ZMod 2) (TopCat.of (Unit × Unit))).smulRight
          (simplexChain (pt ((), ()))) = LinearMap.id := by
        refine singularChains_linearMap_ext fun σ ↦ ?_
        obtain rfl : σ = pt ((), ()) :=
          TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := Unit × Unit) _ _)
        rw [LinearMap.smulRight_apply, singularAugment_simplexChain, one_smul]
        rfl
      exact fun c ↦ LinearMap.congr_fun h2 c
    rw [← h1 (cross _ _ _)]
    have h3 := singularAugment_singularCrossProduct (ZMod 2) (TopCat.of Unit) (TopCat.of Unit)
      (pt ()) (pt ()) 1 1
    rw [mul_one] at h3
    exact (congrArg (· • simplexChain (pt ((), ()))) h3).trans (one_smul (ZMod 2) _)
  rw [hx X x, hx Y y, ← push_cross, hc, push_simplexChain, push_pt]
  rfl

end TopComb.EquivariantDiagonal

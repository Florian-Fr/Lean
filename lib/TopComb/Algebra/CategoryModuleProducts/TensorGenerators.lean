module

public import TopComb.Algebra.CategoryModuleProducts.Additivity
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Tensor products of free, finitely generated and projective modules over categories

Let `R` be a commutative ring and let `Γ` and `Λ` be small categories. The tensor product over `R`
of the modules `R Hom(?, x)` and `R Hom(?, y)` is the module `R Hom(?, (x, y))` over `R(Γ × Λ)`
(`EIExternal.freeYonedaTensorIso`). Since the tensor product preserves direct sums and epimorphisms
in each variable, `M ⊗_R N` is free, finitely generated or projective if `M` and `N` have this
property (`IsFreeCategoryModule.tensor`, `IsFinitelyGeneratedCategoryModule.tensor`,
`EIExternal.projective_tensor`). This is a part of (11.44), Exercise 2, of Chapter I of T. tom
Dieck, *Transformation Groups* (de Gruyter, 1987).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits
open scoped TensorProduct

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]

namespace EIExternal

/-- An arrow of `Γ × Λ` is a pair of arrows. -/
def prodHomEquiv (a x : Γ) (b y : Λ) : (a ⟶ x) × (b ⟶ y) ≃ ((a, b) ⟶ (x, y)) where
  toFun f := CategoryTheory.Prod.mkHom f.1 f.2
  invFun f := (f.1, f.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (R) in
/-- `R Hom(?, x) ⊗_R R Hom(?, y) ≅ R Hom(?, (x, y))`: the pair of the arrows `f` and `g` corresponds
to the arrow `(f, g)`. -/
def freeYonedaTensorIso (x : Γ) (y : Λ) :
    tensor (freeYoneda R x) (freeYoneda R y) ≅ freeYoneda R (x, y) :=
  NatIso.ofComponents (fun a => ((finsuppTensorFinsupp' R (a.unop.1 ⟶ x) (a.unop.2 ⟶ y)).trans
      (Finsupp.domLCongr (M := R) (R := R) (prodHomEquiv a.unop.1 x a.unop.2 y))).toModuleIso) (by
    intro a b f
    apply ModuleCat.hom_ext
    refine TensorProduct.ext (Finsupp.lhom_ext' fun p => LinearMap.ext_ring
      (Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_))
    change Finsupp.domLCongr (M := R) (R := R) (prodHomEquiv b.unop.1 x b.unop.2 y)
      (finsuppTensorFinsupp' R _ _
      (Finsupp.mapDomain (fun f' => f.unop.1 ≫ f') (Finsupp.single p (1 : R)) ⊗ₜ[R]
        Finsupp.mapDomain (fun g' => f.unop.2 ≫ g') (Finsupp.single q (1 : R)))) =
      Finsupp.mapDomain (fun h => f.unop ≫ h) (Finsupp.domLCongr (M := R) (R := R)
        (prodHomEquiv a.unop.1 x a.unop.2 y)
        (finsuppTensorFinsupp' R _ _ (Finsupp.single p (1 : R) ⊗ₜ[R] Finsupp.single q (1 : R))))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      finsuppTensorFinsupp'_single_tmul_single, finsuppTensorFinsupp'_single_tmul_single,
      Finsupp.domLCongr_single, Finsupp.domLCongr_single, Finsupp.mapDomain_single]
    rfl)

/-- The isomorphism `freeYonedaTensorIso` maps `f ⊗ g` to `(f, g)`. -/
theorem freeYonedaTensorIso_hom_single {x a : Γ} {y b : Λ} (f : a ⟶ x) (g : b ⟶ y) :
    (freeYonedaTensorIso R x y).hom.app (op (a, b))
      ((Finsupp.single f (1 : R) : (a ⟶ x) →₀ R) ⊗ₜ[R] (Finsupp.single g (1 : R) : (b ⟶ y) →₀ R)) =
      Finsupp.single (CategoryTheory.Prod.mkHom f g) (1 : R) := by
  change Finsupp.domLCongr (M := R) (R := R) (prodHomEquiv a x b y) (finsuppTensorFinsupp' R _ _
    (Finsupp.single f (1 : R) ⊗ₜ[R] Finsupp.single g (1 : R))) = _
  rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.domLCongr_single, one_mul]
  rfl

/-- The isomorphism `freeYonedaTensorIso` is natural in `x` and `y`. -/
theorem freeYonedaTensorIso_natural {x x' : Γ} {y y' : Λ} (f : x ⟶ x') (g : y ⟶ y') :
    map ((freeYonedaFunctor R Γ).map f) ((freeYonedaFunctor R Λ).map g) ≫
        (freeYonedaTensorIso R x' y').hom =
      (freeYonedaTensorIso R x y).hom ≫
        (freeYonedaFunctor R (Γ × Λ)).map (CategoryTheory.Prod.mkHom f g) := by
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext ?_)
  refine TensorProduct.ext (Finsupp.lhom_ext' fun p => LinearMap.ext_ring
    (Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_))
  change (freeYonedaTensorIso R x' y').hom.app (op (a.unop.1, a.unop.2))
      (Finsupp.mapDomain (fun f' => f' ≫ f) (Finsupp.single p (1 : R)) ⊗ₜ[R]
        Finsupp.mapDomain (fun g' => g' ≫ g) (Finsupp.single q (1 : R))) =
    Finsupp.mapDomain (fun h => h ≫ CategoryTheory.Prod.mkHom f g)
      ((freeYonedaTensorIso R x y).hom.app (op (a.unop.1, a.unop.2))
        (Finsupp.single p (1 : R) ⊗ₜ[R] Finsupp.single q (1 : R)))
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, freeYonedaTensorIso_hom_single,
    freeYonedaTensorIso_hom_single, Finsupp.mapDomain_single]
  rfl

/-- The tensor product of a zero module with any module is zero. -/
theorem isZero_tensor_left {M : Γᵒᵖ ⥤ ModuleCat.{u} R} (h : IsZero M)
    (N : Λᵒᵖ ⥤ ModuleCat.{u} R) : IsZero (tensor M N) :=
  (tensorRight Λ Γ N).map_isZero h

/-- The tensor product of any module with a zero module is zero. -/
theorem isZero_tensor_right (M : Γᵒᵖ ⥤ ModuleCat.{u} R) {N : Λᵒᵖ ⥤ ModuleCat.{u} R}
    (h : IsZero N) : IsZero (tensor M N) :=
  (tensorLeft Γ Λ M).map_isZero h

/-- The tensor product of direct sums is the direct sum of the tensor products. -/
def tensorSigmaIso {ι κ : Type u} (F : ι → Γᵒᵖ ⥤ ModuleCat.{u} R)
    (G : κ → Λᵒᵖ ⥤ ModuleCat.{u} R) :
    tensor (∐ F) (∐ G) ≅ ∐ fun p : Σ _ : κ, ι => tensor (F p.2) (G p.1) :=
  PreservesCoproduct.iso (tensorLeft Γ Λ (∐ F)) G ≪≫
    Limits.Sigma.mapIso (fun j => PreservesCoproduct.iso (tensorRight Λ Γ (G j)) F) ≪≫
    sigmaSigmaIso (fun _ : κ => ι) fun j i => tensor (F i) (G j)

/-- The tensor product of two modules which are zero or of the form `R Hom(?, x)` has the same
form. -/
theorem isFreeSummandIn_tensor {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {N : Λᵒᵖ ⥤ ModuleCat.{u} R}
    (hM : IsFreeSummandIn Set.univ M) (hN : IsFreeSummandIn Set.univ N) :
    IsFreeSummandIn Set.univ (tensor M N) := by
  rcases hM with hM | ⟨x, _, ⟨e⟩⟩
  · exact Or.inl (isZero_tensor_left hM N)
  rcases hN with hN | ⟨y, _, ⟨d⟩⟩
  · exact Or.inl (isZero_tensor_right M hN)
  · exact Or.inr ⟨(x, y), trivial,
      ⟨(tensorFunctor R Γ Λ).mapIso (Iso.prod e d) ≪≫ freeYonedaTensorIso R x y⟩⟩

/-- The tensor product of two epimorphisms is an epimorphism. -/
theorem epi_map {M M' : Γᵒᵖ ⥤ ModuleCat.{u} R} {N N' : Λᵒᵖ ⥤ ModuleCat.{u} R}
    (p : M ⟶ M') (q : N ⟶ N') [Epi p] [Epi q] : Epi (map p q) := by
  have h : map p q = map p (𝟙 N) ≫ map (𝟙 M') q :=
    (congrArg₂ map (Category.comp_id p).symm (Category.id_comp q).symm).trans
      ((tensorFunctor R Γ Λ).map_comp (CategoryTheory.Prod.mkHom p (𝟙 N))
        (CategoryTheory.Prod.mkHom (𝟙 M') q))
  have h1 : Epi (map p (𝟙 N)) := inferInstanceAs (Epi ((tensorRight Λ Γ N).map p))
  have h2 : Epi (map (𝟙 M') q) := inferInstanceAs (Epi ((tensorLeft Γ Λ M').map q))
  rw [h]
  exact epi_comp _ _

end EIExternal

open EIExternal

/-- If `M` and `N` are free, then `M ⊗_R N` is a free `R(Γ × Λ)`-module. -/
theorem IsFreeCategoryModule.tensor {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {N : Λᵒᵖ ⥤ ModuleCat.{u} R}
    (hM : IsFreeCategoryModule M) (hN : IsFreeCategoryModule N) :
    IsFreeCategoryModule (EIExternal.tensor M N) := by
  obtain ⟨ι, F, hF, ⟨e⟩⟩ := hM
  obtain ⟨κ, G, hG, ⟨d⟩⟩ := hN
  exact ⟨Σ _ : κ, ι, fun p => EIExternal.tensor (F p.2) (G p.1),
    fun p => isFreeSummandIn_tensor (hF p.2) (hG p.1),
    ⟨(tensorFunctor R Γ Λ).mapIso (Iso.prod e d) ≪≫ tensorSigmaIso F G⟩⟩

/-- If `M` and `N` are finitely generated, then `M ⊗_R N` is a finitely generated
`R(Γ × Λ)`-module. -/
theorem IsFinitelyGeneratedCategoryModule.tensor {M : Γᵒᵖ ⥤ ModuleCat.{u} R}
    {N : Λᵒᵖ ⥤ ModuleCat.{u} R} (hM : IsFinitelyGeneratedCategoryModule M)
    (hN : IsFinitelyGeneratedCategoryModule N) :
    IsFinitelyGeneratedCategoryModule (EIExternal.tensor M N) := by
  obtain ⟨ι, F, hι, hF, p, hp⟩ := hM
  obtain ⟨κ, G, hκ, hG, q, hq⟩ := hN
  have := epi_map p q
  exact ⟨Σ _ : κ, ι, fun p => EIExternal.tensor (F p.2) (G p.1),
    Finite.of_equiv _ (Equiv.sigmaEquivProd κ ι).symm,
    fun p => isFreeSummandIn_tensor (hF p.2) (hG p.1),
    (tensorSigmaIso F G).inv ≫ EIExternal.map p q, epi_comp _ _⟩

/-- If `M` and `N` are projective, then `M ⊗_R N` is a projective `R(Γ × Λ)`-module. -/
theorem EIExternal.projective_tensor {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {N : Λᵒᵖ ⥤ ModuleCat.{u} R}
    (hM : Projective M) (hN : Projective N) : Projective (tensor M N) := by
  obtain ⟨ι, F, hF, p, hp⟩ := generatedIn_support M
  obtain ⟨κ, G, hG, q, hq⟩ := generatedIn_support N
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 M) p
  obtain ⟨t, ht⟩ := Projective.factors (𝟙 N) q
  have hM' : IsFreeCategoryModule (∐ F) :=
    ⟨ι, F, fun i => (hF i).imp_right fun ⟨y, _, e⟩ => ⟨y, trivial, e⟩, ⟨Iso.refl _⟩⟩
  have hN' : IsFreeCategoryModule (∐ G) :=
    ⟨κ, G, fun i => (hG i).imp_right fun ⟨y, _, e⟩ => ⟨y, trivial, e⟩, ⟨Iso.refl _⟩⟩
  have hP := (hM'.tensor hN').projective
  refine (Retract.mk (map s t) (map p q) ?_).projective
  refine ((tensorFunctor R Γ Λ).map_comp (CategoryTheory.Prod.mkHom s t)
    (CategoryTheory.Prod.mkHom p q)).symm.trans ?_
  exact (congrArg₂ map hs ht).trans ((tensorFunctor R Γ Λ).map_id (M, N))

end TopComb

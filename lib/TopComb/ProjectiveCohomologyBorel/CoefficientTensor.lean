module

public import TopComb.ProjectiveCohomologyBorel.Transgression
public import TopComb.SerreGeneralGroups.TensorForm
public import TopComb.SerreSecondPageNatural.BaseModule
public import TopComb.ClassifyingSpaces.Circle.UniversalCircle

/-!
# The homomorphism `Hᵖ(Y; k) ⊗ N → Hᵖ(Y; N)`

For an additive `k`-linear functor `F` on `k`-modules there is a natural homomorphism
`F(k) ⊗ N → F(N)`, and it is an isomorphism if `N` is finitely generated and free
(`TopComb.bijective_additiveTensor`). For the functor `N ↦ Hᵖ(Y; N)` and a path connected space `Y`
this gives the isomorphism `Hᵖ(Y; k) ⊗ H⁰(Y; N) ≅ Hᵖ(Y; N)` by the cup product
(`TopComb.bijective_cup_zero`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TensorProduct Module

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### Additive functors -/

section Functor

variable (F : ModuleCat.{0} k ⥤ ModuleCat.{0} k) [F.Additive] [F.Linear k] (N : ModuleCat.{0} k)

/-- The homomorphism `k → N`, `r ↦ r n`. -/
abbrev elementHom {N : ModuleCat.{0} k} (n : N) : kk ⟶ N :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k N n)

/-- The natural homomorphism `F(k) ⊗ N → F(N)`, `x ⊗ n ↦ F(r ↦ r n)(x)`, of a linear functor `F`. -/
def additiveTensor : F.obj kk ⊗[k] N →ₗ[k] F.obj N :=
  TensorProduct.lift (LinearMap.flip
    { toFun := fun n ↦ (F.map (elementHom n)).hom
      map_add' := fun m n ↦ by
        rw [show elementHom (m + n) = elementHom m + elementHom n from
          ModuleCat.hom_ext (LinearMap.toSpanSingleton_add m n), F.map_add, ModuleCat.hom_add]
      map_smul' := fun r n ↦ by
        rw [show elementHom (r • n) = r • elementHom n from
          ModuleCat.hom_ext (LinearMap.toSpanSingleton_smul r n), F.map_smul, ModuleCat.hom_smul]
        rfl })

theorem additiveTensor_tmul (x : F.obj kk) (n : N) :
    additiveTensor F N (x ⊗ₜ n) = F.map (elementHom n) x := rfl

/-- The homomorphism `F(k) ⊗ N → F(N)` is an isomorphism for a finitely generated free module
`N`. -/
theorem bijective_additiveTensor [Module.Free k N] [Module.Finite k N] :
    Function.Bijective (additiveTensor F N) := by
  classical
  let b := Module.Free.chooseBasis k N
  let c (i) : N ⟶ kk := ModuleCat.ofHom (b.coord i)
  let ψ : F.obj N →ₗ[k] F.obj kk ⊗[k] N :=
    ∑ i, (TensorProduct.mk k (F.obj kk) N).flip (b i) ∘ₗ (F.map (c i)).hom
  have hψ (x : F.obj N) : ψ x = ∑ i, F.map (c i) x ⊗ₜ[k] b i := by
    simp only [ψ, LinearMap.sum_apply]
    rfl
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine LinearMap.congr_fun (f := ψ ∘ₗ additiveTensor F N) (g := LinearMap.id)
      (TensorProduct.ext' fun x n ↦ ?_) x
    refine (hψ _).trans ?_
    have h (i) : F.map (c i) (F.map (elementHom n) x) = b.repr n i • x := by
      rw [← ModuleCat.comp_apply, ← F.map_comp,
        show elementHom n ≫ c i = b.repr n i • 𝟙 kk from ModuleCat.hom_ext
          (LinearMap.ext_ring (by simp [c])), F.map_smul, F.map_id]
      rfl
    simp only [additiveTensor_tmul, h, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
      b.sum_repr, LinearMap.id_apply]
  · have h : ∑ i, c i ≫ elementHom (b i) = 𝟙 N := by
      refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
      rw [ModuleCat.hom_sum, LinearMap.sum_apply]
      exact b.sum_repr m
    rw [hψ, map_sum]
    simp only [additiveTensor_tmul, ← ModuleCat.comp_apply, ← F.map_comp]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom ((congrArg F.map h).trans (F.map_id N)) x)
    rw [F.map_sum]
    exact ((LinearMap.congr_fun (ModuleCat.hom_sum _ _) x).trans (LinearMap.sum_apply _ _ _)).symm

end Functor

/-! ### Cohomology with values in a module -/

instance (B : SSet.{0}) : (moduleCochainsFunctor k B).Linear k where
  map_smul {M N} f r := by
    refine HomologicalComplex.hom_ext _ _ fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact Linear.comp_smul _ _ _
      (show (B.chainComplex (ModuleCat.of k k)).X p ⟶ M from x) r f

theorem coefficientFunctor_map_normalizedClass {B : SSet.{0}} {M N : ModuleCat.{0} k} (η : M ⟶ N)
    {p : ℕ} (a : normalizedCocycles B M p) :
    (coefficientFunctor k B p).map η (normalizedClass B M p a) =
      normalizedClass B N p (normalizedCocyclesMap η p a) := by
  have h : (moduleCochainsFunctor k B).map η =
      (B.chainComplex (ModuleCat.of k k)).linearYonedaObjMap k η := by
    refine HomologicalComplex.hom_ext _ _ fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact ((B.chainComplex (ModuleCat.of k k)).linearYonedaObjMap_f_hom_apply k η p x).symm
  exact (ConcreteCategory.congr_hom (congrArg (homologyMap · p) h) _).trans
    (homologyMap_normalizedClass η a)

variable {Y : TopCat.{0}} {N : ModuleCat.{0} k}

/-- The class in `H⁰(Y; N)` of the constant function with the value `n`. -/
def constantClass (n : N) : Y.singularCohomology kk k N 0 :=
  normalizedClass _ N 0 (normalizedCocyclesMap (elementHom n) 0 (oneCocycle k Y))

/-- The cup product of `a ∈ Hᵖ(Y; k)` with a constant class is the image of `a` under the
homomorphism of the coefficients `r ↦ r n`. -/
theorem singularCup_constantClass (p : ℕ) (a : Y.singularCohomology kk k kk p) (n : N) :
    Y.singularCup k (λ_ kk).inv (λ_ N).hom p 0 p (add_zero p) a (constantClass n) =
      (coefficientFunctor k (TopCat.toSSet.obj Y) p).map (elementHom n) a := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  refine (singularCup_normalizedClass (λ_ N).hom (add_zero p) a _).trans
    (Eq.trans (congrArg _ (Subtype.ext (funext fun σ ↦ ?_)))
      (coefficientFunctor_map_normalizedClass (elementHom n) a).symm)
  refine (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).trans ?_
  refine congrArg₂ (· • ·) (congrArg a.1 (simplexFront_full le_rfl σ)) (one_smul k n)

/-- For a path connected space `Y` and a finitely generated free module `N` the classes of the
constant functions give an isomorphism `N → H⁰(Y; N)`. -/
theorem bijective_constantClass [PathConnectedSpace Y] [Module.Free k N] [Module.Finite k N] :
    Function.Bijective (constantClass (Y := Y) (N := N)) := by
  let F := coefficientFunctor k (TopCat.toSSet.obj Y) 0
  let ι : k ≃ₗ[k] F.obj kk := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton k _ (cohomologyOne : CohomologyGroup k Y 0))
      (bijective_cohomologyUnit k Y)
  have h := (bijective_additiveTensor F N).comp ((TensorProduct.congr ι
    (LinearEquiv.refl k N)).bijective.comp (TensorProduct.lid k N).symm.bijective)
  refine (congrArg Function.Bijective (funext fun n ↦ ?_)).mp h
  refine (congrArg (F.map (elementHom n)) (one_smul k _)).trans ?_
  refine (congrArg (F.map (elementHom n)) ?_).trans
    (coefficientFunctor_map_normalizedClass (elementHom n) (oneCocycle k Y))
  exact Y.singularCohomologyZeroOne_def.trans normalizedClass_oneCocycle.symm

/-- **The isomorphism `Hᵖ(Y; k) ⊗ H⁰(Y; N) ≅ Hᵖ(Y; N)`** by the cup product, for a path connected
space `Y` and a finitely generated free module `N`. -/
theorem bijective_cup_zero [PathConnectedSpace Y] [Module.Free k N] [Module.Finite k N] (p : ℕ) :
    Function.Bijective (TensorProduct.lift
      (Y.singularCup k (λ_ kk).inv (λ_ N).hom p 0 p (add_zero p))) := by
  let F := coefficientFunctor k (TopCat.toSSet.obj Y) p
  let ι : N ≃ₗ[k] Y.singularCohomology kk k N 0 := LinearEquiv.ofBijective
    { toFun := constantClass
      map_add' := fun m n ↦ by
        rw [constantClass, constantClass, constantClass, ← map_add]
        exact congrArg _ (Subtype.ext (funext fun _ ↦ smul_add _ _ _))
      map_smul' := fun r n ↦ by
        rw [constantClass, constantClass, ← map_smul]
        exact congrArg _ (Subtype.ext (funext fun _ ↦ smul_comm _ _ _)) } bijective_constantClass
  have h : (TensorProduct.lift (Y.singularCup k (λ_ kk).inv (λ_ N).hom p 0 p (add_zero p))) ∘ₗ
      (TensorProduct.congr (LinearEquiv.refl k _) ι).toLinearMap = additiveTensor F N :=
    TensorProduct.ext' fun a n ↦ singularCup_constantClass p a n
  refine (Function.Bijective.of_comp_iff _ (TensorProduct.congr (LinearEquiv.refl k _)
    ι).bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun z ↦ ?_)).mp (bijective_additiveTensor F N)
  exact (LinearMap.congr_fun h z).symm

end TopComb

module

public import TopComb.Algebra.CategoryModules.EIExternalNatural
public import TopComb.Algebra.CategoryModules.EISplittingFree
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor products of modules over categories and direct sums

Let `R` be a commutative ring. For right modules `M` over `RΓ` and `N` over `RΛ` the module
`M ⊗_R N` over `R(Γ × Λ)` has the value `M(x) ⊗_R N(y)` at `(x, y)`. For a right module `M` and a
left module `N` over `RΓ` there is the `R`-module `M ⊗_Γ N`. As in (11.44), Exercise 1, of Chapter I
of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987):

* `EIExternal.tensorAssocIso`, `EIExternal.tensorCommIso`: the tensor product over `R` is
  associative and commutative up to natural isomorphism; the categories `(Γ × Λ) × Θ` and
  `Γ × (Λ × Θ)`, respectively `Γ × Λ` and `Λ × Γ`, are identified by restriction;
* `EIExternal.isIso_tensor_biprod_left`, `EIExternal.isIso_tensor_biprod_right`: the tensor product
  over `R` is distributive over direct sums in both variables;
* `CatTensor.isIso_biprod_left`, `CatTensor.isIso_biprod_right`: the same for `⊗_Γ`;
* `EIExternal.preservesColimits_tensorRight`, `EIExternal.preservesColimits_tensorLeft`: the
  functors `M ↦ M ⊗_R N` and `N ↦ M ⊗_R N` preserve all colimits.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits
open scoped TensorProduct

universe u

namespace TopComb

/-- An additive functor `F` maps `X ⊕ Y` to `F X ⊕ F Y`: the map with the components `F(pr₁)` and
`F(pr₂)` is an isomorphism. -/
theorem isIso_biprod_lift_of_additive {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    (X Y : C) :
    IsIso (biprod.lift (F.map (biprod.fst : X ⊞ Y ⟶ X)) (F.map (biprod.snd : X ⊞ Y ⟶ Y))) := by
  have := preservesBinaryBiproduct_of_preservesBiproduct F X Y
  exact (F.mapBiprod X Y).isIso_hom

variable {R : Type u} [CommRing R] {Γ Λ Θ : Type u} [SmallCategory Γ] [SmallCategory Λ]
  [SmallCategory Θ]

namespace EIExternal

variable (R Γ Λ Θ) in
/-- The tensor product over `R` is associative: `(M ⊗ N) ⊗ P` is the restriction of
`M ⊗ (N ⊗ P)` along `(Γ × Λ) × Θ ≅ Γ × (Λ × Θ)`, naturally in `M`, `N` and `P`. -/
def tensorAssocIso :
    (tensorFunctor R Γ Λ).prod (𝟭 _) ⋙ tensorFunctor R (Γ × Λ) Θ ≅
      CategoryTheory.prod.associator _ _ _ ⋙ (𝟭 _).prod (tensorFunctor R Λ Θ) ⋙
        tensorFunctor R Γ (Λ × Θ) ⋙
          restrictionFunctor R (CategoryTheory.prod.associator Γ Λ Θ) :=
  NatIso.ofComponents (fun z => NatIso.ofComponents
    (fun a => (TensorProduct.assoc R (z.1.1.obj (op a.unop.1.1)) (z.1.2.obj (op a.unop.1.2))
      (z.2.obj (op a.unop.2))).toModuleIso)
    fun _ => ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    fun _ => NatTrans.ext (funext fun _ =>
      ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))

variable (R Γ Λ) in
/-- The tensor product over `R` is commutative: `M ⊗ N` is the restriction of `N ⊗ M` along
`Γ × Λ ≅ Λ × Γ`, naturally in `M` and `N`. -/
def tensorCommIso :
    tensorFunctor R Γ Λ ≅ CategoryTheory.Prod.swap _ _ ⋙ tensorFunctor R Λ Γ ⋙
      restrictionFunctor R (CategoryTheory.Prod.swap Γ Λ) :=
  NatIso.ofComponents (fun z => NatIso.ofComponents
    (fun a => (TensorProduct.comm R (z.1.obj (op a.unop.1))
      (z.2.obj (op a.unop.2))).toModuleIso)
    fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    fun _ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- The associativity isomorphism is `(m ⊗ n) ⊗ p ↦ m ⊗ (n ⊗ p)`. -/
theorem tensorAssocIso_hom_tmul (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R)
    (P : Θᵒᵖ ⥤ ModuleCat.{u} R) (x : Γ) (y : Λ) (z : Θ) (m : M.obj (op x)) (n : N.obj (op y))
    (p : P.obj (op z)) :
    ((tensorAssocIso R Γ Λ Θ).hom.app ((M, N), P)).app (op ((x, y), z)) ((m ⊗ₜ[R] n) ⊗ₜ[R] p) =
      m ⊗ₜ[R] (n ⊗ₜ[R] p) := rfl

/-- The commutativity isomorphism is `m ⊗ n ↦ n ⊗ m`. -/
theorem tensorCommIso_hom_tmul (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (N : Λᵒᵖ ⥤ ModuleCat.{u} R)
    (x : Γ) (y : Λ) (m : M.obj (op x)) (n : N.obj (op y)) :
    ((tensorCommIso R Γ Λ).hom.app (M, N)).app (op (x, y)) (m ⊗ₜ[R] n) = n ⊗ₜ[R] m := rfl

variable (Λ) in
/-- The functor `M ↦ M ⊗_R N`. -/
abbrev tensorRight (Γ : Type u) [SmallCategory Γ] (N : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (Γ × Λ)ᵒᵖ ⥤ ModuleCat.{u} R :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj N) ⋙ tensorFunctor R Γ Λ

variable (Γ) in
/-- The functor `N ↦ M ⊗_R N`. -/
abbrev tensorLeft (Λ : Type u) [SmallCategory Λ] (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (Λᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (Γ × Λ)ᵒᵖ ⥤ ModuleCat.{u} R :=
  Functor.prod' ((Functor.const _).obj M) (𝟭 _) ⋙ tensorFunctor R Γ Λ

instance additive_tensorRight (N : Λᵒᵖ ⥤ ModuleCat.{u} R) : (tensorRight Λ Γ N).Additive where
  map_add := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (TensorProduct.map_add_left _ _ _))

instance additive_tensorLeft (M : Γᵒᵖ ⥤ ModuleCat.{u} R) : (tensorLeft Γ Λ M).Additive where
  map_add := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (TensorProduct.map_add_right _ _ _))

/-- `(M ⊕ N) ⊗_R P ≅ (M ⊗_R P) ⊕ (N ⊗_R P)`, by the map with the components `pr₁ ⊗ P` and
`pr₂ ⊗ P`. -/
theorem isIso_tensor_biprod_left (M N : Γᵒᵖ ⥤ ModuleCat.{u} R) (P : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    IsIso (biprod.lift (map (biprod.fst : M ⊞ N ⟶ M) (𝟙 P)) (map (biprod.snd : M ⊞ N ⟶ N) (𝟙 P)) :
      tensor (M ⊞ N) P ⟶ tensor M P ⊞ tensor N P) :=
  isIso_biprod_lift_of_additive (tensorRight Λ Γ P) M N

/-- `P ⊗_R (M ⊕ N) ≅ (P ⊗_R M) ⊕ (P ⊗_R N)`, by the map with the components `P ⊗ pr₁` and
`P ⊗ pr₂`. -/
theorem isIso_tensor_biprod_right (P : Γᵒᵖ ⥤ ModuleCat.{u} R) (M N : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    IsIso (biprod.lift (map (𝟙 P) (biprod.fst : M ⊞ N ⟶ M)) (map (𝟙 P) (biprod.snd : M ⊞ N ⟶ N)) :
      tensor P (M ⊞ N) ⟶ tensor P M ⊞ tensor P N) :=
  isIso_biprod_lift_of_additive (tensorLeft Γ Λ P) M N

/-- The functor `M ↦ M ⊗_R N` preserves colimits. -/
instance preservesColimits_tensorRight (N : Λᵒᵖ ⥤ ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} (tensorRight Λ Γ N) := by
  refine preservesColimits_of_evaluation _ fun a => ?_
  have : PreservesColimitsOfSize.{u, u}
      (MonoidalCategory.tensorRight (N.obj (op a.unop.2))) :=
    preservesColimits_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight (N.obj (op a.unop.2)))
  exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
    ((evaluation _ _).obj (op a.unop.1) ⋙ MonoidalCategory.tensorRight (N.obj (op a.unop.2))))

/-- The functor `N ↦ M ⊗_R N` preserves colimits. -/
instance preservesColimits_tensorLeft (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} (tensorLeft Γ Λ M) := by
  refine preservesColimits_of_evaluation _ fun a => ?_
  exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
    ((evaluation _ _).obj (op a.unop.2) ⋙ MonoidalCategory.tensorLeft (M.obj (op a.unop.1))))

end EIExternal

namespace CatTensor

/-- The functor `M ↦ M ⊗_Γ N`. -/
def leftFunctor (N : Γ ⥤ ModuleCat.{u} R) : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (CatTensor M N)
  map φ := ModuleCat.ofHom (mapLeft φ)
  map_id M := by
    refine ModuleCat.hom_ext (CatTensor.ext fun x m n => ?_)
    exact mapLeft_mk (𝟙 M) x m n
  map_comp φ ψ := by
    refine ModuleCat.hom_ext (CatTensor.ext fun x m n => ?_)
    refine (mapLeft_mk (φ ≫ ψ) x m n).trans ?_
    exact ((congrArg (mapLeft ψ) (mapLeft_mk φ x m n)).trans (mapLeft_mk ψ x _ n)).symm

/-- The functor `N ↦ M ⊗_Γ N`. -/
def rightFunctor (M : Γᵒᵖ ⥤ ModuleCat.{u} R) : (Γ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R where
  obj N := ModuleCat.of R (CatTensor M N)
  map φ := ModuleCat.ofHom (mapRight φ)
  map_id N := by
    refine ModuleCat.hom_ext (CatTensor.ext fun x m n => ?_)
    exact mapRight_mk (𝟙 N) x m n
  map_comp φ ψ := by
    refine ModuleCat.hom_ext (CatTensor.ext fun x m n => ?_)
    refine (mapRight_mk (φ ≫ ψ) x m n).trans ?_
    exact ((congrArg (mapRight ψ) (mapRight_mk φ x m n)).trans (mapRight_mk ψ x m _)).symm

instance additive_leftFunctor (N : Γ ⥤ ModuleCat.{u} R) : (leftFunctor N).Additive where
  map_add {M M' φ ψ} := by
    refine ModuleCat.hom_ext (CatTensor.ext fun x m n => ?_)
    refine (mapLeft_mk (φ + ψ) x m n).trans ?_
    refine (LinearMap.map_add₂ (mk _ N x) _ _ n).trans ?_
    exact congrArg₂ (· + ·) (mapLeft_mk φ x m n).symm (mapLeft_mk ψ x m n).symm

instance additive_rightFunctor (M : Γᵒᵖ ⥤ ModuleCat.{u} R) : (rightFunctor M).Additive where
  map_add {N N' φ ψ} := by
    refine ModuleCat.hom_ext (CatTensor.ext fun x m n => ?_)
    refine (mapRight_mk (φ + ψ) x m n).trans ?_
    refine (map_add (mk M _ x m) _ _).trans ?_
    exact congrArg₂ (· + ·) (mapRight_mk φ x m n).symm (mapRight_mk ψ x m n).symm

/-- `(M ⊕ N) ⊗_Γ P ≅ (M ⊗_Γ P) ⊕ (N ⊗_Γ P)`, by the map with the components `pr₁ ⊗ P` and
`pr₂ ⊗ P`. -/
theorem isIso_biprod_left (M N : Γᵒᵖ ⥤ ModuleCat.{u} R) (P : Γ ⥤ ModuleCat.{u} R) :
    IsIso (biprod.lift (ModuleCat.ofHom (mapLeft (N := P) (biprod.fst : M ⊞ N ⟶ M)))
      (ModuleCat.ofHom (mapLeft (N := P) (biprod.snd : M ⊞ N ⟶ N)))) :=
  isIso_biprod_lift_of_additive (leftFunctor P) M N

/-- `P ⊗_Γ (M ⊕ N) ≅ (P ⊗_Γ M) ⊕ (P ⊗_Γ N)`, by the map with the components `P ⊗ pr₁` and
`P ⊗ pr₂`. -/
theorem isIso_biprod_right (P : Γᵒᵖ ⥤ ModuleCat.{u} R) (M N : Γ ⥤ ModuleCat.{u} R) :
    IsIso (biprod.lift (ModuleCat.ofHom (mapRight (M := P) (biprod.fst : M ⊞ N ⟶ M)))
      (ModuleCat.ofHom (mapRight (M := P) (biprod.snd : M ⊞ N ⟶ N)))) :=
  isIso_biprod_lift_of_additive (rightFunctor P) M N

end CatTensor

end TopComb

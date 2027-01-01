module

public import TopComb.RipsOperations.TotalTensor
public import TopComb.RipsOperations.MetricProduct

/-!
# Künneth for total cohomology

The cross product compares the two sides naturally for arbitrary spaces. For
a factor of finite homology type it is an isomorphism over a field. Combining
it with the comparison by projections gives the Rips version of the lemma in
§3.5.3 of arXiv:2503.17130.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology
open TopComb.OperationStability
open scoped TensorProduct DirectSum Classical

universe u

namespace TopComb.RipsOperations

attribute [local instance high] ModuleCat.hasColimitsOfShape

variable (k : Type u) [Field k] {X Y Z X' Y' : TopCat.{u}}

/-- Finite-dimensional singular homology in every degree. -/
def FiniteType (X : TopCat.{u}) : Prop :=
  ∀ n : ℕ, Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
    (𝟙_ (ModuleCat.{u} k))).obj X)

/-- The graded space of unreduced cohomology. -/
abbrev graded (X : TopCat.{u}) : GradedObject ℕ (ModuleCat.{u} k) := fun n => H k n X

/-- Unreduced cohomology, summed over all degrees. -/
abbrev All (X : TopCat.{u}) := Total (graded k X)

/-- Graded pullback. -/
abbrev gradedPull (f : X ⟶ Y) : graded k Y ⟶ graded k X := fun n => pull k n f

/-- Pullback on total cohomology. -/
abbrev pullAll (f : X ⟶ Y) : All k Y →ₗ[k] All k X := totalMap (gradedPull k f)

theorem pullAll_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : All k Z) :
    pullAll k (f ≫ g) a = pullAll k f (pullAll k g a) := by
  apply DirectSum.ext_component k
  intro n
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f g n) (a n)

/-- The graded cross product with the chain coefficients normalized to the tensor unit. -/
def cross (X Y : TopCat.{u}) :
    GradedObject.Monoidal.tensorObj (graded k X) (graded k Y) ⟶ graded k (X ⊗ Y) :=
  fun n =>
    TopCat.singularCohomologyKunneth X Y (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) k
      (λ_ (𝟙_ (ModuleCat k))).hom n ≫
    TopCat.singularCohomologyChainCoefficientMap (X ⊗ Y) k (𝟙_ (ModuleCat k))
      (λ_ (𝟙_ (ModuleCat k))).inv n

theorem paste {A B C D E F : ModuleCat.{u} k} {a : A ⟶ B} {b : B ⟶ C}
    {c : D ⟶ E} {d : E ⟶ F} {f : A ⟶ D} {g : B ⟶ E} {h : C ⟶ F}
    (s : f ≫ c = a ≫ g) (t : g ≫ d = b ≫ h) : f ≫ (c ≫ d) = (a ≫ b) ≫ h := by
  rw [← Category.assoc, s, Category.assoc, t, Category.assoc]

theorem cross_natural (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    GradedObject.Monoidal.tensorHom (gradedPull k f) (gradedPull k g) n ≫ cross k X Y n =
      cross k X' Y' n ≫ gradedPull k (f ⊗ₘ g) n := by
  exact paste k (TopCat.singularCohomologyKunneth_naturality f g
      (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) k (λ_ (𝟙_ (ModuleCat k))).hom n)
    (TopCat.singularCohomologyChainCoefficientMap_naturality (f ⊗ₘ g) k
      (𝟙_ (ModuleCat k)) (λ_ (𝟙_ (ModuleCat k))).inv n)

theorem cross_iso (Y : TopCat.{u}) (hx : FiniteType k X) (n : ℕ) :
    IsIso (cross k X Y n) := by
  let e := TopCat.singularCohomologyKunnethIso (k := k) X Y n (fun i _ => hx i)
  let b := (X ⊗ Y).singularCohomologyChainCoefficientIso k (𝟙_ (ModuleCat k))
    (λ_ (𝟙_ (ModuleCat k))).symm n
  have he := (e ≪≫ b).isIso_hom
  simp only [e, b, Iso.trans_hom, TopCat.singularCohomologyKunnethIso_hom,
    TopCat.singularCohomologyChainCoefficientIso_hom, Iso.symm_hom] at he
  exact he

theorem totalMap_bijective {V W : GradedObject ℕ (ModuleCat.{u} k)}
    {f : V ⟶ W} (hf : ∀ n, IsIso (f n)) : Function.Bijective (totalMap f) := by
  have h (n : ℕ) : Function.Bijective (f n).hom := ConcreteCategory.bijective_of_isIso (f n)
  exact ⟨(DirectSum.lmap_injective _).mpr (fun i => (h i).1),
    (DirectSum.lmap_surjective _).mpr (fun i => (h i).2)⟩

/-- Cross product on total cohomology. -/
def totalCross (X Y : TopCat.{u}) : (All k X ⊗[k] All k Y) →ₗ[k] All k (X ⊗ Y) :=
  (totalMap (cross k X Y)).comp (totalTensor (graded k X) (graded k Y)).toLinearMap

theorem totalCross_bijective (Y : TopCat.{u}) (hx : FiniteType k X) :
    Function.Bijective (totalCross k X Y) :=
  (totalMap_bijective k (cross_iso k Y hx)).comp (totalTensor _ _).bijective

theorem totalCross_natural (f : X ⟶ X') (g : Y ⟶ Y') (a : All k X' ⊗[k] All k Y') :
    totalCross k X Y (TensorProduct.map (pullAll k f) (pullAll k g) a) =
      pullAll k (f ⊗ₘ g) (totalCross k X' Y' a) := by
  have h := DFunLike.congr_fun (totalTensor_natural (gradedPull k f) (gradedPull k g)) a
  simp only [LinearMap.comp_apply] at h
  unfold totalCross pullAll
  rw [LinearMap.comp_apply, ← h, LinearMap.comp_apply]
  apply DirectSum.ext_component k
  intro n
  exact ConcreteCategory.congr_hom (cross_natural k f g n) _

section Rips

variable (U V : Type u) [MetricSpace U] [MetricSpace V]

/-- Comparison of the two sides of the cohomology formula at scale `r`. -/
def vrCross (r : ℝ) : (All k ((openRips U).obj r) ⊗[k] All k ((openRips V).obj r)) →ₗ[k]
    All k ((openRips (U × V)).obj r) :=
  (pullAll k (projections U V r)).comp (totalCross k _ _)

theorem vrCross_bijective (r : ℝ) (hu : FiniteType k ((openRips U).obj r)) :
    Function.Bijective (vrCross k U V r) :=
  (totalMap_bijective k (f := gradedPull k (projections U V r))
    (projections_iso U V k r)).comp (totalCross_bijective k _ hu)

theorem vrCross_natural {r s : ℝ} (h : r ≤ s)
    (a : All k ((openRips U).obj s) ⊗[k] All k ((openRips V).obj s)) :
    vrCross k U V r (TensorProduct.map (pullAll k ((openRips U).map (homOfLE h)))
      (pullAll k ((openRips V).map (homOfLE h))) a) =
      pullAll k ((openRips (U × V)).map (homOfLE h)) (vrCross k U V s a) := by
  unfold vrCross
  rw [LinearMap.comp_apply, LinearMap.comp_apply, totalCross_natural,
    ← pullAll_comp, ← pullAll_comp, projections_natural]

end Rips

end TopComb.RipsOperations

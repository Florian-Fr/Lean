module

public import TopComb.Cohomology.Integral.Monomials
import TauCeti.Algebra.Homology.Monoidal.Cup
import all TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import all TauCeti.Algebra.Homology.LinearYoneda
import all Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Singular

public section

/-!
# Change of coefficients and cup products

Changing the target coefficients of singular cochains commutes with
pullback, the Kronecker pairing and cup product for compatible pairings.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CupCoefficientChange.lean`.
-/

noncomputable section
namespace TopComb.Geometry.IntegralCup

open CategoryTheory MonoidalCategory TauCeti Postnikov
attribute [local instance 1500] ModuleCat.instLinear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B E A' B' E' : Coeff}

abbrev chains (X : Type) [TopologicalSpace X] :=
  (TopCat.toSSet.obj (_root_.TopCat.of X)).chainComplex integers

/-- Postcompose singular cochains with a morphism of coefficient groups. -/
abbrev changeCoeff (f : A ⟶ B) (n : ℕ) : H X A n ⟶ H X B n :=
  HomologicalComplex.homologyMap ((chains X).linearYonedaObjMap ℤ f) n

@[simp] theorem change_id (n : ℕ) (x : H X A n) : changeCoeff (𝟙 A) n x = x := by
  simp [changeCoeff, _root_.ChainComplex.linearYonedaObjMap_id]

theorem change_pull (u : C(X,Y)) (g : A ⟶ B) (n : ℕ) (x : H Y A n) :
    pull u _ n (changeCoeff g n x) = changeCoeff g n (pull u _ n x) := by
  let f := SSet.chainComplexMap (TopCat.toSSet.map (_root_.TopCat.ofHom u)) integers
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n
  have h := (Functor.whiskerRight (_root_.ChainComplex.linearYonedaObjFunctorMap ℤ f) F).naturality g
  exact ConcreteCategory.congr_hom h x

/-- Naturality in both input coefficients and the output coefficients. -/
theorem change_cup (f : A ⟶ A') (g : B ⟶ B') (t : E ⟶ E')
    (μ : A ⊗ B ⟶ E) (ν : A' ⊗ B' ⟶ E') (ht : μ ≫ t = f ▷ B ≫ A' ◁ g ≫ ν)
    {p q d : ℕ} (h : p+q=d) (a : H X A p) (b : H X B q) :
    changeCoeff t d (cup μ h a b) = cup ν h (changeCoeff f p a) (changeCoeff g q b) := by
  let K := chains X
  let D : K ⟶ HomologicalComplex.tensorObj K K := (_root_.TopCat.of X).alexanderWhitneyDiagonal (λ_ integers).inv
  simp only [cup, TauCeti.singularCup_def]
  change HomologicalComplex.homologyMap (K.linearYonedaObjMap ℤ t) d
      (TauCeti.ChainComplex.cup ℤ D μ p q d h a b) =
    TauCeti.ChainComplex.cup ℤ D ν p q d h _ _
  obtain ⟨a,rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (K.linearYonedaObj ℤ A) p a
  obtain ⟨b,rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (K.linearYonedaObj ℤ B) q b
  unfold changeCoeff
  erw [TauCeti.ChainComplex.cup_homologyπ, _root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply,
    _root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply,
    _root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply, TauCeti.ChainComplex.cup_homologyπ]
  apply congrArg ((K.linearYonedaObj ℤ E').homologyπ d)
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [_root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply, TauCeti.ChainComplex.iCycles_cupCycles,
    TauCeti.ChainComplex.iCycles_cupCycles, _root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply,
    _root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply]
  erw [TauCeti.ChainComplex.cupCochain_apply, TauCeti.ChainComplex.cupCochain_apply, Category.assoc,
    TauCeti.ChainComplex.tensorCochain_comp, ht, TauCeti.ChainComplex.tensorCochain_whiskerRight_comp,
    TauCeti.ChainComplex.tensorCochain_whiskerLeft_comp]

theorem change_prod_right (g : integers ⟶ B) {p q d : ℕ} (h : p+q=d) (a : IH X p) (b : IH X q) :
    changeCoeff g d (prod h a b) = cup (λ_ B).hom h a (changeCoeff g q b) := by
  have ht : (λ_ integers).hom ≫ g = (𝟙 integers) ▷ integers ≫ integers ◁ g ≫ (λ_ B).hom := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro i j
    exact g.hom.map_smul i j
  simpa only [change_id] using change_cup (𝟙 integers) g g (λ_ integers).hom (λ_ B).hom ht h a b

/-- Nonzero integral evaluation survives any injective coefficient map. -/
theorem change_nonzero_of_pair {d : ℕ} (a : IH X d) (h : pairsNonzero a)
    (g : integers ⟶ B) (hg : Function.Injective g) : changeCoeff g d a ≠ 0 := by
  obtain ⟨c,hc⟩ := h
  intro he
  have eq := _root_.TopCat.singularKronecker_coefficient_naturality (_root_.TopCat.of X) ℤ g d a
  change (_root_.TopCat.of X).singularKronecker ℤ d (changeCoeff g d a) = _ at eq
  rw [he,map_zero] at eq
  apply hc
  apply hg
  rw [map_zero]
  exact (ConcreteCategory.congr_hom eq c).symm

end TopComb.Geometry.IntegralCup

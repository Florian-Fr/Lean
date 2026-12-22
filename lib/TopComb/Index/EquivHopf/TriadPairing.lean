module

public import TopComb.Index.EquivHopf.TriadCap
public import TopComb.Index.EquivHopf.LocalProduct
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker

/-!
# Evaluating a relative class on a triad cap product

For a triad `(X, U, V)`, the second class in the Kronecker formula is relative
to `V`. We first check the coefficient action on relative chains, then compare
the small-chain representatives of the cap and the relative cup. In a product
of pointed spaces the resulting evaluation is the pairing with `pointCup`,
with the normal factor first as in the tube model of Lemma 3.2 of Kushkuley
and Balanov.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TopPair Set HomologicalComplex
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-! ## Integral coefficient action -/

/-- Tensoring with the lifted integer coefficients has the same unit as
tensoring with the integers. -/
private def intUnit (M : ModuleCat.{0} ℤ) : M ≅ intCoeff ⊗ M :=
  (λ_ M).symm ≪≫ whiskerRightIso (ULift.moduleEquiv (M := ℤ) (R := ℤ)).symm.toModuleIso M

@[reassoc]
private theorem intUnit_natural {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) :
    f ≫ (intUnit N).hom = (intUnit M).hom ≫ (intCoeff ◁ f) := by
  ext x
  rfl

@[reassoc]
private theorem intUnit_intMul : (intUnit intCoeff).hom ≫ intMul.hom = 𝟙 _ := by
  ext x
  change ((1 : ℤ) * x.down) = x.down
  exact one_mul _

@[reassoc]
private theorem intUnit_chainComplexPairing (X : SSet.{0}) (q : ℕ) :
    (intUnit ((X.chainComplex intCoeff).X q)).hom ≫ (X.chainComplexPairing intMul.hom).f q =
      𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [intUnit_natural_assoc, SSet.whiskerLeft_ιChainComplex_chainComplexPairing_f,
    intUnit_intMul_assoc, Category.comp_id]

@[reassoc]
private theorem intUnit_relativePairing (P : SSetPair.{0}) (q : ℕ) :
    (intUnit ((P.chainComplex intCoeff).X q)).hom ≫ (P.chainComplexPairing intMul.hom).f q =
      𝟙 _ := by
  rw [← cancel_epi ((P.chainComplexπ intCoeff).f q), intUnit_natural_assoc,
    SSetPair.whiskerLeft_chainComplexπ_f_chainComplexPairing_f, intUnit_chainComplexPairing_assoc,
    Category.comp_id]

/-- A relative cochain commutes with the integral coefficient action. -/
theorem relativePairing_comp_cochain (P : SSetPair.{0}) (q : ℕ)
    (b : (P.chainComplex intCoeff).X q ⟶ intCoeff) :
    (P.chainComplexPairing intMul.hom).f q ≫ b = (intCoeff ◁ b) ≫ intMul.hom := by
  rw [← cancel_epi (intUnit ((P.chainComplex intCoeff).X q)).hom, intUnit_relativePairing_assoc,
    ← intUnit_natural_assoc, intUnit_intMul, Category.comp_id]

/-! ## Pairing on a triad -/

section Triad

variable {X : TopCat.{0}} {U V : Set X} {p q n : ℕ}

/-- The Kronecker pairing on small chains is evaluation of the cup product
along the diagonal with two relative factors. -/
theorem smallTriadCap_comp_singularKronecker (h : p + q = n)
    (a : (ofSubset U).singularCohomology intCoeff ℤ intCoeff p)
    (b : (ofSubset V).singularCohomology intCoeff ℤ intCoeff q) :
    smallTriadCap ℤ intMul.inv intMul.hom U V p q n h a ≫
        (ofSubset V).singularKronecker ℤ q b =
      TauCeti.ChainComplex.kronecker ℤ
        ((X.smallSingularSubcomplex ![U, V]).pair.chainComplex intCoeff) intCoeff n
        (TauCeti.ChainComplex.cup ℤ (TopCat.relativeAlexanderWhitneyDiagonal U V intMul.inv)
          intMul.hom p q n h a b) := by
  obtain ⟨α, rfl⟩ := moduleCat_homologyπ_surjective _ p a
  obtain ⟨β, rfl⟩ := moduleCat_homologyπ_surjective _ q b
  rw [smallTriadCap, TopPair.singularKronecker_def]
  refine TauCeti.ChainComplex.cap_comp_kronecker _ _ _ p q n h α β β ?_
  exact relativePairing_comp_cochain _ q _

/-- The Kronecker formula for an integral cap on a triad. Both classes may
be relative, provided the two members are open in their union. -/
theorem triadCap_comp_singularKronecker_of_isOpen_in_union
    (he : IsExcisiveTriad intCoeff U V)
    (hu : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hv : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (h : p + q = n) (a : (ofSubset U).singularCohomology intCoeff ℤ intCoeff p)
    (b : (ofSubset V).singularCohomology intCoeff ℤ intCoeff q) :
    triadCap ℤ intMul.inv intMul.hom he p q n h a ≫ (ofSubset V).singularKronecker ℤ q b =
      (ofSubset (U ∪ V)).singularKronecker ℤ n
        (TopCat.singularRelativeCup ℤ intMul.inv intMul.hom U V hu hv p q n h a b) := by
  have := he n
  let i := TopCat.smallSingularSubcomplexPairToUnion U V
  let c := TopCat.singularRelativeCup ℤ intMul.inv intMul.hom U V hu hv p q n h a b
  have hc : SSetPair.homologyMap i intCoeff n ≫ (ofSubset (U ∪ V)).singularKronecker ℤ n c =
      TauCeti.ChainComplex.kronecker ℤ
        ((X.smallSingularSubcomplex ![U, V]).pair.chainComplex intCoeff) intCoeff n
        (homologyMap (SSetPair.cochainComplexMap (R := intCoeff) (k := ℤ) (M := intCoeff) i)
          n c) := by
    rw [TopPair.singularKronecker_def]
    exact (TauCeti.ChainComplex.kronecker_naturality (SSetPair.chainComplexMap i intCoeff)
      n c).symm
  dsimp only [i, c] at hc
  rw [TopCat.homologyMap_cochainComplexMap_singularRelativeCup] at hc
  rw [← cancel_epi (SSetPair.homologyMap (TopCat.smallSingularSubcomplexPairToUnion U V)
    intCoeff n), smallToUnion_triadCap_assoc, smallTriadCap_comp_singularKronecker, hc]

/-- Evaluating a relative class on a triad cap is evaluation of the relative
cup on the original homology class. -/
theorem triadCap_comp_singularKronecker (hu : IsOpen U) (hv : IsOpen V)
    (h : p + q = n) (a : (ofSubset U).singularCohomology intCoeff ℤ intCoeff p)
    (b : (ofSubset V).singularCohomology intCoeff ℤ intCoeff q) :
    triadCap ℤ intMul.inv intMul.hom (isExcisiveTriad_of_isOpen intCoeff hu hv) p q n h a ≫
        (ofSubset V).singularKronecker ℤ q b =
      (ofSubset (U ∪ V)).singularKronecker ℤ n
        (TopCat.singularRelativeCup ℤ intMul.inv intMul.hom U V
          (hu.preimage continuous_subtype_val) (hv.preimage continuous_subtype_val) p q n h a b) :=
  triadCap_comp_singularKronecker_of_isOpen_in_union _ _ _ h a b

end Triad

/-- At a point of a product, cap first with the pulled back normal class,
project to the base and evaluate the tangential class. This is evaluation
on the product of the two local classes in that order. -/
theorem triadCap_pointCup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] {x : X} {y : Y} {p q n : ℕ}
    (he : IsExcisiveTriad intCoeff ((fst (TopCat.of X) (TopCat.of Y)) ⁻¹' {x}ᶜ)
      ((snd (TopCat.of X) (TopCat.of Y)) ⁻¹' {y}ᶜ))
    (h : p + q = n) (a : PointClass x p) (b : PointClass y q)
    (z : ((pointPair (x, y)).singularHomology intCoeff n : ModuleCat ℤ)) :
    (pointPair y).singularKronecker ℤ q b
      (TopPair.singularHomologyMap
        (ofSubsetMap (snd (TopCat.of X) (TopCat.of Y)) (mapsTo_preimage _ {y}ᶜ)) intCoeff q
        (triadCap ℤ intMul.inv intMul.hom he p q n h
          (TopPair.singularCohomologyMap
            (ofSubsetMap (fst (TopCat.of X) (TopCat.of Y)) (mapsTo_preimage _ {x}ᶜ)) p a)
          (TopPair.singularHomologyMap
            (ofSubsetMap (𝟙 (TopCat.of (X × Y))) (point_compl_subset x y)) intCoeff n z))) =
      (pointPair (x, y)).singularKronecker ℤ n (pointCup h a b) z := by
  erw [pointCup, TopCat.singularRelativeCupPullback_apply, TopPair.singularKronecker_naturality,
    ← triadCap_comp_singularKronecker_of_isOpen_in_union he,
    TopPair.singularKronecker_naturality]
  rfl

end TopComb.EquivHopf

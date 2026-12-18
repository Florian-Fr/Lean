module

public import TopComb.Cohomology.SimplicialRelativeCapExcision
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality

@[expose] public section

/-!
# Computing compact-support cap duality on a small simplicial pair

A relative fundamental class of a compact set can be represented in the
singular pair relative to the small chains of two subsets of its complement.
The duality map at that compact support is then computed by the simplicial
relative cap product with the representative.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory TauCeti TopologicalSpace
  TopCat

namespace TopComb

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- Compare the small pair for two subsets of a complement with the pair of the whole complement. -/
abbrev smallSingularPairToComplement {X : TopCat.{0}} {A B K : Set X} (h : A ∪ B ⊆ Kᶜ) :
    (X.smallSingularSubcomplex ![A, B]).pair ⟶ TopPair.toSSetPair.obj (TopPair.ofSubset Kᶜ) :=
  smallSingularSubcomplexPairToUnion A B ≫ TopPair.toSSetPair.map
    (TopPair.ofSubsetMap (𝟙 X) (fun _ hx => h hx))

/-- When the two open sets cover the complement, the small pair computes the relative homology
of that complement. -/
theorem isIso_smallSingularPairToComplement_homologyMap {X : TopCat.{0}} {A B K : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (h : A ∪ B = Kᶜ) (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (SSetPair.homologyMap (smallSingularPairToComplement h.le) R n) := by
  let f := smallSingularSubcomplexPairToUnion A B
  let g : TopPair.ofSubset (A ∪ B) ⟶ TopPair.ofSubset Kᶜ :=
    TopPair.ofSubsetMap (𝟙 X) (fun _ hx => h.le hx)
  have hleft : QuasiIso (SSet.chainComplexMap f.left R) := by
    rw [show f.left = smallSingularSubcomplexToUnion A B from smallSingularSubcomplexPairToUnion_left A B]
    exact quasiIso_chainComplexMap_smallSingularSubcomplexToUnion R A B
      (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
  have hisoRight : IsIso (SSet.chainComplexMap f.right R) := by
    rw [show SSet.chainComplexMap f.right R = 𝟙 _ from
      chainComplexMap_smallSingularSubcomplexPairToUnion_right R A B]
    exact IsIso.id _
  have hright : QuasiIso (SSet.chainComplexMap f.right R) := quasiIso_of_isIso _
  have : IsIso (SSetPair.homologyMap f R n) := SSetPair.isIso_homologyMap_of_quasiIso f R n
  have hiso {E F : Set X} (hEF : E = F) :
      IsIso (TopPair.ofSubsetMap (𝟙 X) (fun _ hx => hEF.le hx)) := by
    subst F
    exact TopPair.ofSubsetMap_id (fun _ hx => hx) ▸ inferInstanceAs (IsIso (𝟙 (TopPair.ofSubset E)))
  have : IsIso g := hiso h
  change IsIso (SSetPair.homologyMap (f ≫ TopPair.toSSetPair.map g) R n)
  rw [SSetPair.homologyMap_comp]
  infer_instance

/-- Cap duality on the image of a compactly supported cohomology class is the
cap product in the small simplicial pair with any representative of the
fundamental class there. -/
theorem dualityMap_eq_simplicialRelativeCap_of_fundamental_representative
    {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
    (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ)
    (K : Compacts (TopCat.of M)) {A B : Set (TopCat.of M)} (hAB : A ∪ B ⊆ (K : Set (TopCat.of M))ᶜ)
    (p q : ℕ) (h : p + q = n)
    (z : ↑(((TopCat.of M).smallSingularSubcomplex ![A, B]).pair.homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n))
    (hz : SSetPair.homologyMap (smallSingularPairToComplement hAB) (ModuleCat.of ℤ (ULift.{0} ℤ)) n z =
      o.fundamentalClassOn hn K.isCompact)
    (α : (TopPair.ofSubset (K : Set (TopCat.of M))ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    o.dualityMap hn L p q h (compactSupportCohomologyι p K α) =
      (simplicialRelativeCap ((TopCat.of M).smallSingularSubcomplex ![A, B]).pair ℤ
          (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom p q n h
          (HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (smallSingularPairToComplement hAB)) p α)).hom
        z := by
  let f := smallSingularPairToComplement hAB
  let P := TopPair.ofSubset (K : Set (TopCat.of M))ᶜ
  let g : TopPair.ofSubset (A ∪ B) ⟶ P :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (fun _ hx => hAB hx)
  have hg : (TopPair.toSSetPair.map g).right = 𝟙 (toSSet.obj (TopCat.of M)) := by
    exact (TopPair.toSSetPair_map_right g).trans
      ((congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst _ _)).trans
        (CategoryTheory.Functor.map_id _ _))
  have hright : f.right = 𝟙 (toSSet.obj (TopCat.of M)) := by
    change (smallSingularSubcomplexPairToUnion A B).right ≫ (TopPair.toSSetPair.map g).right = _
    exact (congrArg₂ (fun (a b : toSSet.obj (TopCat.of M) ⟶ toSSet.obj (TopCat.of M)) => a ≫ b)
      (smallSingularSubcomplexPairToUnion_right A B) hg).trans (Category.id_comp _)
  have hlo : SSet.homologyMap f.right L q = 𝟙 ((toSSet.obj (TopCat.of M)).homology L q) :=
    (congrArg (SSet.homologyMap · L q) hright).trans (SSet.homologyMap_id (toSSet.obj (TopCat.of M)) L q)
  have hnat := simplicialRelativeCap_naturality f ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom p q n h α
  have hcomp : simplicialRelativeCap ((TopCat.of M).smallSingularSubcomplex ![A, B]).pair ℤ
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom p q n h (HomologicalComplex.homologyMap (SSetPair.cochainComplexMap f) p α) =
      SSetPair.homologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫ P.singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom p q n h α := by
    refine ((congrArg (_ ≫ ·) hlo).trans (Category.comp_id _)).symm.trans (hnat.trans ?_)
    exact congrArg (fun g => SSetPair.homologyMap f _ n ≫ g α)
      (simplicialRelativeCap_toSSetPair P ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom p q n h)
  have he := ConcreteCategory.congr_hom hcomp z
  change (simplicialRelativeCap ((TopCat.of M).smallSingularSubcomplex ![A, B]).pair ℤ
      (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom p q n h
      (HomologicalComplex.homologyMap (SSetPair.cochainComplexMap f) p α)).hom z =
    (SSetPair.homologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
      P.singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom p q n h α).hom z at he
  have hz' : (SSetPair.homologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom z =
      o.fundamentalClassOn hn K.isCompact := hz
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hz'] at he
  exact (o.dualityMap_compactSupportCohomologyι_apply hn L p q h K α).trans he.symm

end TopComb

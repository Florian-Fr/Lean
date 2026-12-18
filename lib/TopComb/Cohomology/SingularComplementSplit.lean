module

public import TopComb.Cohomology.SingularComplementPairComparison
public import TopComb.Cohomology.ComplementMayerVietorisCochains

@[expose] public section

/-! # The singular complement boundary on split cochains -/

noncomputable section

open CategoryTheory HomologicalComplex Simplicial TopCat

universe w v u

namespace TopComb

variable {X : TopCat.{w}} {k : Type u} [CommRing k]

/-- Restrict the connecting class to simplices contained in one of the two
complements. The restricted class is represented by the coboundary of the
first summand of a cochain split with the two relative support conditions. -/
theorem singularCohomologyComplMayerVietorisδ_homologyπ_of_split
    (R M : ModuleCat.{max w v} k) {S T : Set X} (hS : IsClosed S) (hT : IsClosed T) (n : ℕ)
    (a : (TopPair.ofSubset (S ∪ T)ᶜ).singularCohomology R k M n)
    (z : ((TopPair.ofSubset (Sᶜ ∩ Tᶜ)).singularCochainComplex R k M).cycles n)
    (hz : (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (Set.compl_union S T).ge) n).hom a =
      (((TopPair.ofSubset (Sᶜ ∩ Tᶜ)).singularCochainComplex R k M).homologyπ n).hom z)
    (α β : ((toSSet.obj X).chainComplex R).X n ⟶ M)
    (hab : α + β = ((TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ ∩ Tᶜ))).chainComplexπ R).f n ≫
      (((TopPair.ofSubset (Sᶜ ∩ Tᶜ)).singularCochainComplex R k M).iCycles n).hom z)
    (ha : (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Sᶜ))) R).f n ≫ α = 0)
    (hb : (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Tᶜ))) R).f n ≫ β = 0)
    (hda : (SSet.chainComplexMap (X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).ι R).f (n + 1) ≫
      ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ α = 0) :
    ∃ z' : (((X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).pair.chainComplex R).linearYonedaObj k M).cycles (n + 1),
      ((X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).pair.chainComplexπ R).f (n + 1) ≫
        ((((X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).pair.chainComplex R).linearYonedaObj k M).iCycles
          (n + 1)).hom z' = ((toSSet.obj X).chainComplex R).d (n + 1) n ≫ α ∧
      (singularCohomologyComplMayerVietorisδ R k M hS hT n (n + 1) rfl ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (Set.compl_inter S T).ge) (n + 1) ≫
        homologyMap (SSetPair.cochainComplexMap (smallSingularSubcomplexPairToUnion Sᶜ Tᶜ)) (n + 1)).hom a =
        ((((X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).pair.chainComplex R).linearYonedaObj k M).homologyπ
          (n + 1)).hom z' := by
  have hmonoLeft := mono_singularComplementPairInclusion_left (Set.inter_subset_left : Sᶜ ∩ Tᶜ ⊆ Sᶜ)
  have hmonoRight := mono_singularComplementPairInclusion_right (Set.inter_subset_left : Sᶜ ∩ Tᶜ ⊆ Sᶜ)
  have hmonoI : Mono (TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ ∩ Tᶜ))).hom :=
    (TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ ∩ Tᶜ))).prop
  have hmonoA : Mono (TopPair.toSSetPair.obj (TopPair.ofSubset Sᶜ)).hom :=
    (TopPair.toSSetPair.obj (TopPair.ofSubset Sᶜ)).prop
  have hmonoB : Mono (TopPair.toSSetPair.obj (TopPair.ofSubset Tᶜ)).hom :=
    (TopPair.toSSetPair.obj (TopPair.ofSubset Tᶜ)).prop
  obtain ⟨z', hcochain, hclass⟩ := @mayerVietorisCochainδ_homologyπ_of_same_ambient_split
    k _ (toSSet.obj X) _ _ _ _ (TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ ∩ Tᶜ))).hom
    (TopPair.toSSetPair.obj (TopPair.ofSubset Sᶜ)).hom
    (TopPair.toSSetPair.obj (TopPair.ofSubset Tᶜ)).hom
    (X.smallSingularSubcomplex ![Sᶜ, Tᶜ]).ι hmonoI hmonoA hmonoB inferInstance
    (singularComplementPairInclusion (Set.inter_subset_left : Sᶜ ∩ Tᶜ ⊆ Sᶜ))
    (singularComplementPairInclusion (Set.inter_subset_right : Sᶜ ∩ Tᶜ ⊆ Tᶜ))
    (singularSmallComplementPairInclusion Sᶜ Tᶜ (i := 0) (Matrix.cons_val_zero _ _).superset)
    (singularSmallComplementPairInclusion Sᶜ Tᶜ (i := 1)
      ((Matrix.cons_val_one _ _).trans (Matrix.cons_val_zero _ _)).superset)
    (singularComplementSquare_isPushout_left Sᶜ Tᶜ) hmonoLeft
    (singularComplementSquare_isPushout_right Sᶜ Tᶜ) hmonoRight
    (singularComplementPairInclusion_right Set.inter_subset_left)
    (singularComplementPairInclusion_right Set.inter_subset_right) rfl rfl R M n z α β hab ha hb hda
  refine ⟨z', hcochain, ?_⟩
  rw [← singularSmallComplementMayerVietorisδ_eq_compl R k M hS hT n, ModuleCat.hom_comp, LinearMap.comp_apply, hz]
  exact hclass

end TopComb

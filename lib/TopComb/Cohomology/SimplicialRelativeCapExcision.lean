module

public import TopComb.Cohomology.SimplicialRelativeCap
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair

@[expose] public section

/-!
# Cap product and the small-pair comparison for two subspaces

The small singular pair formed using the simplices of two subspaces has
the same ambient singular simplicial set as the pair formed using their
union. The relative cap product commutes with the resulting comparison.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory TopCat

universe w v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {R S T M N : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

/-- The cap with chains relative to simplices in `A` or `B` is the cap with
chains relative to `A ∪ B`, after pushing the homology class to the union
and pulling the cohomology class back to the small pair. -/
theorem simplicialRelativeCap_smallSingularSubcomplexPairToUnion {X : TopCat.{w}} (A B : Set X)
    (k : Type v) [Ring k] [Linear k C] [MonoidalLinear k C]
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (α : (TopPair.ofSubset (A ∪ B)).singularCohomology R k M p) :
    simplicialRelativeCap (X.smallSingularSubcomplex ![A, B]).pair k u μ p q n h
        (HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (smallSingularSubcomplexPairToUnion A B)) p α) =
      SSetPair.homologyMap (smallSingularSubcomplexPairToUnion A B) T n ≫
        (TopPair.ofSubset (A ∪ B)).singularCap k u μ p q n h α := by
  have hnat := simplicialRelativeCap_naturality (smallSingularSubcomplexPairToUnion A B) k u μ p q n h α
  have hid : SSet.homologyMap (smallSingularSubcomplexPairToUnion A B).right N q =
      𝟙 ((toSSet.obj X).homology N q) :=
    (congrArg (SSet.homologyMap · N q) (smallSingularSubcomplexPairToUnion_right A B)).trans
      (SSet.homologyMap_id (toSSet.obj X) N q)
  refine ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _)).symm.trans (hnat.trans ?_)
  exact congrArg (fun f => SSetPair.homologyMap (smallSingularSubcomplexPairToUnion A B) T n ≫ f α)
    (simplicialRelativeCap_toSSetPair (TopPair.ofSubset (A ∪ B)) k u μ p q n h)

/-- Cohomology and homology in the small pair evaluate under cap to the same
absolute class as their excision counterparts in the union pair. -/
theorem simplicialRelativeCap_smallSingularSubcomplexPairToUnion_iso {X : TopCat.{w}}
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (k : Type v) [Ring k] [Linear k C] [MonoidalLinear k C]
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (β : (((X.smallSingularSubcomplex ![A, B]).pair.chainComplex R).linearYonedaObj k M).homology p) :
    let e := @asIso _ _ _ _ _
      (isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion R k M A B
        (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) p)
    simplicialRelativeCap (X.smallSingularSubcomplex ![A, B]).pair k u μ p q n h β =
      SSetPair.homologyMap (smallSingularSubcomplexPairToUnion A B) T n ≫
        (TopPair.ofSubset (A ∪ B)).singularCap k u μ p q n h (e.inv β) := by
  dsimp only
  let := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion R k M A B
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) p
  let e := asIso (HomologicalComplex.homologyMap
    (SSetPair.cochainComplexMap (R := R) (k := k) (M := M) (smallSingularSubcomplexPairToUnion A B)) p)
  have hb : e.hom (e.inv β) = β := e.inv_hom_id_apply β
  have he := simplicialRelativeCap_smallSingularSubcomplexPairToUnion A B k u μ p q n h (e.inv β)
  change simplicialRelativeCap (X.smallSingularSubcomplex ![A, B]).pair k u μ p q n h
    (e.hom (e.inv β)) = _ at he
  rw [hb] at he
  exact he

end TopComb

module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# Restrictions of relative cup products

For open subsets `U`, `V` of a space `X` the relative cup product of `a ∈ Hᵖ(X, U)` and
`b ∈ H^q(X, V)` lies in `Hⁿ(X, U ∪ V)`. Its restriction to `(X, V)` is the product of `b` with the
image of `a` in the absolute group `Hᵖ(X)` (`TopCat.restrict_singularRelativeCup`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TopCat

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace TopCat

variable {X : TopCat.{w}}

/-- The map from the pair `(X, V)` to `X` relative to the simplices in `U` or in `V`. -/
def toSmallSecond (U V : Set X) : TopPair.toSSetPair.obj (TopPair.ofSubset V) ⟶
    (X.smallSingularSubcomplex ![U, V]).pair :=
  SSetPair.homMk (toSmallSingularSubcomplex ![U, V] (i := 1)
      ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) (𝟙 _)
    ((toSmallSingularSubcomplex_ι _ _).trans (Category.comp_id _).symm)

theorem toSmallSecond_right (U V : Set X) : (toSmallSecond U V).right = 𝟙 (toSSet.obj X) :=
  rfl

theorem toSmallSecond_comp (U V : Set X) (h : Set.MapsTo (𝟙 X : X ⟶ X) V (U ∪ V)) :
    toSmallSecond U V ≫ smallSingularSubcomplexPairToUnion U V =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h) := by
  have hr : (toSmallSecond U V ≫ smallSingularSubcomplexPairToUnion U V).right =
      (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h)).right := by
    rw [TopPair.toSSetPair_map_right, MorphismProperty.Comma.comp_right,
      smallSingularSubcomplexPairToUnion_right, TopPair.ofSubsetMap_fst]
    exact (Category.comp_id _).trans (toSSet.map_id X).symm
  refine MorphismProperty.Arrow.Hom.ext ?_ hr
  have : Mono (TopPair.toSSetPair.obj (TopPair.ofSubset (U ∪ V))).hom :=
    (TopPair.toSSetPair.obj (TopPair.ofSubset (U ∪ V))).prop
  rw [← cancel_mono (TopPair.toSSetPair.obj (TopPair.ofSubset (U ∪ V))).hom]
  refine (Arrow.w (toSmallSecond U V ≫ smallSingularSubcomplexPairToUnion U V).hom).trans
    (Eq.trans ?_ (Arrow.w (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h)).hom).symm)
  exact congrArg _ hr

theorem toSmallSecond_diagonal {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [MonoidalCategory C] [MonoidalPreadditive C] {R S T : C} (U V : Set X) (u : T ⟶ R ⊗ S) :
    SSetPair.chainComplexMap (toSmallSecond U V) T ≫ relativeAlexanderWhitneyDiagonal U V u =
      (TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u ≫
        ((TopPair.ofSubset U).singularChainComplexπ R ⊗ₘ 𝟙 _) := by
  rw [← cancel_epi ((TopPair.ofSubset V).singularChainComplexπ T)]
  have h1 : (TopPair.ofSubset V).singularChainComplexπ T ≫
      SSetPair.chainComplexMap (toSmallSecond U V) T =
        (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T := by
    refine (SSetPair.chainComplexπ_naturality T (toSmallSecond U V)).symm.trans ?_
    refine (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (chainComplexπ_relativeAlexanderWhitneyDiagonal U V u).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _)
    ((TopPair.ofSubset V).singularChainComplexπ_rightAlexanderWhitneyDiagonal u)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (X.alexanderWhitneyDiagonal u ≫ ·) ?_
  exact ((MonoidalCategory.whiskerLeft_comp_tensorHom
    ((TopPair.ofSubset U).singularChainComplexπ R) ((TopPair.ofSubset V).singularChainComplexπ S)
    (𝟙 _)).trans (congrArg (_ ⊗ₘ ·) (Category.comp_id _))).symm

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C} (k : Type*) [CommRing k] [Linear k C]
  [MonoidalLinear k C]

/-- **The restriction of a relative cup product** `a ⌣ b ∈ Hⁿ(X, U ∪ V)` to `(X, V)` is the product
of the image of `a` in `Hᵖ(X)` with `b`. -/
theorem restrict_singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (U V : Set X)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (hVV : Set.MapsTo (𝟙 X : X ⟶ X) V (U ∪ V)) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) hVV) n
        (singularRelativeCup k u μ U V hU hV p q n h a b) =
      (TopPair.ofSubset V).singularCup k u μ p q n h
        ((TopPair.ofSubset U).singularCohomologyπ R k M p a) b := by
  have h1 : TopPair.singularCohomologyMap (R := T) (k := k) (M := L)
      (TopPair.ofSubsetMap (𝟙 X) hVV) n =
      homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
        (smallSingularSubcomplexPairToUnion U V)) n ≫
          homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
            (toSmallSecond U V)) n := by
    rw [TopPair.singularCohomologyMap_eq, ← homologyMap_comp, ← SSetPair.cochainComplexMap_comp,
      toSmallSecond_comp U V hVV]
  rw [h1, ConcreteCategory.comp_apply, homologyMap_cochainComplexMap_singularRelativeCup]
  refine (TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _
    (toSmallSecond_diagonal U V u) p q n h a b).symm.trans ?_
  rw [TopPair.singularCup_def]
  refine congrArg₂ (fun x y => TauCeti.ChainComplex.cup k
    ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u) μ p q n h x y) ?_ ?_
  · rw [TopPair.singularCohomologyπ, TopPair.singularCochainComplexShortComplex_f_eq]
    rfl
  · have h2 : homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
        (𝟙 ((TopPair.ofSubset V).singularChainComplex S)).op) q = 𝟙 _ := by
      rw [op_id, CategoryTheory.Functor.map_id, homologyMap_id]
    exact ConcreteCategory.congr_hom h2 b

end TopCat

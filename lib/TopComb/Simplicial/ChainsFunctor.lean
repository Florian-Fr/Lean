module

public import TopComb.LefschetzFixedPoint.SimplicialNaturality
public import TopComb.Simplicial.CategoricalProduct

/-!
# Chains and homology as functors on simplicial complexes

* `SimplicialComplexCat.chainComplex R`: the functor that sends a simplicial complex to its
  simplicial chain complex with coefficients in `R`, and a simplicial map `f` to the chain map
  `[v₀, …, vₙ] ↦ [f v₀, …, f vₙ]`, where the right-hand side is zero if two vertices agree. The
  chains are TauCeti's ordered chains: the `n`-chains have the `n`-simplices as a basis, oriented by
  an auxiliary linear order of the vertices.
* `SimplicialComplexCat.chains R n`, `SimplicialComplexCat.homology R n`: the functors of `n`-chains
  and of simplicial homology.
* `SimplicialComplexCat.chainsIso`: the module of `n`-chains is free on the `n`-simplices.
* `SimplicialComplexCat.realization`: the functor of geometric realization.
* `SimplicialComplexCat.homologyIsoSingular`: **simplicial homology is naturally isomorphic to the
  singular homology of the realization**.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex
open AbstractSimplicialComplex (Realization RealizationCell)

universe u v

namespace TopComb.SimplicialComplexCat

/-- An auxiliary linear order of the vertices of a complex. -/
abbrev vertexOrder (X : SimplicialComplexCat.{u}) : LinearOrder X.carrier :=
  letI o : LinearOrder X.carrier :=
    @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)
  { o with
    toDecidableEq := Classical.decEq _
    compare_eq_compareOfLessAndEq := fun a b => by
      rw [o.compare_eq_compareOfLessAndEq]
      congr }

attribute [local instance] vertexOrder

theorem id_eq_simplicialMap_id (X : SimplicialComplexCat.{u}) :
    (𝟙 X : Map X X) = SimplicialMap.id X.complex.toPreAbstractSimplicialComplex :=
  @SimplicialMap.ext _ _ (Classical.decEq _) _ _ _ _ SimplicialMap.coe_id.symm

theorem comp_eq_simplicialMap_comp {X Y Z : SimplicialComplexCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : Map X Z) = SimplicialMap.comp (g : Map Y Z) (f : Map X Y) :=
  @SimplicialMap.ext _ _ (Classical.decEq _) _ _ _ _ (SimplicialMap.coe_comp _ _).symm

variable (R : Type v) [Ring R]

/-- The functor of simplicial chain complexes. -/
def chainComplex : SimplicialComplexCat.{u} ⥤ ChainComplex (ModuleCat.{max u v} R) ℕ where
  obj X := orderedSimplicialChainComplex X.complex R
  map {X Y} f := orderedSimplicialChainComplexMap (K := X.complex) (L := Y.complex) R f
  map_id X := by
    rw [id_eq_simplicialMap_id]
    exact orderedSimplicialChainComplexMap_id (K := X.complex) R
  map_comp {X Y Z} f g := by
    rw [comp_eq_simplicialMap_comp]
    exact orderedSimplicialChainComplexMap_comp (K := X.complex) (L := Y.complex) (P := Z.complex)
      R f g

/-- The functor of simplicial `n`-chains. -/
def chains (n : ℕ) : SimplicialComplexCat.{u} ⥤ ModuleCat.{max u v} R :=
  chainComplex R ⋙ HomologicalComplex.eval _ _ n

/-- The functor of simplicial homology in degree `n`. -/
def homology (n : ℕ) : SimplicialComplexCat.{u} ⥤ ModuleCat.{max u v} R :=
  chainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- The module of `n`-chains is the free module on the `n`-simplices. -/
def chainsIso (n : ℕ) (X : SimplicialComplexCat.{u}) :
    (chains R n).obj X ≅ ModuleCat.of R (OrderedSimplicialChain X.complex R n) :=
  eqToIso (orderedSimplicialChainComplex_X R n)

/-- The map of chains of a simplicial map, in the basis of simplices. -/
theorem chains_map (n : ℕ) {X Y : SimplicialComplexCat.{u}} (f : X ⟶ Y) :
    (chains R n).map f = (chainsIso R n X).hom ≫ ModuleCat.ofHom
      (OrderedSimplicialChain.map (K := X.complex) (L := Y.complex) R f n) ≫
        (chainsIso R n Y).inv :=
  orderedSimplicialChainComplexMap_f (K := X.complex) (L := Y.complex) R f n

/-- The functor of geometric realization. -/
def realization : SimplicialComplexCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Realization X.complex)
  map {X Y} f := TopCat.ofHom (SimplicialMap.realizationMap (K := X.complex) (L := Y.complex) f)
  map_id X := by
    rw [id_eq_simplicialMap_id, SimplicialMap.realizationMap_id]
    rfl
  map_comp {X Y Z} f g := by
    rw [comp_eq_simplicialMap_comp, SimplicialMap.realizationMap_comp]
    rfl

/-- **Simplicial homology is naturally isomorphic to the singular homology of the realization.** -/
def homologyIsoSingular (R : Type) [Ring R] (n : ℕ) :
    homology R n ≅ realization.{0} ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R) :=
  NatIso.ofComponents
    (fun X => orderedSimplicialHomologyIsoSingularHomology X.complex R n) fun {X Y} f =>
      homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom (K := X.complex)
        (L := Y.complex) f R n

end TopComb.SimplicialComplexCat

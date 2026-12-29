module

public import TopComb.TopologicalPach.DiagonalProduct
public import TopComb.TopologicalPach.DiagonalSmallChain
public import TopComb.TopologicalPach.IntersectionSlice
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-! # Degree-one evaluation of the sphere-product diagonal cocycle

The relative diagonal class of S² × S² has ordinary image restricting to the unique
nonzero top class on every slice. Thus pairing the diagonal cocycle with any singular
point in the first factor and a nonzero top homology class in the second factor gives
one. The finite-cycle expression below is the degree condition in the overlap argument. -/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Simplicial TauCeti
open scoped Simplicial
open TopComb.Postnikov (pull)

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- An actual cocycle representing the supported product diagonal class exists. -/
theorem exists_sphereProductDiagonalRepresentative :
    ∃ u : (diagCochains SphereProduct).cycles 4,
      (diagCochains SphereProduct).homologyπ 4 u = sphereProductDiagonalClass :=
  HomologicalComplex.moduleCat_homologyπ_surjective (diagCochains SphereProduct) 4
    sphereProductDiagonalClass

/-- Forget the relative supports of a diagonal cocycle. -/
def absoluteDiagonalCycle (M : TopCat.{0}) (d : ℕ) (u : (diagCochains M).cycles d) :
    (singularTwoCochains (M ⊗ M)).cycles d :=
  cyclesMap ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod 2) coeffTwo).map
    ((diagPair M).singularChainComplexπ coeffTwo).op) d u

theorem absoluteDiagonalCycle_rep (M : TopCat.{0}) (d : ℕ) (u : (diagCochains M).cycles d) :
    (singularTwoCochains (M ⊗ M)).iCycles d (absoluteDiagonalCycle M d u) =
      diagonalRepresentative M d u :=
  TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
    ((diagPair M).singularChainComplexπ coeffTwo) d u

/-- The ambient cohomology class of the representative is the constructed diagonal class. -/
theorem absoluteDiagonalCycle_class (u : (diagCochains SphereProduct).cycles 4)
    (hu : (diagCochains SphereProduct).homologyπ 4 u = sphereProductDiagonalClass) :
    (singularTwoCochains SphereProductSquare).homologyπ 4
      (absoluteDiagonalCycle SphereProduct 4 u) = sphereProductDiagonalAmbient := by
  have h := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
    ((diagPair SphereProduct).singularChainComplexπ coeffTwo) 4 u
  change ((DiagonalPair SphereProduct).singularCohomologyπ K₂ F₂ K₂ 4)
      ((diagCochains SphereProduct).homologyπ 4 u) = _ at h
  rw [hu] at h
  exact h.symm

/-- The sum of the intersections of a fixed point with a finite singular cycle whose
homology class is nonzero is one. The cycle may be kept in any singular subcomplex,
for example the subcomplex subordinate to an open cover. -/
theorem sphereProduct_intersection_degree (u : (diagCochains SphereProduct).cycles 4)
    (hu : (diagCochains SphereProduct).homologyπ 4 u = sphereProductDiagonalClass)
    {S : SSet.{0}} (j : S ⟶ TopCat.toSSet.obj SphereProduct)
    (C : Finset (S _⦋4⦌)) (z : (S.chainComplex K₂).cycles 4)
    (hz : (S.chainComplex K₂).iCycles 4 z = ∑ t ∈ C, S.ιChainComplex (R := K₂) t 1)
    (hμ : homologyMap (SSet.chainComplexMap j K₂) 4 ((S.chainComplex K₂).homologyπ 4 z) ≠ 0)
    (a : (TopCat.toSSet.obj SphereProduct) _⦋0⦌) :
    ∑ t ∈ C, intersectionEval (diagonalRepresentative SphereProduct 4 u)
      ((TopCat.toSSet.obj SphereProduct).ιChainComplex a)
      ((TopCat.toSSet.obj SphereProduct).ιChainComplex (j.app _ t)) = 1 := by
  let Z := cyclesMap (SSet.chainComplexMap j K₂) 4 z
  let A := absoluteDiagonalCycle SphereProduct 4 u
  let w := fixingFirst SphereProduct SphereProduct (TopCat.toSSetObj₀Equiv a)
  let V := cyclesMap ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod 2) coeffTwo).map
    (((singularChains (ZMod 2)).map w).op)) 4 A
  have hV : (singularTwoCochains SphereProduct).iCycles 4 V =
      ((singularChains (ZMod 2)).map w).f 4 ≫ diagonalRepresentative SphereProduct 4 u := by
    exact (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
      ((singularChains (ZMod 2)).map w) 4 A).trans
        (congrArg (((singularChains (ZMod 2)).map w).f 4 ≫ ·) (absoluteDiagonalCycle_rep _ _ _))
  have hVclass : (singularTwoCochains SphereProduct).homologyπ 4 V = sphereProductTopClass := by
    have h := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      ((singularChains (ZMod 2)).map w) 4 A
    change TopCat.singularCohomologyMap w 4
      ((singularTwoCochains SphereProductSquare).homologyπ 4 A) = _ at h
    rw [absoluteDiagonalCycle_class u hu] at h
    exact h.symm.trans (sphereProductDiagonalClass_sliceRight (TopCat.toSSetObj₀Equiv a))
  have hZ : ((schains SphereProduct).homologyπ 4) Z ≠ 0 := by
    change ((TopCat.toSSet.obj SphereProduct).chainComplex K₂).homologyπ 4
      (cyclesMap (SSet.chainComplexMap j K₂) 4 z) ≠ 0
    rw [← moduleCat_homologyMap_homologyπ]
    exact hμ
  have hEval := ConcreteCategory.congr_hom (TopCat.singularKronecker_homologyπ
    (R := K₂) (M := K₂) SphereProduct F₂ 4 V) Z
  change SphereProduct.singularKronecker F₂ 4
      ((singularTwoCochains SphereProduct).homologyπ 4 V) ((schains SphereProduct).homologyπ 4 Z) =
    (show (schains SphereProduct).X 4 ⟶ coeffTwo from
      (singularTwoCochains SphereProduct).iCycles 4 V) ((schains SphereProduct).iCycles 4 Z) at hEval
  have hev : (show (schains SphereProduct).X 4 ⟶ coeffTwo from
      (singularTwoCochains SphereProduct).iCycles 4 V) =
        ((singularChains (ZMod 2)).map w).f 4 ≫ diagonalRepresentative SphereProduct 4 u := hV
  rw [hVclass, sphereProductTopClass_eval_one _ hZ, hev] at hEval
  have hZsum : (schains SphereProduct).iCycles 4 Z =
      ∑ t ∈ C, (TopCat.toSSet.obj SphereProduct).ιChainComplex (R := K₂) (j.app _ t) 1 := by
    change ((TopCat.toSSet.obj SphereProduct).chainComplex K₂).iCycles 4
      (cyclesMap (SSet.chainComplexMap j K₂) 4 z) = _
    rw [moduleCat_iCycles_cyclesMap_apply,hz,map_sum]
    exact Finset.sum_congr rfl fun t _ =>
      ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f S (TopCat.toSSet.obj SphereProduct) j K₂ t) 1
  rw [hZsum, map_sum] at hEval
  exact (Finset.sum_congr rfl fun t _ => intersectionEval_left_vertex
    (diagonalRepresentative SphereProduct 4 u) a (j.app _ t)).trans hEval.symm

end TopComb.TopologicalPach

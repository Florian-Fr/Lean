module

public import TopComb.TopologicalPach.IntersectionDegree

/-! # Degree evaluation of a normalized supported diagonal class

A relative diagonal cohomology class and a fixed homology class whose Kronecker pairing
with every slice restriction is one give a degree-one intersection sum. The statement
uses genuine singular cohomology and the supported cocycle representative, and is
independent of triangulations and the choice of a small-chain subcomplex. -/

@[expose] public section

noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Simplicial TauCeti
open scoped Simplicial

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Degree evaluation of the actual singular shuffle product with a vertex. -/
theorem diagonal_intersection_degree {M : TopCat.{0}} {d : ℕ}
    (D : (diagPair M).singularCohomology coeffTwo (ZMod 2) coeffTwo d)
    (u : (diagCochains M).cycles d) (hu : (diagCochains M).homologyπ d u = D)
    (μ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj coeffTwo).obj M)
    (hslice : ∀ y : M, M.singularKronecker (ZMod 2) d
      (TopCat.singularCohomologyMap (fixingFirst M M y) d
        ((diagPair M).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d D)) μ = 1)
    {S : SSet.{0}} (j : S ⟶ TopCat.toSSet.obj M)
    (C : Finset (S _⦋d⦌)) (z : (S.chainComplex coeffTwo).cycles d)
    (hz : (S.chainComplex coeffTwo).iCycles d z = ∑ t ∈ C,
        S.ιChainComplex (R := coeffTwo) t 1)
    (hμ : homologyMap (SSet.chainComplexMap j coeffTwo) d
      ((S.chainComplex coeffTwo).homologyπ d z) = μ)
    (a : (TopCat.toSSet.obj M) _⦋0⦌) :
    ∑ t ∈ C, intersectionEval (diagonalRepresentative M d u)
      ((TopCat.toSSet.obj M).ιChainComplex a)
      ((TopCat.toSSet.obj M).ιChainComplex (j.app _ t)) = 1 := by
  let Z := cyclesMap (SSet.chainComplexMap j coeffTwo) d z
  let A := absoluteDiagonalCycle M d u
  let w := fixingFirst M M (TopCat.toSSetObj₀Equiv a)
  let V := cyclesMap ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod 2) coeffTwo).map
    (((singularChains (ZMod 2)).map w).op)) d A
  have hA : (singularTwoCochains (M ⊗ M)).homologyπ d A =
      (diagPair M).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d D := by
    have h := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      ((diagPair M).singularChainComplexπ coeffTwo) d u
    change ((diagPair M).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d)
      ((diagCochains M).homologyπ d u) = _ at h
    rw [hu] at h
    exact h.symm
  have hV : (singularTwoCochains M).iCycles d V =
      ((singularChains (ZMod 2)).map w).f d ≫ diagonalRepresentative M d u :=
    (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
      ((singularChains (ZMod 2)).map w) d A).trans
        (congrArg (((singularChains (ZMod 2)).map w).f d ≫ ·)
          (absoluteDiagonalCycle_rep _ _ _))
  have hVclass : (singularTwoCochains M).homologyπ d V =
      TopCat.singularCohomologyMap w d
        ((diagPair M).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d D) := by
    have h := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      ((singularChains (ZMod 2)).map w) d A
    change TopCat.singularCohomologyMap w d
      ((singularTwoCochains (M ⊗ M)).homologyπ d A) = _ at h
    rw [hA] at h
    exact h.symm
  have hZ : (schains M).homologyπ d Z = μ := by
    change ((TopCat.toSSet.obj M).chainComplex coeffTwo).homologyπ d
      (cyclesMap (SSet.chainComplexMap j coeffTwo) d z) = μ
    rw [← moduleCat_homologyMap_homologyπ]
    exact hμ
  have hEval := ConcreteCategory.congr_hom (TopCat.singularKronecker_homologyπ
    (R := coeffTwo) (M := coeffTwo) M (ZMod 2) d V) Z
  change M.singularKronecker (ZMod 2) d
      ((singularTwoCochains M).homologyπ d V) ((schains M).homologyπ d Z) =
    (show (schains M).X d ⟶ coeffTwo from
      (singularTwoCochains M).iCycles d V) ((schains M).iCycles d Z) at hEval
  have hev : (show (schains M).X d ⟶ coeffTwo from
      (singularTwoCochains M).iCycles d V) =
        ((singularChains (ZMod 2)).map w).f d ≫ diagonalRepresentative M d u := hV
  rw [hVclass, hZ, hslice (TopCat.toSSetObj₀Equiv a), hev] at hEval
  have hZsum : (schains M).iCycles d Z =
      ∑ t ∈ C, (TopCat.toSSet.obj M).ιChainComplex (R := coeffTwo) (j.app _ t) 1 := by
    change ((TopCat.toSSet.obj M).chainComplex coeffTwo).iCycles d
      (cyclesMap (SSet.chainComplexMap j coeffTwo) d z) = _
    rw [moduleCat_iCycles_cyclesMap_apply, hz, map_sum]
    exact Finset.sum_congr rfl fun t _ =>
      ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f S (TopCat.toSSet.obj M) j coeffTwo t) 1
  rw [hZsum, map_sum] at hEval
  exact (Finset.sum_congr rfl fun t _ => intersectionEval_left_vertex
    (diagonalRepresentative M d u) a (j.app _ t)).trans hEval.symm

end TopComb.TopologicalPach

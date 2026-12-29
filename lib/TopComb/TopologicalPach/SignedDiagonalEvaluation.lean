module

public import TopComb.TopologicalPach.SignedIntersectionSlice
public import TopComb.TopologicalPach.SignedSmallChain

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

variable {R : Type} [Field R]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Forget the relative supports of a field-valued diagonal cocycle. -/
def fieldAbsoluteDiagonalCycle (M : TopCat.{0}) (d : ℕ)
    (u : (fieldDiagCochains R M).cycles d) : (singularFieldCochains R (M ⊗ M)).cycles d :=
  cyclesMap ((TauCeti.ChainComplex.linearYonedaFunctor R (fieldCoeff R)).map
    ((diagPair M).singularChainComplexπ (fieldCoeff R)).op) d u

theorem fieldAbsoluteDiagonalCycle_rep (M : TopCat.{0}) (d : ℕ)
    (u : (fieldDiagCochains R M).cycles d) :
    (singularFieldCochains R (M ⊗ M)).iCycles d (fieldAbsoluteDiagonalCycle M d u) =
      fieldDiagonalRepresentative M d u :=
  TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
    ((diagPair M).singularChainComplexπ (fieldCoeff R)) d u

/-- Degree evaluation of the actual singular shuffle product with a vertex. -/
theorem fieldDiagonal_intersection_degree {M : TopCat.{0}} {d : ℕ}
    (D : (diagPair M).singularCohomology (fieldCoeff R) R (fieldCoeff R) d)
    (u : (fieldDiagCochains R M).cycles d) (hu : (fieldDiagCochains R M).homologyπ d u = D)
    (μ : ((singularHomologyFunctor (ModuleCat.{0} R) d).obj (fieldCoeff R)).obj M)
    (hslice : ∀ y : M, M.singularKronecker R d
      (TopCat.singularCohomologyMap (fixingFirst M M y) d
        ((diagPair M).singularCohomologyπ (fieldCoeff R) R (fieldCoeff R) d D)) μ = 1)
    {S : SSet.{0}} (j : S ⟶ TopCat.toSSet.obj M)
    (C : Finset (S _⦋d⦌)) (c : S _⦋d⦌ → R) (z : (S.chainComplex (fieldCoeff R)).cycles d)
    (hz : (S.chainComplex (fieldCoeff R)).iCycles d z = ∑ t ∈ C,
        c t • S.ιChainComplex (R := (fieldCoeff R)) t 1)
    (hμ : homologyMap (SSet.chainComplexMap j (fieldCoeff R)) d
      ((S.chainComplex (fieldCoeff R)).homologyπ d z) = μ)
    (a : (TopCat.toSSet.obj M) _⦋0⦌) :
    ∑ t ∈ C, c t * fieldIntersectionEval (fieldDiagonalRepresentative M d u)
      ((TopCat.toSSet.obj M).ιChainComplex a)
      ((TopCat.toSSet.obj M).ιChainComplex (j.app _ t)) = 1 := by
  let Z := cyclesMap (SSet.chainComplexMap j (fieldCoeff R)) d z
  let A := fieldAbsoluteDiagonalCycle M d u
  let w := fixingFirst M M (TopCat.toSSetObj₀Equiv a)
  let V := cyclesMap ((TauCeti.ChainComplex.linearYonedaFunctor R (fieldCoeff R)).map
    (((singularChains R).map w).op)) d A
  have hA : (singularFieldCochains R (M ⊗ M)).homologyπ d A =
      (diagPair M).singularCohomologyπ (fieldCoeff R) R (fieldCoeff R) d D := by
    have h := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      ((diagPair M).singularChainComplexπ (fieldCoeff R)) d u
    change ((diagPair M).singularCohomologyπ (fieldCoeff R) R (fieldCoeff R) d)
      ((fieldDiagCochains R M).homologyπ d u) = _ at h
    rw [hu] at h
    exact h.symm
  have hV : (singularFieldCochains R M).iCycles d V =
      ((singularChains R).map w).f d ≫ fieldDiagonalRepresentative M d u :=
    (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
      ((singularChains R).map w) d A).trans
        (congrArg (((singularChains R).map w).f d ≫ ·)
          (fieldAbsoluteDiagonalCycle_rep _ _ _))
  have hVclass : (singularFieldCochains R M).homologyπ d V =
      TopCat.singularCohomologyMap w d
        ((diagPair M).singularCohomologyπ (fieldCoeff R) R (fieldCoeff R) d D) := by
    have h := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      ((singularChains R).map w) d A
    change TopCat.singularCohomologyMap w d
      ((singularFieldCochains R (M ⊗ M)).homologyπ d A) = _ at h
    rw [hA] at h
    exact h.symm
  have hZ : (fieldChains R M).homologyπ d Z = μ := by
    change ((TopCat.toSSet.obj M).chainComplex (fieldCoeff R)).homologyπ d
      (cyclesMap (SSet.chainComplexMap j (fieldCoeff R)) d z) = μ
    rw [← moduleCat_homologyMap_homologyπ]
    exact hμ
  have hEval := ConcreteCategory.congr_hom (TopCat.singularKronecker_homologyπ
    (R := (fieldCoeff R)) (M := (fieldCoeff R)) M R d V) Z
  change M.singularKronecker R d
      ((singularFieldCochains R M).homologyπ d V) ((fieldChains R M).homologyπ d Z) =
    (show (fieldChains R M).X d ⟶ (fieldCoeff R) from
      (singularFieldCochains R M).iCycles d V) ((fieldChains R M).iCycles d Z) at hEval
  have hev : (show (fieldChains R M).X d ⟶ (fieldCoeff R) from
      (singularFieldCochains R M).iCycles d V) =
        ((singularChains R).map w).f d ≫ fieldDiagonalRepresentative M d u := hV
  rw [hVclass, hZ, hslice (TopCat.toSSetObj₀Equiv a), hev] at hEval
  have hZsum : (fieldChains R M).iCycles d Z =
      ∑ t ∈ C, c t • (TopCat.toSSet.obj M).ιChainComplex (R := (fieldCoeff R)) (j.app _ t) 1 := by
    change ((TopCat.toSSet.obj M).chainComplex (fieldCoeff R)).iCycles d
      (cyclesMap (SSet.chainComplexMap j (fieldCoeff R)) d z) = _
    rw [moduleCat_iCycles_cyclesMap_apply, hz, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
    exact congrArg (c t • ·)
      (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f S (TopCat.toSSet.obj M) j (fieldCoeff R) t) 1)
  rw [hZsum, map_sum] at hEval
  refine (Finset.sum_congr rfl fun t _ => ?_).trans hEval.symm
  rw [fieldIntersectionEval_left_vertex, map_smul, smul_eq_mul]

end TopComb.TopologicalPach

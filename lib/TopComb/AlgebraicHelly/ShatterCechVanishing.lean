module

public import TauCeti.AlgebraicTopology.Singular.Cech.OrderedQuasiIso
public import TopComb.Manifold.OpenSubset
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Ordered Čech total homology and its algebraic dual

The ordered Čech singular-chain total is the coproduct complex of
the intersections of an open cover. Its augmentation computes ordinary
singular homology. Dualizing an exact pair of vector-space differentials
does not require finite dimensionality.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology Limits TopologicalSpace

namespace TopComb.AlgebraicHelly

universe u

variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} [LinearOrder ι]

/-- The usual ordered Čech--singular total complex. -/
abbrev orderedCechChains (U : ι → Opens X) :=
  (TauCeti.cechDoubleComplex U (ModuleCat.of K K)).total (ComplexShape.down ℕ)

/-- Its homology vanishes wherever the homology of the union vanishes. -/
theorem orderedCechChains_isZero_homology (U : ι → Opens X)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (q : ℕ)
    (hq : IsZero (((singularHomologyFunctor (ModuleCat.{u} K) q).obj
      (ModuleCat.of K K)).obj X)) :
    IsZero ((orderedCechChains (K := K) U).homology q) := by
  let f := TauCeti.cechTotalAugmentation U (ModuleCat.of K K)
  let h : QuasiIso f := TauCeti.quasiIso_cechTotalAugmentation U _ hU
  have hi := (quasiIsoAt_iff_isIso_homologyMap f q).mp (h.quasiIsoAt q)
  exact IsZero.of_iso hq (@asIso _ _ _ _ (HomologicalComplex.homologyMap f q) hi)

/-- The algebraic dual of the two differentials of an exact pair is exact,
including infinite-dimensional vector spaces. -/
theorem dual_exact_of_exact {V W Z : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (a : V →ₗ[K] W) (b : W →ₗ[K] Z) (h : LinearMap.range a = LinearMap.ker b) :
    LinearMap.range b.dualMap = LinearMap.ker a.dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_dualMap_eq_dualAnnihilator_range, h]

/-- A positive-degree cocycle of the dual ordered Čech total is a
coboundary whenever the union has zero homology in that degree. -/
theorem orderedCechDual_total_exact (U : ι → Opens X)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (q : ℕ)
    (hq : IsZero (((singularHomologyFunctor (ModuleCat.{u} K) (q+1)).obj
      (ModuleCat.of K K)).obj X))
    (x : Module.Dual K ((orderedCechChains (K := K) U).X (q+1)))
    (hx : ((orderedCechChains (K := K) U).d (q+2) (q+1)).hom.dualMap x = 0) :
    ∃ y : Module.Dual K ((orderedCechChains (K := K) U).X q),
      ((orderedCechChains (K := K) U).d (q+1) q).hom.dualMap y = x := by
  let C := orderedCechChains (K := K) U
  have hz := orderedCechChains_isZero_homology U hU (q+1) hq
  have he : C.ExactAt (q+1) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz
  have he' := (HomologicalComplex.exactAt_iff' C (q+2) (q+1) q (by simp) (by simp)).1 he
  rw [ShortComplex.moduleCat_exact_iff] at he'
  have hab : LinearMap.range (C.d (q+2) (q+1)).hom =
      LinearMap.ker (C.d (q+1) q).hom := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      rw [LinearMap.mem_ker]
      exact ConcreteCategory.congr_hom (C.d_comp_d (q+2) (q+1) q) v
    · intro hz
      exact he' z hz
  have hd := dual_exact_of_exact _ _ hab
  change x ∈ LinearMap.range (C.d (q+1) q).hom.dualMap
  rw [hd]
  exact hx

end TopComb.AlgebraicHelly

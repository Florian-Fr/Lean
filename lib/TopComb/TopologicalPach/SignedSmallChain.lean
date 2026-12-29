module

public import TopComb.TopologicalPach.SignedIntersectionChain
public import TopComb.TopologicalPach.DiagonalSmallChain

/-! # Weighted small singular cycles and signed boundary evaluations -/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Simplicial Set TauCeti
open scoped Simplicial

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R]

/-- A singular chain is a finite weighted sum of basis simplices. -/
theorem exists_weighted_sSetChain (S : SSet.{0}) (d : ℕ)
    (a : (S.chainComplex (fieldCoeff R)).X d) :
    ∃ C : Finset (S _⦋d⦌), ∃ c : S _⦋d⦌ → R,
      a = ∑ σ ∈ C, c σ • S.ιChainComplex (R := fieldCoeff R) σ 1 := by
  classical
  let e : (S.chainComplex (fieldCoeff R)).X d ≃ₗ[R] (S _⦋d⦌ →₀ fieldCoeff R) :=
    ModuleCat.coprodLinearEquivFinsupp (fieldCoeff R) (S _⦋d⦌)
  refine ⟨(e a).support, fun σ => (e a) σ, e.injective ?_⟩
  rw [map_sum]
  calc
    e a = ∑ σ ∈ (e a).support, Finsupp.single σ ((e a) σ) := (Finsupp.sum_single _).symm
    _ = ∑ σ ∈ (e a).support, e ((e a) σ • S.ιChainComplex (R := fieldCoeff R) σ 1) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← map_smul, smul_eq_mul, mul_one]
      exact (ModuleCat.coprodLinearEquivFinsupp_ι_apply (M := fieldCoeff R) σ ((e a) σ)).symm

/-- Evaluation of simplex values as a linear map on actual chains. -/
def fieldSSetEval (S : SSet.{0}) {d : ℕ} (g : S _⦋d⦌ → R) :
    (S.chainComplex (fieldCoeff R)).X d ⟶ fieldCoeff R :=
  Cofan.IsColimit.desc (S.isColimitChainComplexXCofan (fieldCoeff R) d)
    (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (g σ)))

theorem fieldSSetEval_simplex (S : SSet.{0}) {d : ℕ} (g : S _⦋d⦌ → R) (σ : S _⦋d⦌) :
    fieldSSetEval S g (S.ιChainComplex (R := fieldCoeff R) σ 1) = g σ := by
  have h := Cofan.IsColimit.fac (S.isColimitChainComplexXCofan (fieldCoeff R) d)
    (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (g σ))) σ
  simp only [SSet.chainComplexXCofan, Cofan.inj, Cofan.mk_ι_app] at h
  calc
    _ = (S.ιChainComplex (R := fieldCoeff R) σ ≫ fieldSSetEval S g) (1 : R) := rfl
    _ = (ModuleCat.ofHom (LinearMap.toSpanSingleton R R (g σ))) 1 :=
      ConcreteCategory.congr_hom h 1
    _ = _ := by simp

/-- The signed boundary of a simplex. -/
theorem fieldSSet_boundary_unit (S : SSet.{0}) {d : ℕ} (σ : S _⦋d+1⦌) :
    (S.chainComplex (fieldCoeff R)).d (d+1) d (S.ιChainComplex (R := fieldCoeff R) σ 1) =
      ∑ i : Fin (d+2), (-1 : ℤ)^i.val • S.ιChainComplex (R := fieldCoeff R) (S.δ i σ) 1 := by
  change (S.ιChainComplex (R := fieldCoeff R) σ ≫ (S.chainComplex (fieldCoeff R)).d (d+1) d) 1 = _
  rw [SSet.ιChainComplex_d]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]

/-- Evaluating a simplex boundary is the alternating sum of its face values. -/
theorem fieldSSetEval_boundary (S : SSet.{0}) {d : ℕ} (g : S _⦋d⦌ → R) (σ : S _⦋d+1⦌) :
    fieldSSetEval S g ((S.chainComplex (fieldCoeff R)).d (d+1) d (S.ιChainComplex (R := fieldCoeff R) σ 1)) =
      ∑ i : Fin (d+2), (-1 : ℤ)^i.val • g (S.δ i σ) := by
  rw [fieldSSet_boundary_unit, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, fieldSSetEval_simplex]

/-- Evaluation on the boundary of a weighted finite cycle vanishes. -/
theorem fieldSSet_cycle_face_sum_zero (S : SSet.{0}) {d : ℕ}
    (C : Finset (S _⦋d+1⦌)) (c : S _⦋d+1⦌ → R)
    (z : (S.chainComplex (fieldCoeff R)).cycles (d+1))
    (hz : (S.chainComplex (fieldCoeff R)).iCycles (d+1) z =
      ∑ σ ∈ C, c σ • S.ιChainComplex (R := fieldCoeff R) σ 1)
    (g : S _⦋d⦌ → R) :
    ∑ σ ∈ C, c σ * ∑ i : Fin (d+2), (-1 : ℤ)^i.val • g (S.δ i σ) = 0 := by
  have h := (S.chainComplex (fieldCoeff R)).moduleCat_d_iCycles_apply (d+1) d z
  rw [hz, map_sum] at h
  have h' := congrArg (fieldSSetEval S g) h
  rw [map_sum, map_zero] at h'
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans h'
  rw [map_smul, map_smul, fieldSSetEval_boundary, smul_eq_mul]

/-- Applying the signed simplicial face operator twice is zero. -/
theorem fieldSSet_face_sum_sq_zero (S : SSet.{0}) (d : ℕ) (g : S _⦋d⦌ → R)
    (σ : S _⦋d+2⦌) :
    ∑ i : Fin (d+3), (-1 : ℤ)^i.val •
      ∑ j : Fin (d+2), (-1 : ℤ)^j.val • g (S.δ j (S.δ i σ)) = 0 := by
  have h := ConcreteCategory.congr_hom ((S.chainComplex (fieldCoeff R)).d_comp_d (d+2) (d+1) d)
    (S.ιChainComplex (R := fieldCoeff R) σ 1)
  change (S.chainComplex (fieldCoeff R)).d (d+1) d
    ((S.chainComplex (fieldCoeff R)).d (d+2) (d+1) (S.ιChainComplex (R := fieldCoeff R) σ 1)) = 0 at h
  rw [fieldSSet_boundary_unit, map_sum] at h
  have h' := congrArg (fieldSSetEval S g) h
  rw [map_sum, map_zero] at h'
  exact (Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul, fieldSSetEval_boundary]).trans h'

/-- A prescribed homology class has a weighted representative subordinate to the
given open cover. -/
theorem exists_weighted_small_sSet_cycle {M : TopCat.{0}} {ι : Type*}
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
    (d : ℕ) (μ : ((TopCat.toSSet.obj M).chainComplex (fieldCoeff R)).homology d) :
    let S := (M.smallSingularSubcomplex U : SSet)
    ∃ C : Finset (S _⦋d⦌), ∃ c : S _⦋d⦌ → R, ∃ z : (S.chainComplex (fieldCoeff R)).cycles d,
      (S.chainComplex (fieldCoeff R)).iCycles d z =
        ∑ σ ∈ C, c σ • S.ιChainComplex (R := fieldCoeff R) σ 1 ∧
      homologyMap (SSet.chainComplexMap (M.smallSingularSubcomplex U).ι (fieldCoeff R)) d
        ((S.chainComplex (fieldCoeff R)).homologyπ d z) = μ := by
  classical
  dsimp only
  let S := M.smallSingularSubcomplex U
  let e := smallSingularHomologyIso (fieldCoeff R) U hU hcov d
  let c := SSet.chainComplexMap S.ι (fieldCoeff R)
  obtain ⟨z, hz⟩ := moduleCat_homologyπ_surjective ((S : SSet).chainComplex (fieldCoeff R)) d (e.inv μ)
  obtain ⟨C,w,hC⟩ := exists_weighted_sSetChain (S : SSet) d
    (((S : SSet).chainComplex (fieldCoeff R)).iCycles d z)
  refine ⟨C,w,z,hC,?_⟩
  rw [hz, ← smallSingularHomologyIso_hom (fieldCoeff R) U hU hcov d]
  exact e.inv_hom_id_apply μ

end TopComb.TopologicalPach

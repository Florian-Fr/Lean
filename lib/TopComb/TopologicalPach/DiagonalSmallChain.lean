module

public import TopComb.TopologicalPach.DiagonalProduct
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-! # Small representatives of homology classes over F₂

The small singular simplicial set for an arbitrary open cover induces an isomorphism on
homology. A cycle over F₂ is a finite sum of unit simplex chains. Combining these two facts
gives a representative for every mod-two homology class whose every simplex lies in a single
member of a prescribed open cover. This avoids the need for any target triangulation. -/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology HomologicalComplex Simplicial Set TauCeti
open scoped Simplicial

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false

/-- Every chain over F₂ is a sum of distinct unit simplex chains. -/
theorem exists_finset_sSetChain (S : SSet.{0}) (d : ℕ) (a : (S.chainComplex K₂).X d) :
    ∃ C : Finset (S _⦋d⦌), a = ∑ σ ∈ C, S.ιChainComplex (R := K₂) σ 1 := by
  classical
  let e : (S.chainComplex K₂).X d ≃ₗ[F₂] (S _⦋d⦌ →₀ K₂) :=
    ModuleCat.coprodLinearEquivFinsupp K₂ (S _⦋d⦌)
  refine ⟨(e a).support, e.injective ?_⟩
  rw [map_sum]
  calc
    e a = ∑ σ ∈ (e a).support, Finsupp.single σ ((e a) σ) := (Finsupp.sum_single _).symm
    _ = ∑ σ ∈ (e a).support, e (S.ιChainComplex (R := K₂) σ 1) := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have h₁ : (e a) σ = 1 :=
        (show ∀ b : F₂, b ≠ 0 → b = 1 by decide) _ (Finsupp.mem_support_iff.1 hσ)
      rw [h₁]
      exact (ModuleCat.coprodLinearEquivFinsupp_ι_apply (M := K₂) σ 1).symm

/-- The small-chain theorem gives an actual finite representative of a prescribed singular
homology class, with every simplex subordinate to the given open cover. -/
theorem exists_small_singular_cycle {M : TopCat.{0}} {ι : Type*}
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
    (d : ℕ) (μ : ((TopCat.toSSet.obj M).chainComplex K₂).homology d) :
    ∃ C : Finset ((TopCat.toSSet.obj M) _⦋d⦌),
      ∃ z : ((TopCat.toSSet.obj M).chainComplex K₂).cycles d,
      (((TopCat.toSSet.obj M).chainComplex K₂).iCycles d) z =
        ∑ σ ∈ C, (TopCat.toSSet.obj M).ιChainComplex (R := K₂) σ 1 ∧
      (((TopCat.toSSet.obj M).chainComplex K₂).homologyπ d) z = μ ∧
      ∀ σ ∈ C, ∃ i, Set.range (M.toSSetObjEquiv _ σ) ⊆ U i := by
  classical
  let S := M.smallSingularSubcomplex U
  let e := smallSingularHomologyIso K₂ U hU hcov d
  let c := SSet.chainComplexMap S.ι K₂
  obtain ⟨w, hw⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((S : SSet).chainComplex K₂) d (e.inv μ)
  let z := cyclesMap c d w
  obtain ⟨D,hD⟩ := exists_finset_sSetChain (S : SSet) d
    (((S : SSet).chainComplex K₂).iCycles d w)
  let j : (S : SSet) _⦋d⦌ ↪ (TopCat.toSSet.obj M) _⦋d⦌ := ⟨S.ι.app _, Subtype.val_injective⟩
  refine ⟨D.map j,z,?_,?_,?_⟩
  · rw [moduleCat_iCycles_cyclesMap_apply, hD, map_sum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro σ _
    exact ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (S : SSet) (TopCat.toSSet.obj M) S.ι K₂ σ) 1
  · have hz := HomologicalComplex.moduleCat_homologyMap_homologyπ c d w
    change homologyMap c d (((S : SSet).chainComplex K₂).homologyπ d w) =
      ((TopCat.toSSet.obj M).chainComplex K₂).homologyπ d z at hz
    rw [hw, ← smallSingularHomologyIso_hom K₂ U hU hcov d] at hz
    exact hz.symm.trans (e.inv_hom_id_apply μ)
  · intro σ hσ
    obtain ⟨τ,_,rfl⟩ := Finset.mem_map.1 hσ
    exact (M.mem_smallSingularSubcomplex_iff U τ.1).1 τ.2

/-- A nonzero mod-two top cycle of the product of two spheres can be represented by small
singular simplices for any open cover. -/
theorem exists_small_sphereProduct_cycle {ι : Type*}
    (U : ι → Set SphereProduct) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ C : Finset ((TopCat.toSSet.obj SphereProduct) _⦋4⦌),
      ∃ z : ((TopCat.toSSet.obj SphereProduct).chainComplex K₂).cycles 4,
      (((TopCat.toSSet.obj SphereProduct).chainComplex K₂).iCycles 4) z =
        ∑ σ ∈ C, (TopCat.toSSet.obj SphereProduct).ιChainComplex (R := K₂) σ 1 ∧
      SphereProduct.singularKronecker F₂ 4 sphereProductTopClass
        (((TopCat.toSSet.obj SphereProduct).chainComplex K₂).homologyπ 4 z) = 1 ∧
      ∀ σ ∈ C, ∃ i, Set.range (SphereProduct.toSSetObjEquiv _ σ) ⊆ U i := by
  obtain ⟨μ,hμ⟩ := exists_ne_zero_SphereProductH4
  obtain ⟨C,z,hz,hcl,hsmall⟩ := exists_small_singular_cycle U hU hcov 4 μ
  exact ⟨C,z,hz,hcl ▸ sphereProductTopClass_eval_one μ hμ,hsmall⟩

/-- Evaluation of an arbitrary function on the basis simplices as a linear map on chains. -/
def sSetEval (S : SSet.{0}) {d : ℕ} (g : S _⦋d⦌ → F₂) :
    (S.chainComplex K₂).X d ⟶ K₂ :=
  Cofan.IsColimit.desc (S.isColimitChainComplexXCofan K₂ d)
    (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton F₂ F₂ (g σ)))

theorem sSetEval_simplex (S : SSet.{0}) {d : ℕ} (g : S _⦋d⦌ → F₂) (σ : S _⦋d⦌) :
    sSetEval S g (S.ιChainComplex (R := K₂) σ 1) = g σ := by
  have h := Cofan.IsColimit.fac (S.isColimitChainComplexXCofan K₂ d)
    (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton F₂ F₂ (g σ))) σ
  simp only [SSet.chainComplexXCofan, Cofan.inj, Cofan.mk_ι_app] at h
  calc
    _ = (S.ιChainComplex (R := K₂) σ ≫ sSetEval S g) (1 : F₂) := rfl
    _ = (ModuleCat.ofHom (LinearMap.toSpanSingleton F₂ F₂ (g σ))) 1 :=
      ConcreteCategory.congr_hom h 1
    _ = _ := by simp

/-- The boundary of a unit simplex chain is its unsigned face sum over F₂. -/
theorem sSet_boundary_unit (S : SSet.{0}) {d : ℕ} (σ : S _⦋d+1⦌) :
    (S.chainComplex K₂).d (d+1) d (S.ιChainComplex (R := K₂) σ 1) =
      ∑ i : Fin (d+2), S.ιChainComplex (R := K₂) (S.δ i σ) 1 := by
  change (S.ιChainComplex (R := K₂) σ ≫ (S.chainComplex K₂).d (d+1) d) 1 = _
  rw [SSet.ιChainComplex_d]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one,
    show (-1 : F₂) = 1 from rfl, one_pow, one_smul]

/-- Evaluating a simplex boundary adds all face values, over F₂. -/
theorem sSetEval_boundary (S : SSet.{0}) {d : ℕ} (g : S _⦋d⦌ → F₂) (σ : S _⦋d+1⦌) :
    sSetEval S g ((S.chainComplex K₂).d (d+1) d (S.ιChainComplex (R := K₂) σ 1)) =
      ∑ i : Fin (d+2), g (S.δ i σ) := by
  calc
    _ = sSetEval S g (∑ i : Fin (d+2), S.ιChainComplex (R := K₂) (S.δ i σ) 1) :=
      congrArg (sSetEval S g) (sSet_boundary_unit S σ)
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => sSetEval_simplex S g (S.δ i σ)

/-- Boundary evaluation of the sum of a finite cycle is zero for every function on its faces. -/
theorem sSet_cycle_face_sum_zero (S : SSet.{0}) {d : ℕ}
    (C : Finset (S _⦋d+1⦌)) (z : (S.chainComplex K₂).cycles (d+1))
    (hz : (S.chainComplex K₂).iCycles (d+1) z = ∑ σ ∈ C, S.ιChainComplex (R := K₂) σ 1)
    (g : S _⦋d⦌ → F₂) : ∑ σ ∈ C, ∑ i : Fin (d+2), g (S.δ i σ) = 0 := by
  have h := (S.chainComplex K₂).moduleCat_d_iCycles_apply (d+1) d z
  rw [hz, map_sum] at h
  have h' := congrArg (sSetEval S g) h
  rw [map_sum, map_zero] at h'
  exact (Finset.sum_congr rfl fun σ _ => (sSetEval_boundary S g σ).symm).trans h'

/-- The sum over twice-deleted faces vanishes for every function on the codimension-two faces. -/
theorem sSet_face_sum_sq_zero (S : SSet.{0}) (d : ℕ) (g : S _⦋d⦌ → F₂)
    (σ : S _⦋d+2⦌) :
    ∑ i : Fin (d+3), ∑ j : Fin (d+2), g (S.δ j (S.δ i σ)) = 0 := by
  have h := ConcreteCategory.congr_hom ((S.chainComplex K₂).d_comp_d (d+2) (d+1) d)
    (S.ιChainComplex (R := K₂) σ 1)
  change (S.chainComplex K₂).d (d+1) d
    ((S.chainComplex K₂).d (d+2) (d+1) (S.ιChainComplex (R := K₂) σ 1)) = 0 at h
  rw [sSet_boundary_unit, map_sum] at h
  have h' := congrArg (sSetEval S g) h
  rw [map_sum, map_zero] at h'
  exact (Finset.sum_congr rfl fun i _ => (sSetEval_boundary S g (S.δ i σ)).symm).trans h'

/-- A small cycle can also be kept in the small singular simplicial set itself. -/
theorem exists_small_sSet_cycle {M : TopCat.{0}} {ι : Type*}
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
    (d : ℕ) (μ : ((TopCat.toSSet.obj M).chainComplex K₂).homology d) :
    let S := (M.smallSingularSubcomplex U : SSet)
    ∃ C : Finset (S _⦋d⦌), ∃ z : (S.chainComplex K₂).cycles d,
      (S.chainComplex K₂).iCycles d z = ∑ σ ∈ C, S.ιChainComplex (R := K₂) σ 1 ∧
      homologyMap (SSet.chainComplexMap (M.smallSingularSubcomplex U).ι K₂) d
        ((S.chainComplex K₂).homologyπ d z) = μ := by
  classical
  dsimp only
  let S := M.smallSingularSubcomplex U
  let e := smallSingularHomologyIso K₂ U hU hcov d
  let c := SSet.chainComplexMap S.ι K₂
  obtain ⟨z, hz⟩ := moduleCat_homologyπ_surjective ((S : SSet).chainComplex K₂) d (e.inv μ)
  obtain ⟨C,hC⟩ := exists_finset_sSetChain (S : SSet) d (((S : SSet).chainComplex K₂).iCycles d z)
  refine ⟨C,z,hC,?_⟩
  rw [hz, ← smallSingularHomologyIso_hom K₂ U hU hcov d]
  exact e.inv_hom_id_apply μ


end TopComb.TopologicalPach

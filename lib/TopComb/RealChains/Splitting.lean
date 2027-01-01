module

public import TopComb.RealChains.Block

/-!
# Splittings and sections at points of a rank stratum

Every subspace of the right dimension admits an adapted splitting.
In these coordinates one rectangular block of a differential is onto.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {E U W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : E ≃L[ℝ] U × W)

open ContinuousLinearMap

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]

theorem adapted (B : Submodule ℝ E) (hu : finrank ℝ B = finrank ℝ U)
    (hw : finrank ℝ E = finrank ℝ U + finrank ℝ W) :
    ∃ g : E ≃L[ℝ] U × W, (graph g 0).toLinearMap.range = B := by
  obtain ⟨C,hC⟩ := B.exists_isCompl
  have hc : finrank ℝ C = finrank ℝ W := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let f : B ≃ₗ[ℝ] U := (ContinuousLinearEquiv.ofFinrankEq hu).toLinearEquiv
  let j : C ≃ₗ[ℝ] W := (ContinuousLinearEquiv.ofFinrankEq hc).toLinearEquiv
  let g := ((B.prodEquivOfIsCompl C hC).symm.trans (f.prodCongr j)).toContinuousLinearEquiv
  refine ⟨g,Submodule.eq_of_le_of_finrank_le ?_ (by rw [graph_dim,hu])⟩
  rintro _ ⟨u,rfl⟩
  change graph g 0 u ∈ B
  rw [graph_apply]
  change (f.symm u : E) + (j.symm 0 : E) ∈ B
  rw [map_zero,Submodule.coe_zero,add_zero]
  exact (f.symm u).property

omit [FiniteDimensional ℝ W] in
theorem right_inv (l : W →L[ℝ] U) (h : Function.Surjective l) :
    ∃ j : U →L[ℝ] W, l.comp j = ContinuousLinearMap.id ℝ U := by
  have he : l.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr h
  obtain ⟨j,hj⟩ := l.toLinearMap.exists_rightInverse_of_surjective he
  exact ⟨LinearMap.toContinuousLinearMap j,ContinuousLinearMap.ext fun u =>
    LinearMap.congr_fun hj u⟩

theorem onto {m b : ℕ} (h : m ≤ b) : ∃ l : Vec b →L[ℝ] Vec m,
    ∃ j : Vec m →L[ℝ] Vec b, l.comp j = ContinuousLinearMap.id ℝ (Vec m) := by
  let e : Vec b ≃L[ℝ] Vec m × Vec (b-m) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Vec,finrank_prod,Nat.add_sub_of_le h])
  refine ⟨fstCoord e,right_inv _ (fun u => ⟨graph e 0 u,fst_graph e 0 u⟩)⟩

end TopComb.RealChains

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Supporting hyperplane sections of finite convex hulls -/

namespace FewVertices

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem convexHull_le_of_forall_le {V : Finset E} (f : E →ₗ[ℝ] ℝ)
    {c : ℝ} (hle : ∀ v ∈ V, f v ≤ c) :
    convexHull ℝ (V : Set E) ⊆ {x | f x ≤ c} :=
  convexHull_min hle (convex_halfSpace_le f.isLinear _)

/-- A supporting functional selects exactly the hull of the vertices where it attains its maximum. -/
theorem convexHull_eq_supportingSlice {V T : Finset E} (hsub : T ⊆ V)
    (f : E →ₗ[ℝ] ℝ) (heq : ∀ v ∈ T, f v = 1) (hlt : ∀ v ∈ V, v ∉ T → f v < 1) :
    convexHull ℝ (T : Set E) = convexHull ℝ (V : Set E) ∩ {x | f x = 1} := by
  classical
  apply Set.Subset.antisymm
  · exact Set.subset_inter (convexHull_mono hsub)
      (convexHull_min heq (convex_hyperplane f.isLinear _))
  · rintro x ⟨hx,hfx⟩
    obtain ⟨w,hw,hs,hx⟩ := mem_convexHull'.mp hx
    have hfx1 : f x = 1 := hfx
    have hf := congrArg f hx
    simp only [map_sum, map_smul, smul_eq_mul, hfx1] at hf
    have sum_gap : ∑ v ∈ V, w v * (1-f v) = 0 := by simp [mul_sub, sum_sub_distrib, hs,hf]
    have nonneg : ∀ v ∈ V, 0 ≤ w v * (1-f v) := by
      intro v hv
      by_cases ht : v ∈ T
      · simp [heq v ht]
      · exact mul_nonneg (hw v hv) (sub_nonneg.mpr (hlt v hv ht).le)
    have hz : ∀ v ∈ V, v ∉ T → w v = 0 := by
      intro v hv ht
      have hp := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp sum_gap v hv
      exact (mul_eq_zero.mp hp).resolve_right (ne_of_gt (sub_pos.mpr (hlt v hv ht)))
    refine mem_convexHull'.mpr ⟨w,fun v hv => hw v (hsub hv),?_,?_⟩
    · rwa [sum_subset hsub hz]
    · rwa [sum_subset hsub (fun v hv ht => by simp [hz v hv ht])]

end FewVertices

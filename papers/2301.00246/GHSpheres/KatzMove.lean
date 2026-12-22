module

public import GHSpheres.KatzBalanced
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Perturbing a vertex of a closed Rips simplex

For Remark 5.7 of arXiv:2301.00246, separate the projection of an unbalanced
vertex from the convex hull of its contacts. The resulting tangent vector moves
the vertex strictly closer to all its contacts. Finitely many strict inequalities
survive a sufficiently small movement.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset Filter Topology
open scoped RealInnerProductSpace Classical

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {A : Finset E} {q : ℝ} {x : E}

private theorem tangent_direction (hx : ‖x‖ = 1) (h : ¬ BalancedAt A q x) :
    ∃ v : E, ⟪v, x⟫ = 0 ∧ ∀ y ∈ A, ⟪x, y⟫ = -q → 0 < ⟪v, y⟫ := by
  let B := A.filter fun y => ⟪x, y⟫ = -q
  have hB : (-q) • x ∉ convexHull ℝ (B : Set E) :=
    fun he => h ⟨B, filter_subset _ _, fun _ hy => (mem_filter.mp hy).2, he⟩
  obtain ⟨f, r, hr, he⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (B.finite_toSet.isCompact_convexHull ℝ).isClosed hB
  let u := (InnerProductSpace.toDual ℝ E).symm f
  have hfun (z : E) : ⟪u, z⟫ = f z := InnerProductSpace.toDual_symm_apply
  refine ⟨u - ⟪u, x⟫ • x, ?_, ?_⟩
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow,
      mul_one, sub_self]
  intro y hy hxy
  have hfy := he y (subset_convexHull ℝ _ (show y ∈ (B : Set E) from mem_filter.mpr ⟨hy, hxy⟩))
  rw [inner_sub_left, real_inner_smul_left, hxy, hfun, hfun, sub_pos, mul_comm]
  rw [map_smul, smul_eq_mul] at hr
  exact hr.trans hfy

private theorem normalized_improves {v : E} (hx : ‖x‖ = 1)
    (hv : ⟪v, x⟫ = 0) (hq : 0 < q) (t : ℝ) :
    ‖‖x + t • v‖⁻¹ • (x + t • v)‖ = 1 ∧ ∀ y : E,
      -q < ⟪x + t • v, y⟫ → -q < ⟪‖x + t • v‖⁻¹ • (x + t • v), y⟫ := by
  have h : 1 ≤ ‖x + t • v‖ := by
    have hsq := norm_add_sq_real x (t • v)
    rw [real_inner_smul_right, real_inner_comm, hv, hx] at hsq
    nlinarith [sq_nonneg ‖t • v‖, norm_nonneg (x + t • v)]
  have hp := zero_lt_one.trans_le h
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  intro y hy
  rw [real_inner_smul_left, lt_inv_mul_iff₀ hp]
  exact lt_of_le_of_lt (by nlinarith only [h, hq]) hy

/-- Each closed face has a vertex admitting arbitrarily close strict common
neighbors of the face. Extra strict adjacencies can be retained. -/
theorem perturb_vertex (hq : 1 / 3 < q) (hb : q < cutoff) (hn : A.Nonempty)
    (hu : ∀ t ∈ A, ‖t‖ = 1) (hp : ∀ t ∈ A, ∀ u ∈ A, -q ≤ ⟪t, u⟫) :
    ∃ x ∈ A, ∀ U ∈ 𝓝 x, ∀ B : Finset E, (∀ y ∈ B, -q < ⟪x, y⟫) →
      ∃ z : E, z ∈ U ∧ ‖z‖ = 1 ∧ (∀ y ∈ A, -q < ⟪z, y⟫) ∧
        ∀ y ∈ B, -q < ⟪z, y⟫ := by
  obtain ⟨x, hx, h⟩ := exists_unbalanced hq hb hn hu hp
  obtain ⟨v, hv, hv'⟩ := tangent_direction (hu x hx) h
  refine ⟨x, hx, ?_⟩
  intro U hU B hB
  let f := fun t : ℝ => x + t • v
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hf₀ : f 0 = x := by simp [f]
  have hstrict (y : E) (hy : -q < ⟪x, y⟫) : ∀ᶠ t in 𝓝[>] (0 : ℝ), -q < ⟪f t, y⟫ :=
    (continuousAt_const.eventually_lt (hf.inner continuousAt_const)
      (by rwa [hf₀])).filter_mono nhdsWithin_le_nhds
  have hA : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ A, -q < ⟪f t, y⟫ := by
    refine (eventually_all_finset A).mpr fun y hy => ?_
    rcases (hp x hx y hy).lt_or_eq with hlt | he
    · exact hstrict y hlt
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold f
    rw [inner_add_left, real_inner_smul_left, ← he]
    exact lt_add_of_pos_right _ (mul_pos ht (hv' y hy he.symm))
  have hC : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ B, -q < ⟪f t, y⟫ :=
    (eventually_all_finset B).mpr fun y hy => hstrict y (hB y hy)
  have hlim : Tendsto (fun t => ‖f t‖⁻¹ • f t) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t => ‖f t‖⁻¹ • f t) 0 :=
      (hf.norm.inv₀ (by simp [hf₀, hu x hx])).smul hf
    simpa only [hf₀, hu x hx, inv_one, one_smul] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ht, h₁, h₂⟩ := ((hlim.eventually (eventually_mem_set.mpr hU)).and (hA.and hC)).exists
  obtain ⟨hm, hm'⟩ := normalized_improves (hu x hx) hv (by linarith : 0 < q) t
  exact ⟨_, ht, hm, fun y hy => hm' y (h₁ y hy), fun y hy => hm' y (h₂ y hy)⟩

end GHSpheres.Katz

module

public import TopComb.Convex.EllipsoidContactPoints
public import TopComb.Convex.SymmetricBodies
import TopComb.Convex.InscribedEllipsoids
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace

/-!
# The lemma of Dvoretzky and Rogers for the inscribed ellipsoid of largest volume

Let `K` be a symmetric convex body in the `n`-dimensional Euclidean space whose inscribed ellipsoid
of largest volume is the unit ball. Then there is an orthonormal basis `u₀, …, u_{n-1}` with
`‖u_j‖_K ≥ √(1 - j / n)` for all `j`. In particular at least half of the vectors have norm at least
`1 / √2`, while `‖x‖_K ≤ ‖x‖` for all `x`.

By John's theorem there are contact points `v_i` and weights `w_i > 0` with the sum `n` and `∑ w_i
⟪v_i, x⟫ v_i = x` for all `x`. If `P` is the orthogonal projection onto a subspace of dimension `d`,
then `∑ w_i ‖P v_i‖² = d`, so that `‖P v_i‖² ≥ d / n` for some `i`. The norm of `K` is at least
`⟪v_i, ·⟫`, hence at least `√(d / n)` at the unit vector in the direction of `P v_i`. The vectors
`u_j` are chosen in this way one after the other. The argument is due to W. B. Johnson.

* `TopComb.IsContactDecomposition.exists_mem_sqrt_le_inner`: unit vectors in a given subspace.
* `TopComb.IsSymmetricBody.exists_orthonormalBasis_gauge_image_ge`: the orthonormal basis.

## References

* A. Dvoretzky, C. A. Rogers, *Absolute and unconditional convergence in normed linear spaces*,
  Proc. Nat. Acad. Sci. U.S.A. 36 (1950), 192–197.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.6.
-/

public section

open Metric Module

open scoped RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E}

/-- **Contact points and subspaces.** Let `v_i` be contact points with weights as in John's theorem
in a space of dimension `n`. Every subspace of dimension `d ≥ 1` contains a unit vector `x` with
`⟪v_i, x⟫ ≥ √(d / n)` for some `i`. -/
theorem IsContactDecomposition.exists_mem_sqrt_le_inner {ι : Type*} [Fintype ι] {v : ι → E}
    {w : ι → ℝ} (h : IsContactDecomposition K v w) (Y : Submodule ℝ E) (hY : 0 < finrank ℝ Y) :
    ∃ x ∈ Y, ‖x‖ = 1 ∧ ∃ i, √(finrank ℝ Y / finrank ℝ E) ≤ ⟪v i, x⟫ := by
  have hYE : finrank ℝ Y ≤ finrank ℝ E := Submodule.finrank_le Y
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hY.trans_le hYE
  have hd : (0 : ℝ) < finrank ℝ Y := by exact_mod_cast hY
  set r : ℝ := finrank ℝ Y / finrank ℝ E with hr
  have hr0 : 0 < r := div_pos hd hn
  have htr : ∑ i, w i * ‖Y.starProjection (v i)‖ ^ 2 = finrank ℝ Y := by
    have h1 := h.sum_mul_inner_map Y.starProjection
    have h2 : LinearMap.trace ℝ E (Y.starProjection : E →ₗ[ℝ] E) = finrank ℝ Y := by
      refine LinearMap.IsProj.trace (p := Y) ⟨fun x => ?_, fun x hx => ?_⟩
      · exact Y.starProjection_apply_mem x
      · exact Submodule.starProjection_eq_self_iff.2 hx
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Y.starProjection_apply_mem _)]
  obtain ⟨i, hi⟩ : ∃ i, r ≤ ‖Y.starProjection (v i)‖ ^ 2 := by
    by_contra! hlt
    have hne : (Finset.univ : Finset ι).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have h1 := h.sum_weights
      rw [h0, Finset.sum_empty] at h1
      linarith
    have h1 : ∑ i, w i * ‖Y.starProjection (v i)‖ ^ 2 < ∑ i, w i * r :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => mul_lt_mul_of_pos_left (hlt i) (h.pos i)
    rw [htr, ← Finset.sum_mul, h.sum_weights, hr, mul_div_cancel₀ _ hn.ne'] at h1
    exact lt_irrefl _ h1
  have h0 : 0 < ‖Y.starProjection (v i)‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at hi
    linarith
  refine ⟨‖Y.starProjection (v i)‖⁻¹ • Y.starProjection (v i),
    Y.smul_mem _ (Y.starProjection_apply_mem _), norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 h0), i,
    ?_⟩
  have h1 : ⟪v i, Y.starProjection (v i)⟫ = ‖Y.starProjection (v i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Y.starProjection_apply_mem _)]
  rw [real_inner_smul_right, h1, sq, inv_mul_cancel_left₀ h0.ne', Real.sqrt_le_left h0.le]
  exact hi

/-- Choosing the orthonormal system, the last vector first. -/
private theorem exists_orthonormal_rev {q : E → ℝ}
    (h : ∀ Y : Submodule ℝ E, 0 < finrank ℝ Y →
      ∃ x ∈ Y, ‖x‖ = 1 ∧ √(finrank ℝ Y / finrank ℝ E) ≤ q x) :
    ∀ j ≤ finrank ℝ E, ∃ u : Fin j → E, Orthonormal ℝ u ∧
      ∀ i, √(1 - (i.rev : ℕ) / finrank ℝ E) ≤ q (u i) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ j ih =>
    intro hj
    obtain ⟨u, hu, hu'⟩ := ih (by omega)
    set W := Submodule.span ℝ (Set.range u) with hW
    have hWd : finrank ℝ W = j := by
      rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
    have hWo := W.finrank_add_finrank_orthogonal
    obtain ⟨x, hx, hx1, hxq⟩ := h Wᗮ (by omega)
    refine ⟨Matrix.vecCons x u, orthonormal_vecCons_iff.2 ⟨hx1, fun i => ?_, hu⟩, fun i => ?_⟩
    · exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hx
    · have hn : (finrank ℝ E : ℝ) ≠ 0 := by
        have : finrank ℝ E ≠ 0 := by omega
        exact_mod_cast this
      refine Fin.cases ?_ (fun i => ?_) i
      · refine le_trans (le_of_eq ?_) hxq
        have h1 : (finrank ℝ Wᗮ : ℝ) = finrank ℝ E - j := by
          rw [← hWo, hWd]
          push_cast
          ring
        rw [h1, sub_div, div_self hn]
        simp
      · have h1 := hu' i
        rw [Matrix.cons_val_succ]
        convert h1 using 5
        simp [Fin.rev_succ]

/-- **The lemma of Dvoretzky and Rogers for an orthonormal basis** (J. Matoušek, *Lectures on
Discrete Geometry*, Section 14.6). Let `K` be a symmetric convex body in the `n`-dimensional space
`E`. There are an invertible linear map `T` and an orthonormal basis `u₀, …, u_{n-1}` of `E` such
that the norm of `T(K)` is at most the Euclidean norm, and at least `√(1 - j / n)` at `u_j`. -/
theorem IsSymmetricBody.exists_orthonormalBasis_gauge_image_ge (hK : IsSymmetricBody K) :
    ∃ (T : E ≃L[ℝ] E) (u : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E),
      (∀ x, gauge (T '' K) x ≤ ‖x‖) ∧
        ∀ j : Fin (finrank ℝ E), √(1 - (j : ℕ) / finrank ℝ E) ≤ gauge (T '' K) (u j) := by
  borelize E
  obtain ⟨S, hS⟩ := exists_isMaxInscribedEllipsoid hK.isCompact hK.interior_nonempty
  obtain ⟨c, T, rfl⟩ := hS.isEllipsoid
  obtain rfl := hS.center_eq_zero hK.convex hK.isCompact hK.neg_mem
  obtain ⟨m, v, w, hv⟩ := hS.exists_isContactDecomposition hK.convex hK.isCompact
  have hKT : (fun x => 0 + T x) ⁻¹' K = T.symm '' K := by
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    simp
  have hB := closedBall_subset_preimage_iff.2 hS.subset
  rw [ContinuousLinearEquiv.coe_coe, hKT] at hB
  rw [hKT] at hv
  have hK' := hK.image T.symm
  have h1 : ∀ x, gauge (T.symm '' K) x ≤ ‖x‖ := fun x => by
    simpa using (hK'.closedBall_subset_iff one_pos).1 hB x
  have h2 : ∀ i x, ⟪v i, x⟫ ≤ gauge (T.symm '' K) x := fun i x => by
    obtain ⟨y, hy, hxy⟩ := hK'.exists_mem_smul_eq x
    conv_lhs => rw [← hxy, real_inner_smul_right]
    exact mul_le_of_le_one_right (gauge_nonneg x)
      (inner_le_one_of_mem_frontier hK'.convex hB (hv.norm_eq_one i) (hv.mem_frontier i) hy)
  obtain ⟨u, hu, hu'⟩ := exists_orthonormal_rev (q := gauge (T.symm '' K)) (fun Y hY => by
    obtain ⟨x, hx, hx1, i, hi⟩ := hv.exists_mem_sqrt_le_inner Y hY
    exact ⟨x, hx, hx1, hi.trans (h2 i x)⟩) _ le_rfl
  have hu2 : Orthonormal ℝ (u ∘ Fin.rev) := hu.comp _ Fin.rev_injective
  refine ⟨T.symm, OrthonormalBasis.mk hu2
    (hu2.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, h1,
    fun j => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  simpa using hu' j.rev

end TopComb

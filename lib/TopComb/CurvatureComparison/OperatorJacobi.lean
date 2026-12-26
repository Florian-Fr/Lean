module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.ODE.Jacobi
public import TopComb.CurvatureComparison.Sturm

/-!
# The theorem of Rauch for operators

Let `A'' = -R A` be the Jacobi equation for operators of a real Hilbert space `E`, where `R t` is
symmetric, with `A a = 0` and `A' a = 1`, and let `y'' = -R₀ y` be a Jacobi equation in an inner
product space `F` with `y a = 0`. The quadratic form of `R₀` at `y` is assumed to be at most the
quadratic form of `R`, for unit vectors. If `A t` is invertible in `(a, b)`, then the quotient
`‖y‖ / ‖A w‖` is increasing, and `‖y' a‖ ‖A t w‖ ≤ ‖w‖ ‖y t‖`.

The two spaces may have different dimensions, and no zero of `y` is excluded. For a Riemannian
manifold `E` is the tangent space at the initial point, identified with the tangent spaces along a
geodesic by parallel translation; `A t w` is the Jacobi field with initial derivative `w`. The
curvature hypothesis is needed only for vectors in a subspace `S` that contains the values `A t w`,
namely for vectors orthogonal to the geodesic.

For a unit vector `e` the function `u t = ⟪A' t (A t)⁻¹ e, e⟫` satisfies `u' + u ^ 2 ≤ -⟪R e, e⟫`,
because `U = A' A⁻¹` is symmetric and `U' = -U ^ 2 - R`. The comparison lemma for a Riccati
inequality, `mul_norm_sq_le_inner_of_riccati`, applies to `y` and `u`.

## Main results

* `RauchData.norm_sq_mul_inner_le`: the comparison of the logarithmic derivatives.
* `RauchData.monotoneOn_norm_div`: `‖y‖ / ‖A w‖` is increasing.
* `RauchData.mul_norm_le`: `‖y' a‖ ‖A t w‖ ≤ ‖w‖ ‖y t‖` on `[a, b]`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace TopComb.CurvatureComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ}

/-- The data of the theorem of Rauch for operators on `[a, b]`: the solution `A` of `A'' = -R A`
with `A a = 0`, `A' a = 1` and symmetric `R`, invertible in `(a, b)`; a function `y` with values in
an inner product space and `y a = 0`; and the comparison of the curvatures,
`-⟪y'', y⟫ ‖z‖ ^ 2 ≤ ⟪R z, z⟫ ‖y‖ ^ 2` for `z` in the subspace `S`. -/
structure RauchData (S : Submodule ℝ E) (A A' R : ℝ → E →L[ℝ] E) (y y' y'' : ℝ → F)
    (a b : ℝ) : Prop where
  deriv_operator : ∀ t ∈ Icc a b, HasDerivWithinAt A (A' t) (Icc a b) t
  deriv_deriv_operator : ∀ t ∈ Icc a b, HasDerivWithinAt A' (-((R t).comp (A t))) (Icc a b) t
  isSymmetric : ∀ t ∈ Icc a b, LinearMap.IsSymmetric (R t).toLinearMap
  isInvertible : ∀ t ∈ Ioo a b, (A t).IsInvertible
  operator_zero : A a = 0
  operator_deriv : A' a = ContinuousLinearMap.id ℝ E
  deriv_vector : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t
  deriv_deriv_vector : ∀ t ∈ Icc a b, HasDerivWithinAt y' (y'' t) (Icc a b) t
  vector_zero : y a = 0
  curvature_le : ∀ t ∈ Ioo a b, ∀ z ∈ S,
    -⟪y'' t, y t⟫_ℝ * ‖z‖ ^ 2 ≤ ⟪R t z, z⟫_ℝ * ‖y t‖ ^ 2

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem hasDerivAt_of_Icc' {f f' : ℝ → G}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) :
    ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht =>
  (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end

namespace RauchData

variable {S : Submodule ℝ E} {A A' R : ℝ → E →L[ℝ] E} {y y' y'' : ℝ → F}

/-- Near `a` the inverse of `A t` is bounded by `2 / (t - a)`. -/
private theorem eventually_norm_inverse_le (h : RauchData S A A' R y y' y'' a b) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] a, ∀ z : E, ‖(A t).inverse z‖ ≤ 2 * (t - a)⁻¹ * ‖z‖ := by
  have h1 := tendsto_inv_smul_of_hasDerivWithinAt hab h.operator_zero
    (h.deriv_operator a (left_mem_Icc.2 hab.le))
  rw [h.operator_deriv] at h1
  have h2 := h1.eventually (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h2, Ioo_mem_nhdsGT hab] with t ht htab z
  have h0 : 0 < t - a := sub_pos.2 htab.1
  rw [dist_eq_norm] at ht
  set x := (A t).inverse z
  have hx : A t x = z := (h.isInvertible t htab).self_apply_inverse z
  have h3 : ‖((t - a)⁻¹ • A t - ContinuousLinearMap.id ℝ E) x‖ ≤ 1 / 2 * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  rw [sub_apply, smul_apply, hx,
    ContinuousLinearMap.id_apply] at h3
  have h4 : ‖x‖ ≤ ‖(t - a)⁻¹ • z‖ + ‖(t - a)⁻¹ • z - x‖ := by
    have := norm_sub_le ((t - a)⁻¹ • z) ((t - a)⁻¹ • z - x)
    rwa [sub_sub_cancel] at this
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0] at h4
  linarith

/-- **The theorem of Rauch for operators**, logarithmic derivatives: for `z ∈ S` the quadratic form
of `A' A⁻¹` satisfies `‖y‖ ^ 2 ⟪A' (A⁻¹ z), z⟫ ≤ ⟪y', y⟫ ‖z‖ ^ 2`. -/
theorem norm_sq_mul_inner_inverse_le [CompleteSpace E] (h : RauchData S A A' R y y' y'' a b)
    {t : ℝ} (ht : t ∈ Ioo a b) {z : E} (hz : z ∈ S) :
    ‖y t‖ ^ 2 * ⟪A' t ((A t).inverse z), z⟫_ℝ ≤ ⟪y' t, y t⟫_ℝ * ‖z‖ ^ 2 := by
  have hab : a < b := ht.1.trans ht.2
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hz1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hA := hasDerivAt_of_Icc' h.deriv_operator
  have hA' := hasDerivAt_of_Icc' h.deriv_deriv_operator
  set U : ℝ → E →L[ℝ] E := fun s => (A' s).comp (A s).inverse
  have hU : ∀ s ∈ Ioo a b, HasDerivAt U (-((U s).comp (U s)) - R s) s := fun s hs =>
    TauCeti.hasDerivAt_jacobi_logDeriv (hA s hs) (hA' s hs) (h.isInvertible s hs)
  have hsymm : ∀ s ∈ Ioo a b, LinearMap.IsSymmetric (U s).toLinearMap := fun s hs =>
    TauCeti.isSymmetric_jacobi_logDeriv h.deriv_operator h.deriv_deriv_operator h.isSymmetric
      (convex_Icc a b) haI (fun u v => by simp [h.operator_zero]) (Ioo_subset_Icc_self hs)
      (h.isInvertible s hs)
  have key := mul_norm_sq_le_inner_of_riccati (y := y) (y' := y') (y'' := y'')
    (u := fun s => ⟪U s z, z⟫_ℝ / ‖z‖ ^ 2)
    (u' := fun s => ⟪(-((U s).comp (U s)) - R s) z, z⟫_ℝ / ‖z‖ ^ 2)
    (hasDerivAt_of_Icc' h.deriv_vector) (hasDerivAt_of_Icc' h.deriv_deriv_vector)
    (fun s hs => ?_) (fun s hs => ?_) (fun ε hε => ?_) t ht
  · have h1 := mul_le_mul_of_nonneg_right key (sq_nonneg ‖z‖)
    refine (le_of_eq ?_).trans h1
    simp only [U, ContinuousLinearMap.comp_apply]
    field_simp
  · have h1 : HasDerivAt (fun r => U r z) ((-((U s).comp (U s)) - R s) z) s := by
      simpa using (hU s hs).clm_apply (hasDerivAt_const s z)
    have h2 := (h1.inner ℝ (hasDerivAt_const s z)).div_const (‖z‖ ^ 2)
    simpa using h2
  · -- The Riccati inequality for the quadratic form of `U` at `z`.
    have h1 : ⟪(-((U s).comp (U s)) - R s) z, z⟫_ℝ = -‖U s z‖ ^ 2 - ⟪R s z, z⟫_ℝ := by
      rw [sub_apply, neg_apply,
        ContinuousLinearMap.comp_apply, inner_sub_left, inner_neg_left]
      have := hsymm s hs (U s z) z
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, real_inner_self_eq_norm_sq]
    have h2 : ⟪U s z, z⟫_ℝ ^ 2 ≤ ‖U s z‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have h3 := h.curvature_le s hs z hz
    have h4 : 0 < ‖z‖ ^ 2 := pow_pos hz1 2
    have h5 : (⟪U s z, z⟫_ℝ / ‖z‖ ^ 2) ^ 2 ≤ ‖U s z‖ ^ 2 / ‖z‖ ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) h4]
      nlinarith
    have h6 : -⟪y'' s, y s⟫_ℝ ≤ ⟪R s z, z⟫_ℝ / ‖z‖ ^ 2 * ‖y s‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h4]
      exact h3
    rw [h1, sub_div, neg_div]
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖y s‖)]
  · -- `‖y‖ ^ 2 A⁻¹` tends to zero at `a`.
    have hIoi : 𝓝[>] a ≤ 𝓝[Icc a b] a := nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    have hy1 := (tendsto_inv_smul_of_hasDerivWithinAt hab h.vector_zero
      (h.deriv_vector a haI)).norm
    have hy0 : Tendsto y (𝓝[>] a) (𝓝 0) := by
      have := (h.deriv_vector a haI).continuousWithinAt.tendsto.mono_left hIoi
      rwa [h.vector_zero] at this
    have hy2 : Tendsto y' (𝓝[>] a) (𝓝 (y' a)) :=
      (h.deriv_deriv_vector a haI).continuousWithinAt.tendsto.mono_left hIoi
    have hA2 : Tendsto A' (𝓝[>] a) (𝓝 (A' a)) :=
      (h.deriv_deriv_operator a haI).continuousWithinAt.tendsto.mono_left hIoi
    have h1 : Tendsto (fun s => 2 * ‖A' s‖ * (‖(s - a)⁻¹ • y s‖ * ‖y s‖) - ⟪y' s, y s⟫_ℝ)
        (𝓝[>] a) (𝓝 0) := by
      have := ((hA2.norm.const_mul 2).mul (hy1.mul hy0.norm)).sub (hy2.inner hy0)
      simpa using this
    refine Eventually.frequently ?_
    filter_upwards [h1.eventually (gt_mem_nhds hε), Ioo_mem_nhdsGT hab,
      h.eventually_norm_inverse_le hab] with s hs hsab hinv
    refine le_trans (sub_le_sub_right ?_ _) hs.le
    have h0 : 0 < s - a := sub_pos.2 hsab.1
    have h3 : ⟪U s z, z⟫_ℝ ≤ 2 * ‖A' s‖ * (s - a)⁻¹ * ‖z‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      have h4 : ‖U s z‖ ≤ ‖A' s‖ * (2 * (s - a)⁻¹ * ‖z‖) :=
        (ContinuousLinearMap.le_opNorm (A' s) _).trans
          (mul_le_mul_of_nonneg_left (hinv z) (norm_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_right h4 hz1.le]
    have h5 : ⟪U s z, z⟫_ℝ / ‖z‖ ^ 2 ≤ 2 * ‖A' s‖ * (s - a)⁻¹ :=
      (div_le_iff₀ (pow_pos hz1 2)).2 h3
    refine (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans (le_of_eq ?_)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0]
    ring

/-- **The theorem of Rauch for operators**, logarithmic derivatives of the solutions:
`‖y‖ ^ 2 ⟪A' w, A w⟫ ≤ ⟪y', y⟫ ‖A w‖ ^ 2`. -/
theorem norm_sq_mul_inner_le [CompleteSpace E] (h : RauchData S A A' R y y' y'' a b) {t : ℝ}
    (ht : t ∈ Ioo a b) {w : E} (hw : A t w ∈ S) :
    ‖y t‖ ^ 2 * ⟪A' t w, A t w⟫_ℝ ≤ ⟪y' t, y t⟫_ℝ * ‖A t w‖ ^ 2 := by
  have h1 := h.norm_sq_mul_inner_inverse_le ht hw
  rwa [(h.isInvertible t ht).inverse_apply_self] at h1

theorem operator_apply_ne_zero (h : RauchData S A A' R y y' y'' a b) {t : ℝ} (ht : t ∈ Ioo a b)
    {w : E} (hw : w ≠ 0) : A t w ≠ 0 := fun h0 => hw (by
  rw [← (h.isInvertible t ht).inverse_apply_self w, h0, map_zero])

/-- **The theorem of Rauch for operators**, quotients: `‖y‖ / ‖A w‖` is increasing, where `y`
belongs to the smaller curvature. -/
theorem monotoneOn_norm_div [CompleteSpace E] (h : RauchData S A A' R y y' y'' a b) {w : E}
    (hw : ∀ t ∈ Ioo a b, A t w ∈ S) : MonotoneOn (fun t => ‖y t‖ / ‖A t w‖) (Ioo a b) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp only [map_zero, norm_zero, div_zero]
    exact monotoneOn_const
  have hA : ∀ t ∈ Ioo a b, HasDerivAt (fun t => A t w) (A' t w) t := fun t ht => by
    simpa using (hasDerivAt_of_Icc' h.deriv_operator t ht).clm_apply (hasDerivAt_const t w)
  have h1 : MonotoneOn (fun t => ‖y t‖ ^ 2 / ‖A t w‖ ^ 2) (Ioo a b) := by
    refine monotoneOn_div_of_mul_deriv_le
      (fun t ht => (hasDerivAt_of_Icc' h.deriv_vector t ht).norm_sq)
      (fun t ht => (hA t ht).norm_sq)
      (fun t ht => pow_pos (norm_pos_iff.2 (h.operator_apply_ne_zero ht hw0)) 2) fun t ht => ?_
    have h2 := h.norm_sq_mul_inner_le ht (hw t ht)
    rw [real_inner_comm (y' t), real_inner_comm (A' t w)]
    linarith
  intro s hs t ht hst
  have h2 := h1 hs ht hst
  simp only [← div_pow] at h2
  exact le_of_sq_le_sq h2 (by positivity)

/-- **The theorem of Rauch for operators**: `‖y' a‖ ‖A t w‖ ≤ ‖w‖ ‖y t‖` on `[a, b]`, where `y`
belongs to the smaller curvature. -/
theorem mul_norm_le [CompleteSpace E] (h : RauchData S A A' R y y' y'' a b) {w : E}
    (hw : ∀ t ∈ Ioo a b, A t w ∈ S) :
    ∀ t ∈ Icc a b, ‖y' a‖ * ‖A t w‖ ≤ ‖w‖ * ‖y t‖ := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hab | hab
  · obtain rfl : t = a := le_antisymm (ht.2.trans hab.symm.le) ht.1
    simp [h.vector_zero, h.operator_zero]
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hAw : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => A t w) (A' t w) (Icc a b) t :=
    fun t ht => by
      simpa using (h.deriv_operator t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) w)
  have hy1 := (tendsto_inv_smul_of_hasDerivWithinAt hab h.vector_zero (h.deriv_vector a haI)).norm
  have hA1 := (tendsto_inv_smul_of_hasDerivWithinAt hab (by simp [h.operator_zero])
    (hAw a haI)).norm
  rw [h.operator_deriv, ContinuousLinearMap.id_apply] at hA1
  have hw1 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hlim := hy1.div hA1 hw1.ne'
  have key : ∀ t ∈ Ioo a b, ‖y' a‖ * ‖A t w‖ ≤ ‖w‖ * ‖y t‖ := by
    intro t ht
    have h1 : ‖y' a‖ / ‖w‖ ≤ ‖y t‖ / ‖A t w‖ := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have h2 : 0 < s - a := sub_pos.2 hs.1
      refine (le_of_eq ?_).trans (h.monotoneOn_norm_div hw ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le)
      simp only [Pi.div_apply]
      rw [norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h2,
        mul_div_mul_left _ _ (inv_ne_zero h2.ne')]
    rw [div_le_div_iff₀ hw1 (norm_pos_iff.2 (h.operator_apply_ne_zero ht hw0))] at h1
    linarith
  have hcy : ContinuousOn y (Icc a b) := fun t ht => (h.deriv_vector t ht).continuousWithinAt
  have hcA : ContinuousOn (fun t => A t w) (Icc a b) := fun t ht => (hAw t ht).continuousWithinAt
  rw [← closure_Ioo hab.ne] at ht hcy hcA
  exact le_on_closure key (continuousOn_const.mul hcA.norm) (continuousOn_const.mul hcy.norm) ht

end RauchData

end TopComb.CurvatureComparison

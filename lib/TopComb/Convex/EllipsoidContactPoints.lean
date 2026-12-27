module

public import TopComb.Convex.Ellipsoids
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Topology.Algebra.Module.Determinant
import TopComb.FinslerVolume.JohnNorm

/-!
# Contact points of the unit ball in a convex body

Let `K` be a convex body in an `n`-dimensional Euclidean space that contains the closed unit
ball `B`. John's theorem says that `B` is an ellipsoid of largest volume in `K` if and only if the
contact points of `B` and the boundary of `K` hold `B` in its place: there are contact points
`uᵢ` and weights `wᵢ > 0` with `∑ wᵢ uᵢ = 0` and `∑ wᵢ ⟪uᵢ, x⟫ uᵢ = x` for all `x`.

For the first direction let `B` be of largest volume. Since the pairs `(c, T)` with
`c + T(B) ⊆ K` form a convex set and the derivative of the determinant at the identity is the
trace, `trace T ≤ n` holds for all of them. If no weights existed, then a separating functional
would give a pair `(h, H)` with `trace H > 0` and `⟪u, h⟫ + ⟪u, H u⟫ < 0` at every contact point
`u`, and by compactness `c = δ h`, `T = 1 + δ H` would contradict this bound for a small `δ > 0`.

For the other direction let `c + T(B) ⊆ K`, where `T` may be taken symmetric and positive
semidefinite. The tangent planes at the points `uᵢ` give `⟪uᵢ, c⟫ + ‖T uᵢ‖ ≤ 1`. The weighted sum
is `trace T ≤ n`, hence `det T ≤ 1`, with equality only for the unit ball.

## Main results

* `TopComb.IsContactDecomposition`: contact points with weights.
* `TopComb.exists_isContactDecomposition`: they exist if the unit ball is of largest volume.
* `TopComb.IsContactDecomposition.abs_det_le_one`,
  `TopComb.IsContactDecomposition.affineEllipsoid_eq_closedBall`: the converse, with uniqueness.
* `TopComb.IsContactDecomposition.norm_le_finrank`: the body `K` lies in the ball of radius `n`.
* `TopComb.IsContactDecomposition.norm_le_sqrt_finrank`: it lies in the ball of radius `√n` if it
  is symmetric.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 13.4.1 and the remarks to Section 13.4
* K. Ball, *An Elementary Introduction to Modern Convex Geometry*, Lecture 3
* F. John, *Extremum problems with inequalities as subsidiary conditions*, 1948
-/

@[expose] public section

open Module Set Metric InnerProductSpace
open scoped RealInnerProductSpace InnerProduct

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- Contact points `uᵢ` of the unit sphere and the boundary of `K` with weights `wᵢ > 0` such that
`∑ wᵢ uᵢ = 0` and `∑ wᵢ ⟪uᵢ, x⟫ uᵢ = x` for all `x`. -/
structure IsContactDecomposition {ι : Type*} [Fintype ι] (K : Set E) (u : ι → E) (w : ι → ℝ) :
    Prop where
  norm_eq_one : ∀ i, ‖u i‖ = 1
  mem_frontier : ∀ i, u i ∈ frontier K
  pos : ∀ i, 0 < w i
  sum_smul_eq_zero : ∑ i, w i • u i = 0
  sum_inner_smul : ∀ x, ∑ i, (w i * ⟪u i, x⟫) • u i = x

/-- At a contact point `u` of the unit ball in a convex set `K` the tangent plane of the ball
supports `K`. -/
theorem inner_le_one_of_mem_frontier [CompleteSpace E] (hK : Convex ℝ K)
    (hB : closedBall (0 : E) 1 ⊆ K) {u : E} (hu : ‖u‖ = 1) (huK : u ∈ frontier K) {x : E}
    (hx : x ∈ K) : ⟪u, x⟫ ≤ 1 := by
  have hBi : ball (0 : E) 1 ⊆ interior K :=
    interior_maximal (ball_subset_closedBall.trans hB) isOpen_ball
  have hne : (interior K).Nonempty := ⟨0, hBi (by simp)⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior huK.2
  have hcl {y : E} {s : Set E} (hs : s ⊆ interior K) (hy : y ∈ closure s) : f y ≤ f u :=
    closure_minimal (fun z hz ↦ (hf z (hs hz)).le) (isClosed_le f.continuous continuous_const) hy
  set v := (toDual ℝ E).symm f
  have hv (y : E) : f y = ⟪v, y⟫ := (toDual_symm_apply).symm
  have hv0 : 0 < ⟪v, u⟫ := by
    have := hf 0 (hBi (by simp))
    rwa [map_zero, hv] at this
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hv0
  have h1 : ‖v‖ ≤ ⟪v, u⟫ := by
    have h2 := hcl (y := ‖v‖⁻¹ • v) hBi (by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hvn.ne'])
    rwa [hv, hv, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      inv_mul_cancel_left₀ hvn.ne'] at h2
  have h3 : v = ‖v‖ • u := by
    have h4 : ⟪v, u⟫ = ‖v‖ * ‖u‖ := le_antisymm (real_inner_le_norm v u) (by rwa [hu, mul_one])
    have h5 := inner_eq_norm_mul_iff_real.1 h4
    rwa [hu, one_smul] at h5
  have h6 : f x ≤ f u := hcl Subset.rfl (hK.closure_interior_eq_closure_of_nonempty_interior hne ▸
    subset_closure hx)
  rw [hv, hv, h3, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hu,
    one_mul] at h6
  exact le_of_mul_le_mul_left h6 hvn

/-! ### Consequences of a contact decomposition -/

namespace IsContactDecomposition

variable {ι : Type*} [Fintype ι] {u : ι → E} {w : ι → ℝ}

theorem sum_mul_inner_mul_inner (h : IsContactDecomposition K u w) (x y : E) :
    ∑ i, w i * (⟪u i, x⟫ * ⟪u i, y⟫) = ⟪x, y⟫ := by
  conv_rhs => rw [← h.sum_inner_smul x, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, mul_assoc]

theorem sum_mul_inner_sq (h : IsContactDecomposition K u w) (x : E) :
    ∑ i, w i * ⟪u i, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  simpa [pow_two, real_inner_self_eq_norm_mul_norm] using h.sum_mul_inner_mul_inner x x

theorem sum_mul_inner (h : IsContactDecomposition K u w) (x : E) : ∑ i, w i * ⟪u i, x⟫ = 0 := by
  have h1 := congrArg (fun z ↦ ⟪z, x⟫) h.sum_smul_eq_zero
  simpa [sum_inner, real_inner_smul_left] using h1

/-- The trace of a linear map in terms of the contact points. -/
theorem sum_mul_inner_map [FiniteDimensional ℝ E] (h : IsContactDecomposition K u w)
    (A : E →L[ℝ] E) : ∑ i, w i * ⟪u i, A (u i)⟫ = LinearMap.trace ℝ E A := by
  let b := stdOrthonormalBasis ℝ E
  have h1 (k) : ⟪b k, A (b k)⟫ = ∑ i, w i * (⟪u i, b k⟫ * ⟪b k, A (u i)⟫) := by
    conv_lhs => rw [← h.sum_inner_smul (b k), map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h.sum_inner_smul (b k), map_smul, real_inner_smul_right, mul_assoc]
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, b.sum_inner_mul_inner]

/-- The weights sum up to the dimension. -/
theorem sum_weights [FiniteDimensional ℝ E] (h : IsContactDecomposition K u w) :
    ∑ i, w i = finrank ℝ E := by
  simpa [h.norm_eq_one, real_inner_self_eq_norm_sq] using
    h.sum_mul_inner_map (ContinuousLinearMap.id ℝ E)

/-- With contact points as in John's theorem, the body lies in the ball of radius `n`. -/
theorem norm_le_finrank [FiniteDimensional ℝ E] (h : IsContactDecomposition K u w)
    (hK : Convex ℝ K) (hB : closedBall (0 : E) 1 ⊆ K) {x : E} (hx : x ∈ K) :
    ‖x‖ ≤ finrank ℝ E := by
  have h1 : 0 ≤ ∑ i, w i * ((1 - ⟪u i, x⟫) * (‖x‖ + ⟪u i, x⟫)) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.pos i).le (mul_nonneg ?_ ?_)
    · linarith [inner_le_one_of_mem_frontier hK hB (h.norm_eq_one i) (h.mem_frontier i) hx]
    · have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (u i) x)
      rw [h.norm_eq_one, one_mul] at h2
      linarith
  have h3 : ∑ i, w i * ((1 - ⟪u i, x⟫) * (‖x‖ + ⟪u i, x⟫)) =
      ‖x‖ * ∑ i, w i + (1 - ‖x‖) * ∑ i, w i * ⟪u i, x⟫ - ∑ i, w i * ⟪u i, x⟫ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h3, h.sum_weights, h.sum_mul_inner, h.sum_mul_inner_sq] at h1
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith

/-- With contact points as in John's theorem, a symmetric body lies in the ball of radius `√n`. -/
theorem norm_le_sqrt_finrank [FiniteDimensional ℝ E] (h : IsContactDecomposition K u w)
    (hK : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hB : closedBall (0 : E) 1 ⊆ K) {x : E}
    (hx : x ∈ K) : ‖x‖ ≤ √(finrank ℝ E) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← h.sum_mul_inner_sq x, ← h.sum_weights]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (h.pos i).le ?_
  have h1 {y : E} (hy : y ∈ K) :=
    inner_le_one_of_mem_frontier hK hB (h.norm_eq_one i) (h.mem_frontier i) hy
  have h2 := h1 (hsymm x hx)
  rw [inner_neg_right] at h2
  exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, h1 hx⟩)

/-- An ellipsoid in `K` whose volume is at least that of the unit ball is the unit ball. -/
theorem affineEllipsoid_eq_closedBall [FiniteDimensional ℝ E] (h : IsContactDecomposition K u w)
    (hK : Convex ℝ K) (hB : closedBall (0 : E) 1 ⊆ K) {c : E} {T : E →L[ℝ] E}
    (hT : affineEllipsoid c T ⊆ K) (hdet : 1 ≤ |T.det|) :
    affineEllipsoid c T = closedBall 0 1 := by
  obtain ⟨b, a, ha, -, hTa, hprod⟩ := exists_affineEllipsoid_eq_diagonalMap c T
  have h1 (i) : ⟪u i, c⟫ + ‖diagonalMap b a (u i)‖ ≤ 1 := by
    rw [← adjoint_diagonalMap b a, ← affineEllipsoid_subset_halfSpace_iff, ← hTa]
    exact fun x hx ↦
      inner_le_one_of_mem_frontier hK hB (h.norm_eq_one i) (h.mem_frontier i) (hT hx)
  have h2 (i) : ⟪u i, diagonalMap b a (u i)⟫ ≤ ‖diagonalMap b a (u i)‖ := by
    simpa [h.norm_eq_one] using real_inner_le_norm (u i) (diagonalMap b a (u i))
  have h3 : ∑ i, a i ≤ Fintype.card (Fin (finrank ℝ E)) := by
    rw [← trace_diagonalMap b a, ← h.sum_mul_inner_map, Fintype.card_fin, ← h.sum_weights,
      ← sub_zero (∑ i, w i), ← h.sum_mul_inner c, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [h1 i, h2 i, h.pos i]
  have h4 : ∏ i, a i ≠ 0 := by
    rw [hprod]
    exact (zero_lt_one.trans_le hdet).ne'
  have h5 : a = fun _ ↦ 1 := funext <| FinslerVolume.eq_one_of_prod_of_sum
    (fun i ↦ (ha i).lt_of_ne' (Finset.prod_ne_zero_iff.1 h4 i (Finset.mem_univ i)))
    (hdet.trans hprod.ge) h3
  rw [h5, diagonalMap_one] at h1 hTa
  have h6 (i) : w i * ⟪u i, c⟫ ≤ 0 := by
    have := h1 i
    rw [ContinuousLinearMap.id_apply, h.norm_eq_one] at this
    exact mul_nonpos_of_nonneg_of_nonpos (h.pos i).le (by linarith)
  have h7 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ h6 i).1 (h.sum_mul_inner c)
  have h8 : c = 0 := by
    rw [← h.sum_inner_smul c]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [h7 i hi, zero_smul]
  rw [hTa, affineEllipsoid_id, h8]

/-- Contact points as in John's theorem imply that the unit ball has the largest volume among the
ellipsoids in `K`. -/
theorem abs_det_le_one [FiniteDimensional ℝ E] (h : IsContactDecomposition K u w)
    (hK : Convex ℝ K) (hB : closedBall (0 : E) 1 ⊆ K) {c : E} {T : E →L[ℝ] E}
    (hT : affineEllipsoid c T ⊆ K) : |T.det| ≤ 1 := by
  borelize E
  by_contra! hdet
  have h1 := h.affineEllipsoid_eq_closedBall hK hB hT hdet.le
  rw [← affineEllipsoid_id] at h1
  have h2 := abs_det_eq_of_affineEllipsoid_eq h1
  rw [ContinuousLinearMap.det_id, abs_one] at h2
  exact hdet.ne' h2

end IsContactDecomposition

/-! ### Existence of contact points -/

section Existence

variable [FiniteDimensional ℝ E]

/-- **First-order condition.** If no ellipsoid in the convex body `K ⊇ B` has a larger volume than
the unit ball `B`, then `trace T ≤ n` for all `c + T(B) ⊆ K`. -/
theorem trace_le_finrank_of_affineEllipsoid_subset (hK : Convex ℝ K)
    (hB : closedBall (0 : E) 1 ⊆ K)
    (hmax : ∀ (c : E) (T : E →L[ℝ] E), affineEllipsoid c T ⊆ K → |T.det| ≤ 1) {c : E}
    {T : E →L[ℝ] E} (hT : affineEllipsoid c T ⊆ K) : LinearMap.trace ℝ E T ≤ finrank ℝ E := by
  obtain ⟨P, hP⟩ :=
    ContinuousLinearMap.exists_le_norm_det_id_sub_smul (ContinuousLinearMap.id ℝ E - T)
  have h1 (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) :
      affineEllipsoid (δ • c)
        (ContinuousLinearMap.id ℝ E - δ • (ContinuousLinearMap.id ℝ E - T)) ⊆ K := by
    rw [affineEllipsoid_subset_iff] at hT ⊢
    intro x hx
    have h2 := hK (hB (mem_closedBall_zero_iff.2 hx)) (hT x hx) (sub_nonneg.2 hδ.2) hδ.1
      (by ring : 1 - δ + δ = 1)
    convert h2 using 1
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
    module
  have h3 : LinearMap.trace ℝ E (ContinuousLinearMap.id ℝ E - T : E →L[ℝ] E) =
      finrank ℝ E - LinearMap.trace ℝ E T := by
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub, ContinuousLinearMap.coe_id,
      LinearMap.trace_id]
  rw [h3] at hP
  by_contra! hlt
  set q := LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) - finrank ℝ E with hq
  have hq0 : 0 < q := sub_pos.2 hlt
  have hP0 : 0 < |P| + q + 1 := by positivity
  set δ := q / (|P| + q + 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hP0).2 (by linarith [abs_nonneg P])
  have h4 := hP δ ⟨hδ.le, hδ1⟩
  have h5 := hmax _ _ (h1 δ ⟨hδ.le, hδ1⟩)
  rw [← Real.norm_eq_abs] at h5
  have h6 : δ * (|P| + q + 1) = q := div_mul_cancel₀ _ hP0.ne'
  simp only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq] at h4
  have h7 : δ * q ≤ P * δ ^ 2 := by
    have : δ * (finrank ℝ E - LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)) = -(δ * q) := by
      rw [hq]
      ring
    linarith
  have h8 : q ≤ P * δ := by
    have : δ * q ≤ δ * (P * δ) := by linarith
    exact le_of_mul_le_mul_left this hδ
  nlinarith [le_abs_self P]

/-- If the affine perturbation `x ↦ x + δ (h + H x)` moves every contact point into the interior
of its supporting half-space, then it maps the unit ball into `K` for some `δ > 0`. -/
theorem exists_affineEllipsoid_subset_of_forall_contact (hK : Convex ℝ K) (hKc : IsCompact K)
    (hB : closedBall (0 : E) 1 ⊆ K) (h : E) (H : E →L[ℝ] E)
    (hneg : ∀ u, ‖u‖ = 1 → (∀ x ∈ K, ⟪u, x⟫ ≤ 1) → ⟪u, h⟫ + ⟪u, H u⟫ < 0) :
    ∃ δ : ℝ, 0 < δ ∧ affineEllipsoid (δ • h) (ContinuousLinearMap.id ℝ E + δ • H) ⊆ K := by
  have hKne : K.Nonempty := ⟨0, hB (by simp)⟩
  let s : E → ℝ := fun u ↦ sSup ((fun x ↦ ⟪u, x⟫) '' K)
  have hs : Continuous s := hKc.continuous_sSup (by fun_prop)
  have hbdd (u : E) : BddAbove ((fun x ↦ ⟪u, x⟫) '' K) :=
    (hKc.image (by fun_prop)).bddAbove
  have hle (u : E) {x : E} (hx : x ∈ K) : ⟪u, x⟫ ≤ s u := le_csSup (hbdd u) ⟨x, hx, rfl⟩
  have hs1 {u : E} (hu : ‖u‖ = 1) : 1 ≤ s u := by
    have := hle u (hB (mem_closedBall_zero_iff.2 hu.le))
    rwa [real_inner_self_eq_norm_sq, hu, one_pow] at this
  let g : E × E → ℝ := fun p ↦ ⟪p.1, h⟫ + ⟪p.1, H p.2⟫
  have hg : Continuous g := by fun_prop
  let D : Set (E × E) := (sphere 0 1 ×ˢ closedBall 0 1) ∩ {p | 0 ≤ g p}
  have hD : IsCompact D := ((isCompact_sphere 0 1).prod (isCompact_closedBall 0 1)).inter_right
    (isClosed_le continuous_const hg)
  have hpos : ∀ p ∈ D, 0 < s p.1 - ⟪p.1, p.2⟫ := by
    rintro ⟨u, x⟩ ⟨⟨hu, hx⟩, hgp⟩
    simp only [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff] at hu hx
    have h1 : ⟪u, x⟫ ≤ 1 := by
      have := real_inner_le_norm u x
      rw [hu, one_mul] at this
      exact this.trans hx
    rcases (h1.trans (hs1 hu)).lt_or_eq with h2 | h2
    · exact sub_pos.2 h2
    · have h3 : s u = 1 := le_antisymm (h2 ▸ h1) (hs1 hu)
      have h4 : ⟪u, x⟫ = 1 := h2.trans h3
      have hx1 : ‖x‖ = 1 := le_antisymm hx (by
        have := real_inner_le_norm u x
        rwa [hu, one_mul, h4] at this)
      have h5 : u = x := (inner_eq_one_iff_of_norm_eq_one hu hx1).1 h4
      subst h5
      exact absurd hgp (not_le.2 (hneg u hu fun y hy ↦ (hle u hy).trans h3.le))
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ D, δ * g p ≤ s p.1 - ⟪p.1, p.2⟫ := by
    rcases D.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by simp [h0]⟩
    obtain ⟨p, hp, hpmin⟩ := hD.exists_isMinOn hne
      (f := fun p : E × E ↦ s p.1 - ⟪p.1, p.2⟫) (by fun_prop)
    obtain ⟨q, hq, hqmax⟩ := hD.exists_isMaxOn hne hg.continuousOn
    have hgq : 0 ≤ g q := hq.2
    refine ⟨(s p.1 - ⟪p.1, p.2⟫) / (g q + 1), div_pos (hpos p hp) (by linarith), fun r hr ↦ ?_⟩
    have h1 : g r ≤ g q := hqmax hr
    have h2 : s p.1 - ⟪p.1, p.2⟫ ≤ s r.1 - ⟪r.1, r.2⟫ := hpmin hr
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (hpos p hp).le
  refine ⟨δ, hδ, affineEllipsoid_subset_iff.2 fun x hx ↦ ?_⟩
  by_contra hyK
  obtain ⟨f, t, hf, ht⟩ := geometric_hahn_banach_closed_point hK hKc.isClosed hyK
  set v := (toDual ℝ E).symm f
  have hv (y : E) : f y = ⟪v, y⟫ := (toDual_symm_apply).symm
  have hv0 : 0 < ‖v‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    obtain ⟨k, hk⟩ := hKne
    have := (hf k hk).trans ht
    simp [hv, h0] at this
  set u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  have hsu : s u < ⟪u, δ • h + (ContinuousLinearMap.id ℝ E + δ • H) x⟫ := by
    refine lt_of_le_of_lt (csSup_le (a := ‖v‖⁻¹ * t) (hKne.image _) ?_) ?_
    · rintro _ ⟨k, hk, rfl⟩
      change ⟪u, k⟫ ≤ _
      rw [real_inner_smul_left, ← hv]
      exact mul_le_mul_of_nonneg_left (hf k hk).le (by positivity)
    · rw [real_inner_smul_left, ← hv]
      exact mul_lt_mul_of_pos_left ht (by positivity)
  have h1 : ⟪u, δ • h + (ContinuousLinearMap.id ℝ E + δ • H) x⟫ = ⟪u, x⟫ + δ * g (u, x) := by
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      real_inner_smul_right, g]
    ring
  rw [h1] at hsu
  rcases le_or_gt 0 (g (u, x)) with h2 | h2
  · have h3 := hδD (u, x) ⟨⟨mem_sphere_zero_iff_norm.2 hu, mem_closedBall_zero_iff.2 hx⟩, h2⟩
    dsimp only at h3
    linarith
  · have h3 : ⟪u, x⟫ ≤ 1 := by
      have := real_inner_le_norm u x
      rw [hu, one_mul] at this
      exact this.trans hx
    have := hs1 hu
    nlinarith [mul_pos hδ (neg_pos.2 h2)]

/-- **John's theorem.** If the closed unit ball is contained in the convex body `K` and no
ellipsoid in `K` has a larger volume, then there are contact points `uᵢ` of the ball and the
boundary of `K` and weights `wᵢ > 0` with `∑ wᵢ uᵢ = 0` and `∑ wᵢ ⟪uᵢ, x⟫ uᵢ = x` for all `x`. See
J. Matoušek, *Lectures on Discrete Geometry*, p. 327. -/
theorem exists_isContactDecomposition (hK : Convex ℝ K) (hKc : IsCompact K)
    (hB : closedBall (0 : E) 1 ⊆ K)
    (hmax : ∀ (c : E) (T : E →L[ℝ] E), affineEllipsoid c T ⊆ K → |T.det| ≤ 1) :
    ∃ (m : ℕ) (u : Fin m → E) (w : Fin m → ℝ), IsContactDecomposition K u w := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp,
      fun x ↦ Subsingleton.elim _ _⟩
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  let C : Set E := {u | ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪u, x⟫ ≤ 1}
  have hC : IsCompact C := by
    refine (isCompact_sphere (0 : E) 1).of_isClosed_subset ?_ fun u hu ↦
      mem_sphere_zero_iff_norm.2 hu.1
    have h1 : IsClosed {u : E | ‖u‖ = 1} := isClosed_eq continuous_norm continuous_const
    have h2 : IsClosed (⋂ x ∈ K, {u : E | ⟪u, x⟫ ≤ 1}) :=
      isClosed_biInter fun x _ ↦ isClosed_le (by fun_prop) continuous_const
    convert h1.inter h2 using 1
    ext u
    simp [C]
  -- The functionals `φ u : (h, H) ↦ ⟪u, h⟫ + ⟪u, H u⟫` and `τ : (h, H) ↦ trace H`.
  let ev : E → (E →L[ℝ] E) →L[ℝ] ℝ := fun u ↦
    (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E u)
  let φ : E → StrongDual ℝ (E × (E →L[ℝ] E)) := fun u ↦
    (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)) +
      (ev u).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))
  have hφ (u : E) (p : E × (E →L[ℝ] E)) : φ u p = ⟪u, p.1⟫ + ⟪u, p.2 u⟫ := by
    simp [φ, ev]
  have hφc : Continuous φ := by fun_prop
  let τ : StrongDual ℝ (E × (E →L[ℝ] E)) := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp
      ((ContinuousLinearMap.coeLM ℝ).comp (LinearMap.snd ℝ E (E →L[ℝ] E))))
  have hτ (p : E × (E →L[ℝ] E)) : τ p = LinearMap.trace ℝ E p.2 := rfl
  have key : (finrank ℝ E : ℝ)⁻¹ • τ ∈ convexHull ℝ (φ '' C) := by
    by_contra hx
    obtain ⟨f, t, hf, ht⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (hC.image hφc).convexHull.isClosed hx
    obtain ⟨p, rfl⟩ :=
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) f
    simp only [NormedSpace.dual_def, _root_.smul_apply, smul_eq_mul, hτ] at hf ht
    obtain ⟨δ, hδ, hsub⟩ := exists_affineEllipsoid_subset_of_forall_contact hK hKc hB p.1
      (p.2 - t • ContinuousLinearMap.id ℝ E) fun u hu hu1 ↦ by
        have h1 := hf (φ u) (subset_convexHull ℝ _ ⟨u, ⟨hu, hu1⟩, rfl⟩)
        rw [hφ] at h1
        simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
        linarith
    have h2 := trace_le_finrank_of_affineEllipsoid_subset hK hB hmax hsub
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_id, map_add, map_smul,
      map_sub, LinearMap.trace_id, smul_eq_mul] at h2
    rw [lt_inv_mul_iff₀ hn] at ht
    nlinarith
  obtain ⟨ι, _, z, w, hz, -, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull key
  choose u hu huz using fun i ↦ hz (mem_range_self i)
  have hsum (p : E × (E →L[ℝ] E)) :
      ∑ i, finrank ℝ E * w i * (⟪u i, p.1⟫ + ⟪u i, p.2 (u i)⟫) = LinearMap.trace ℝ E p.2 := by
    have h1 := congrArg (fun f : StrongDual ℝ (E × (E →L[ℝ] E)) ↦ f p) hwz
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, hτ, ← huz, hφ] at h1
    rw [eq_inv_mul_iff_mul_eq₀ hn.ne', Finset.mul_sum] at h1
    simpa only [mul_assoc] using h1
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, u ∘ σ.symm, fun j ↦ finrank ℝ E * w (σ.symm j),
    fun j ↦ (hu _).1, fun j ↦ ?_, fun j ↦ mul_pos hn (hw _), ?_, fun x ↦ ?_⟩
  · obtain ⟨hu1, hu2⟩ := hu (σ.symm j)
    set v := u (σ.symm j)
    refine ⟨subset_closure (hB (mem_closedBall_zero_iff.2 hu1.le)), fun hint ↦ ?_⟩
    have h1 : ∀ᶠ t : ℝ in nhds 1, t • v ∈ interior K :=
      (continuous_id.smul continuous_const).tendsto' 1 v (one_smul ℝ v)
        (isOpen_interior.mem_nhds hint)
    obtain ⟨t, ht, ht1⟩ := (h1.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
    have h2 := hu2 _ (interior_subset ht)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu1] at h2
    have ht2 : 1 < t := ht1
    linarith
  · simp only [Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ (finrank ℝ E * w i) • u i)]
    refine ext_inner_right ℝ fun y ↦ ?_
    simpa [sum_inner, real_inner_smul_left] using hsum (y, 0)
  · simp only [Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ (finrank ℝ E * w i * ⟪u i, x⟫) • u i)]
    refine ext_inner_right ℝ fun y ↦ ?_
    have h1 := hsum (0, rankOne ℝ y x)
    simp only [inner_zero_right, zero_add, rankOne_apply, real_inner_smul_right,
      trace_rankOne] at h1
    rw [← h1, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_comm x]; ring

end Existence

end TopComb

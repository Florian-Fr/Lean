module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TopComb.IdealBoundary.ConeTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TopComb.FlatStrips.Strip

/-!
# Busemann functions and the ideal boundary of a Euclidean space

Let `E` be a real inner product space.

* `exists_eq_add_smul_of_isometry`: every ray in `E` has the form `t ↦ x + t v` with `‖v‖ = 1`.
* `busemann_add_smul`: **the Busemann function of this ray is `p ↦ -⟪p - x, v⟫`**, an affine
  function. So horoballs are half-spaces and horospheres are hyperplanes orthogonal to the ray
  (`horoball_add_smul`, `horosphere_add_smul`).
* `atBoundedDist_add_smul_iff`: rays are asymptotic if and only if they have the same direction.
* `sphereHomeomorphIdealBoundary`: **the ideal boundary of a Hilbert space is its unit sphere**: a
  direction `v` corresponds to the class of the rays with this direction.
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces Topology
open scoped NNReal RealInnerProductSpace

namespace TopComb.IdealBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isometry_add_smul (x : E) {v : E} (hv : ‖v‖ = 1) :
    Isometry fun t : ℝ≥0 => x + (t : ℝ) • v :=
  Isometry.of_dist_eq fun s t => by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, NNReal.dist_eq,
      Real.norm_eq_abs]

/-- **Every ray of a Euclidean space is a half-line** `x + t v`, `t ≥ 0`. -/
theorem exists_eq_add_smul_of_isometry {γ : ℝ≥0 → E} (hγ : Isometry γ) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ t : ℝ≥0, γ t = γ 0 + (t : ℝ) • v := by
  have h1 (t : ℝ≥0) : ‖γ t - γ 0‖ = t := by
    rw [← dist_eq_norm, dist_comm, dist_ray_eq hγ zero_le, NNReal.coe_zero, sub_zero]
  have hv : ‖γ 1 - γ 0‖ = 1 := h1 1
  refine ⟨γ 1 - γ 0, hv, fun t => ?_⟩
  have h2 : ‖(γ t - γ 0) - (γ 1 - γ 0)‖ ^ 2 = (t - 1) ^ 2 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hγ.dist_eq, NNReal.dist_eq, sq_abs,
      NNReal.coe_one]
  rw [norm_sub_sq_real, h1, hv] at h2
  have h3 : ‖(γ t - γ 0) - (t : ℝ) • (γ 1 - γ 0)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h1, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    linear_combination (t : ℝ) * h2
  have h4 := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  rw [← h4]
  abel

/-- **The Busemann function of a half-line in a Euclidean space.** -/
theorem busemann_add_smul (x : E) {v : E} (hv : ‖v‖ = 1) (p : E) :
    busemann (fun t : ℝ≥0 => x + (t : ℝ) • v) p = -⟪p - x, v⟫ := by
  have hγ := isometry_add_smul x hv
  have hd (t : ℝ≥0) : dist p (x + (t : ℝ) • v) ^ 2 =
      (t - ⟪p - x, v⟫) ^ 2 + (‖p - x‖ ^ 2 - ⟪p - x, v⟫ ^ 2) := by
    rw [dist_eq_norm, ← sub_sub, norm_sub_sq_real, inner_smul_right, norm_smul, hv,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hK : 0 ≤ ‖p - x‖ ^ 2 - ⟪p - x, v⟫ ^ 2 := by
    have h1 := real_inner_mul_inner_self_le (p - x) v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv] at h1
    linarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
  · obtain ⟨T, hT⟩ := FlatStrips.exists_le_add_of_sq_le (‖p - x‖ ^ 2 - ⟪p - x, v⟫ ^ 2) hε
    set t : ℝ≥0 := (T + ⟪p - x, v⟫).toNNReal
    have h1 : T ≤ t - ⟪p - x, v⟫ := by linarith [Real.le_coe_toNNReal (T + ⟪p - x, v⟫)]
    have h2 := hT _ h1 _ (hd t).le
    linarith [busemann_le hγ p t]
  · refine ge_of_tendsto' (tendsto_busemann hγ p) fun t => ?_
    have h1 : ((t : ℝ) - ⟪p - x, v⟫) ^ 2 ≤ dist p (x + (t : ℝ) • v) ^ 2 := by
      rw [hd]
      linarith
    linarith [(le_abs_self _).trans (abs_le_of_sq_le_sq h1 dist_nonneg)]

/-- A horoball of a Euclidean space is a half-space orthogonal to the ray. -/
theorem horoball_add_smul (x : E) {v : E} (hv : ‖v‖ = 1) (r : ℝ) :
    horoball (fun t : ℝ≥0 => x + (t : ℝ) • v) r = {p | -r ≤ ⟪p - x, v⟫} := by
  ext p
  rw [mem_horoball, busemann_add_smul x hv, mem_ofPred_eq, neg_le]

/-- A horosphere of a Euclidean space is a hyperplane orthogonal to the ray. -/
theorem horosphere_add_smul (x : E) {v : E} (hv : ‖v‖ = 1) (r : ℝ) :
    horosphere (fun t : ℝ≥0 => x + (t : ℝ) • v) r = {p | ⟪p - x, v⟫ = -r} := by
  ext p
  rw [mem_horosphere, busemann_add_smul x hv, mem_ofPred_eq, neg_eq_iff_eq_neg]

/-- Half-lines are asymptotic if and only if they have the same direction. -/
theorem atBoundedDist_add_smul_iff {x y v w : E} :
    AtBoundedDist (fun t : ℝ≥0 => x + (t : ℝ) • v) (fun t : ℝ≥0 => y + (t : ℝ) • w) ↔ v = w := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    have h0 : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    set t : ℝ≥0 := ((C + ‖x - y‖ + 1) / ‖v - w‖).toNNReal
    have h1 := hC t
    have h2 : (t : ℝ) * ‖v - w‖ ≤ dist (x + (t : ℝ) • v) (y + (t : ℝ) • w) + ‖x - y‖ := by
      have h3 : (t : ℝ) • (v - w) = (x + (t : ℝ) • v - (y + (t : ℝ) • w)) - (x - y) := by module
      calc (t : ℝ) * ‖v - w‖ = ‖(t : ℝ) • (v - w)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg]
        _ ≤ _ := by rw [h3, dist_eq_norm]; exact norm_sub_le _ _
    have h4 := (div_le_iff₀ h0).1 (Real.le_coe_toNNReal ((C + ‖x - y‖ + 1) / ‖v - w‖))
    linarith
  · rintro rfl
    exact ⟨dist x y, fun t => (dist_add_right _ _ _).le⟩

variable [CompleteSpace E]

theorem idealRay_rayEnd_add_smul (x y : E) {v : E} (hv : ‖v‖ = 1) (t : ℝ≥0) :
    idealRay y (rayEnd (isometry_add_smul x hv)) t = y + (t : ℝ) • v := by
  have h1 : rayEnd (isometry_add_smul x hv) = rayEnd (isometry_add_smul y hv) :=
    (rayEnd_eq_iff _ _).2 (atBoundedDist_add_smul_iff.2 rfl)
  have h2 := congrFun (idealRay_rayEnd (isometry_add_smul y hv)) t
  simp only [NNReal.coe_zero, zero_smul, add_zero] at h2
  rw [h1, h2]

/-- The points of the rays from `0` at the time `1` are unit vectors. -/
theorem norm_idealRay_one (ξ : IdealBoundary E) : ‖idealRay 0 ξ 1‖ = 1 := by
  rw [← dist_zero_left, Bordification.dist_idealRay, NNReal.coe_one]

theorem rayEnd_idealRay_one (ξ : IdealBoundary E) :
    rayEnd (isometry_add_smul 0 (norm_idealRay_one ξ)) = ξ := by
  obtain ⟨v, hv, h⟩ := exists_eq_add_smul_of_isometry (isometry_idealRay (0 : E) ξ)
  refine Eq.trans ?_ (rayEnd_idealRay 0 ξ)
  refine (rayEnd_eq_iff _ _).2 ⟨0, fun t => (dist_eq_zero.2 ?_).le⟩
  rw [h 1, h t, idealRay_zero]
  simp

variable (E) in
/-- **The ideal boundary of a Hilbert space is homeomorphic to the unit sphere**: the unit vector
`v` corresponds to the class of the half-lines with direction `v`. -/
noncomputable def sphereHomeomorphIdealBoundary : sphere (0 : E) 1 ≃ₜ IdealBoundary E where
  toFun v := rayEnd (isometry_add_smul 0 (mem_sphere_zero_iff_norm.1 v.2))
  invFun ξ := ⟨idealRay 0 ξ 1, mem_sphere_zero_iff_norm.2 (norm_idealRay_one ξ)⟩
  left_inv v := Subtype.ext <| by
    change idealRay 0 (rayEnd _) 1 = _
    rw [idealRay_rayEnd_add_smul 0 0 (mem_sphere_zero_iff_norm.1 v.2)]
    simp
  right_inv ξ := rayEnd_idealRay_one ξ
  continuous_toFun := by
    refine (isEmbedding_idealRay 0).continuous_iff.2 (continuous_pi fun t => ?_)
    have h (v : sphere (0 : E) 1) : idealRay 0
        (rayEnd (isometry_add_smul 0 (mem_sphere_zero_iff_norm.1 v.2))) t = 0 + (t : ℝ) • (v : E) :=
      idealRay_rayEnd_add_smul 0 0 (mem_sphere_zero_iff_norm.1 v.2) t
    simp only [Function.comp_def, h]
    fun_prop
  continuous_invFun := (continuous_idealRay 0 1).subtype_mk _

theorem sphereHomeomorphIdealBoundary_apply (x : E) (v : sphere (0 : E) 1) :
    sphereHomeomorphIdealBoundary E v =
      rayEnd (isometry_add_smul x (mem_sphere_zero_iff_norm.1 v.2)) :=
  (rayEnd_eq_iff _ _).2 (atBoundedDist_add_smul_iff.2 rfl)

end TopComb.IdealBoundary

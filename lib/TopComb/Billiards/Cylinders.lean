module

public import TopComb.Billiards.Trajectories
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Reflection in balls and cylinders

Let `L` be a continuous linear map between Hilbert spaces and `S > 0`. The set of the points `x`
with `‖L x‖ ≤ S` is a closed convex set with interior points and smooth boundary: a ball if `L` is
the identity, and a cylinder in general. The outer normal at a point `w` with `‖L w‖ = S` has the
direction of `L† (L w)` (`isOuterNormal_cylinder_iff`), and the law of reflection has the explicit
form `reflectsAt_cylinder_iff`. The walls of the billiard that describes a system of balls are of
this kind, see `TopComb.Billiards.HardBalls`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace InnerProduct

namespace TopComb.Billiards

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (L : E →L[ℝ] F) {S : ℝ} {w u v ν : E}

/-- The cylinder of the points `x` with `‖L x‖ ≤ S`. -/
def cylinder (S : ℝ) : Set E := {x | ‖L x‖ ≤ S}

variable {L}

theorem mem_cylinder {x : E} : x ∈ cylinder L S ↔ ‖L x‖ ≤ S := Iff.rfl

variable (L)

theorem convex_cylinder (S : ℝ) : Convex ℝ (cylinder L S) := by
  have : cylinder L S = L ⁻¹' Metric.closedBall 0 S := by
    ext x
    rw [mem_cylinder, mem_preimage, mem_closedBall_zero_iff]
  rw [this]
  exact (convex_closedBall 0 S).linear_preimage L.toLinearMap

theorem isClosed_cylinder (S : ℝ) : IsClosed (cylinder L S) :=
  isClosed_le (by fun_prop) continuous_const

variable {L}

theorem mem_interior_cylinder {x : E} (hx : ‖L x‖ < S) : x ∈ interior (cylinder L S) :=
  mem_interior.2 ⟨{x | ‖L x‖ < S}, fun _ hy ↦ mem_cylinder.2 (mem_ofPred.1 hy).le,
    isOpen_lt (by fun_prop) continuous_const, hx⟩

variable (L) in
theorem nonempty_interior_cylinder (hS : 0 < S) : (interior (cylinder L S)).Nonempty :=
  ⟨0, mem_interior_cylinder (by simpa using hS)⟩

theorem norm_eq_of_mem_frontier_cylinder (h : w ∈ frontier (cylinder L S)) : ‖L w‖ = S :=
  le_antisymm ((isClosed_cylinder L S).frontier_subset h)
    (not_lt.1 fun h' ↦ h.2 (mem_interior_cylinder h'))

variable [CompleteSpace E] [CompleteSpace F]

theorem adjoint_apply_ne_zero (hS : 0 < S) (hw : ‖L w‖ = S) : L.adjoint (L w) ≠ 0 := fun h ↦ by
  have h1 := L.adjoint_inner_left w (L w)
  rw [h, inner_zero_left, real_inner_self_eq_norm_sq, hw] at h1
  exact (pow_pos hS 2).ne h1

/-- **The outer normal of a cylinder** at a point `w` of the cylinder. -/
theorem isOuterNormal_cylinder_iff (hS : 0 < S) (hw : w ∈ cylinder L S) :
    IsOuterNormal (cylinder L S) w ν ↔
      ‖L w‖ = S ∧ ν = ‖L.adjoint (L w)‖⁻¹ • L.adjoint (L w) := by
  constructor
  · intro h
    have hwS : ‖L w‖ = S :=
      le_antisymm hw (not_lt.1 fun h' ↦ h.notMem_interior (mem_interior_cylinder h'))
    refine ⟨hwS, ?_⟩
    obtain ⟨c, hc, rfl⟩ := exists_smul_eq_of_forall_inner_nonpos (ν := ν)
      (adjoint_apply_ne_zero hS hwS) fun d hd ↦ by
        rw [L.adjoint_inner_left] at hd
        set q := ‖L d‖ ^ 2 with hq
        have hq0 : 0 ≤ q := by positivity
        set s := -2 * ⟪L w, L d⟫ / (q + 1) with hs
        have hs0 : 0 < s := div_pos (by linarith) (by linarith)
        have h1 : s * (q + 1) = -2 * ⟪L w, L d⟫ := div_mul_cancel₀ _ (by positivity)
        have h2 : w + s • d ∈ cylinder L S := by
          refine abs_le_of_sq_le_sq' ?_ hS.le |>.2
          rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs, hwS, ← hq]
          nlinarith [mul_pos hs0 hs0]
        have h3 := h.inner_le _ h2
        rw [add_sub_cancel_left, inner_smul_right] at h3
        exact nonpos_of_mul_nonpos_right h3 hs0
    have h6 := h.norm_eq
    rw [norm_smul, Real.norm_of_nonneg hc] at h6
    rw [eq_inv_of_mul_eq_one_left h6]
  · rintro ⟨hwS, rfl⟩
    refine ⟨norm_smul_inv_norm (adjoint_apply_ne_zero hS hwS), fun z hz ↦ ?_⟩
    rw [real_inner_smul_left, L.adjoint_inner_left, map_sub, inner_sub_right,
      real_inner_self_eq_norm_sq, hwS]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have h1 := real_inner_le_norm (L w) (L z)
    rw [hwS] at h1
    nlinarith [mul_le_mul_of_nonneg_left (mem_cylinder.1 hz) hS.le]

/-- Cylinders have a smooth boundary. -/
theorem isSmoothAt_cylinder (hS : 0 < S) (hw : w ∈ frontier (cylinder L S)) :
    IsSmoothAt (cylinder L S) w := by
  have hw' : w ∈ cylinder L S := (isClosed_cylinder L S).frontier_subset hw
  simp only [IsSmoothAt, isOuterNormal_cylinder_iff hS hw', norm_eq_of_mem_frontier_cylinder hw,
    true_and]
  exact existsUnique_eq

/-- **The law of reflection for a cylinder.** -/
theorem reflectsAt_cylinder_iff (hS : 0 < S) :
    ReflectsAt (cylinder L S) w u v ↔ ‖L w‖ = S ∧ ⟪L w, L u⟫ < 0 ∧
      v = u - (2 * ⟪L w, L u⟫ / ‖L.adjoint (L w)‖ ^ 2) • L.adjoint (L w) := by
  have key {ν : E} (hw : ‖L w‖ = S) (hν : ν = ‖L.adjoint (L w)‖⁻¹ • L.adjoint (L w)) :
      (⟪ν, u⟫ < 0 ↔ ⟪L w, L u⟫ < 0) ∧ (ℝ ∙ ν)ᗮ.reflection u =
        u - (2 * ⟪L w, L u⟫ / ‖L.adjoint (L w)‖ ^ 2) • L.adjoint (L w) := by
    have h0 : 0 < ‖L.adjoint (L w)‖ := norm_pos_iff.2 (adjoint_apply_ne_zero hS hw)
    have h1 : ⟪ν, u⟫ = ‖L.adjoint (L w)‖⁻¹ * ⟪L w, L u⟫ := by
      rw [hν, real_inner_smul_left, L.adjoint_inner_left]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact ⟨fun h ↦ (pos_iff_neg_of_mul_neg h).1 (inv_pos.2 h0),
        mul_neg_of_pos_of_neg (inv_pos.2 h0)⟩
    · rw [reflection_eq_sub (hν ▸ norm_smul_inv_norm (adjoint_apply_ne_zero hS hw)), h1, hν,
        smul_smul]
      congr 2
      field_simp
  constructor
  · rintro ⟨hw, ν, hν, hu, rfl⟩
    obtain ⟨hwS, hν⟩ := (isOuterNormal_cylinder_iff hS hw).1 hν
    exact ⟨hwS, (key hwS hν).1.1 hu, (key hwS hν).2⟩
  · rintro ⟨hwS, hu, rfl⟩
    have hw : w ∈ cylinder L S := hwS.le
    exact ⟨hw, _, (isOuterNormal_cylinder_iff hS hw).2 ⟨hwS, rfl⟩, (key hwS rfl).1.2 hu,
      (key hwS rfl).2⟩

end TopComb.Billiards

module

public import UnitSphereFib.Defs
import TopComb.Index.InvolutionFixedPoint

@[expose] public section

/-!
# There is no fibration of `ℝ^d` by unit spheres

Section 1 of arXiv:2210.13981 states that `ℝ^d` has no global fibration by unit spheres.
`not_isFibration_univ` proves this for unit `n`-spheres in `ℝ^d`, for all `d` and `n`.

Let `c(p)` be the center of the fiber through `p`. The reflection `τ(p) = 2c(p) - p` maps each
fiber to itself, so `c(τ(p)) = c(p)`, and `τ` is a continuous involution of `ℝ^d`. By the
Borsuk–Ulam theorem it has a fixed point `p` (`TopComb.Involution.exists_fixedPoint`). Then
`p = c(p)`, but `p` has distance `1` from `c(p)`. The proof uses the continuity of the center, not
that of the planes, and does not use the long exact sequence of a fibration. It includes the case
`n = 0`, where the fibers are pairs of points at distance `2`.
-/

open Set

namespace UnitSphereFib

variable {d n : ℕ}

/-- The point of a unit sphere opposite to a given point is a point of the sphere. -/
theorem UnitSphere.reflection_mem_carrier {S : UnitSphere d n} {x : Euc d} (hx : x ∈ S.carrier) :
    (2 : ℝ) • S.center - x ∈ S.carrier := by
  have h : (2 : ℝ) • S.center - x - S.center = -(x - S.center) := by module
  rw [UnitSphere.mem_carrier, h, norm_neg]
  exact ⟨S.plane.neg_mem hx.1, hx.2⟩

/-- **`ℝ^d` has no global fibration by unit spheres** (stated in Section 1 of arXiv:2210.13981):
for all `d` and `n`, there is no fibration of `ℝ^d` by unit `n`-spheres. -/
theorem not_isFibration_univ (F : Euc d → UnitSphere d n) : ¬ IsFibration univ n F := by
  intro hF
  have hc : Continuous fun p => (F p).center :=
    continuousOn_univ.mp hF.continuousOn_center
  have hτ : Continuous fun p => (2 : ℝ) • (F p).center - p := by fun_prop
  have hi : Function.Involutive fun p => (2 : ℝ) • (F p).center - p := by
    intro p
    have h := hF.eq_of_mem p (mem_univ p) _
      (UnitSphere.reflection_mem_carrier (hF.mem p (mem_univ p)))
    simp only [h, sub_sub_cancel]
  obtain ⟨p, hp⟩ := TopComb.Involution.exists_fixedPoint hτ hi
  have h1 := (hF.mem p (mem_univ p)).2
  have h2 : p - (F p).center = 0 := by
    have : (2 : ℝ) • (p - (F p).center) = 0 := by
      rw [← neg_eq_zero, ← sub_eq_zero.mpr hp]
      module
    simpa using this
  simp [h2] at h1

end UnitSphereFib

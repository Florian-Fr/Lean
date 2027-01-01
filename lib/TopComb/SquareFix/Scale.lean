module

public import TopComb.SquareFix.Distance
public import TopComb.SquareSnap.Symmetry

/-!
# The parameter of the compression

Scale the distance to the cubical space by time. A distance of one
quarter or more gives a full compression at the end of the deformation.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap unitInterval
open scoped Classical

namespace TopComb.SquareFix

variable {n w h : ℕ}

/-- Width of the flattened neighborhood of each grid level. -/
def width (u : I × Board n w h) : ℝ := u.1.val * radius u.2

theorem width_bounds (u : I × Board n w h) : 0 ≤ width u ∧ width u ≤ 1/4 :=
  ⟨mul_nonneg u.1.property.1 (radius_bounds u.2).1,
    (mul_le_of_le_one_left (radius_bounds u.2).1 u.1.property.2).trans (radius_bounds u.2).2⟩

theorem width_continuous : Continuous (width (n:=n) (w:=w) (h:=h)) :=
  (continuous_subtype_val.comp continuous_fst).mul (radius_continuous.comp continuous_snd)

/-- Time in the interpolation from compressed to original coordinates. -/
def clock (u : I × Board n w h) : I :=
  ⟨1 - 4 * width u,by
    obtain ⟨h₁,h₂⟩ := width_bounds u
    constructor <;> linarith⟩

theorem clock_continuous : Continuous (clock (n:=n) (w:=w) (h:=h)) :=
  (continuous_const.sub (continuous_const.mul width_continuous)).subtype_mk _

theorem clock_one {u : I × Board n w h} (h : width u = 0) : clock u = 1 := by
  ext
  simp [clock,h]

theorem clock_zero {u : I × Board n w h} (h : width u = 1/4) : clock u = 0 := by
  ext
  norm_num [clock,h]

theorem last (x : Board n w h) : width (1,x) = radius x := by simp [width]

theorem width_perm (x : Board n w h) (t : I) (e : Equiv.Perm (Fin n)) :
    width (t,relabelB e x) = width (t,x) := by
  rw [width,width,radius_perm x (relabelB e x) e (fun _ => rfl)]

end TopComb.SquareFix

module

public import TopComb.Rips.Critical.CircleUpper
public import GHSpheres.Equator

@[expose] public section

/-! # Attained modulus for odd functions to the circle -/

namespace GHSpheres

open TopComb.Rips
open Real
open scoped ENNReal

/-- The numerical conclusion of Example 7.8, with exact attainment in both degrees.
The even-dimensional function is the restriction of the odd-dimensional function to its equator. -/
theorem example78 (l : ℕ) :
    ∃ (f : GeoSphere (2*l+1) → GeoSphere 1) (g : GeoSphere (2*l) → GeoSphere 1),
      (∀ x, f (-x) = -f x) ∧ (∀ x, g (-x) = -g x) ∧
      (∀ x, g x = f (GeoSphere.ofSphere (Equator.point (2*l) x.toSphere))) ∧
      modDisc f = ENNReal.ofReal (2*π*l/(2*(l:ℝ)+1)) ∧
      modDisc g = ENNReal.ofReal (2*π*l/(2*(l:ℝ)+1)) := by
  obtain ⟨f,odd,up⟩ := exists_odd_circle_modDisc_le l
  let e : GeoSphere (2*l) → GeoSphere (2*l+1) := fun x =>
    GeoSphere.ofSphere (Equator.point (2*l) x.toSphere)
  have iso : Isometry e := Isometry.of_dist_eq fun x y => Equator.angle_eq _ x.toSphere y.toSphere
  have eqv (x : GeoSphere (2*l)) : e (-x) = -e x :=
    Subtype.ext ((Equator.inclusion (2*l)).map_neg x.toSphere.val)
  have gOdd (x : GeoSphere (2*l)) : (f ∘ e) (-x) = -(f ∘ e) x := by simp [eqv, odd]
  have hlo : 2*π*l/(2*(l:ℝ)+1) ≤ cnk 1 (2*l) := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simpa using cnk_nonneg 1 0
    · exact circleRadius_le_cnk_even l h
  have low := (ENNReal.ofReal_le_ofReal hlo).trans (cnk_le_modDisc (f ∘ e) gOdd)
  have mc := modDisc_comp_le f e iso.continuous
  exact ⟨f, f ∘ e, odd, gOdd, fun _ => rfl, up.antisymm (low.trans mc), (mc.trans up).antisymm low⟩

end GHSpheres

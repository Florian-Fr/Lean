module

public import TopComb.TwoTileBraid.Direction

/-!
# Unoriented directions

Squaring on the Euclidean circle identifies precisely the two
orientations of a line.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Complex
open scoped Classical

namespace TopComb.TwoTileBraid

variable {w h : ℕ}

/-- The opposite direction. -/
def opposite (x : Rim) : Rim :=
  ⟨-x.val,by simpa [size] using x.property⟩

theorem unit_opposite (x : Rim) : circle (opposite x) = -circle x := by
  change unit (opposite x) = -unit x
  apply Subtype.ext
  rw [Circle.coe_neg]
  change ‖-x.val‖⁻¹ • (-x.val) = -(‖x.val‖⁻¹ • x.val)
  rw [norm_neg,smul_neg]

theorem opposite_twice (x : Rim) : opposite (opposite x) = x :=
  circle.injective (by rw [unit_opposite,unit_opposite,neg_neg])

/-- Squared unit direction. -/
def angle (x : Rim) : Circle := circle x ^ 2

theorem angle_eq (x y : Rim) : angle x = angle y ↔ x = y ∨ x = opposite y := by
  constructor
  · intro h
    have he : (circle x : ℂ)^2 = (circle y : ℂ)^2 := congrArg Subtype.val h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp
      (fun e => circle.injective (Subtype.ext e))
      (fun e => circle.injective (by rw [unit_opposite]; exact Subtype.ext e))
  rintro (rfl|rfl)
  · rfl
  simp [angle,unit_opposite]

theorem angle_onto : Function.Surjective angle := by
  intro z
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  refine ⟨circle.symm (Circle.exp (t/2)),?_⟩
  rw [angle,Homeomorph.apply_symm_apply,pow_two,← Circle.exp_add,add_halves]

/-- Unoriented lines with their quotient topology. -/
abbrev Line := Quotient (Setoid.ker angle)

/-- A line is determined by twice its angle. -/
def lineCircle : Line ≃ₜ Circle := by
  letI : CompactSpace Rim := circle.symm.compactSpace
  let f : C(Rim,Circle) := ⟨angle,circle.continuous.pow 2⟩
  have h : Topology.IsQuotientMap f :=
    Topology.IsQuotientMap.of_surjective_continuous angle_onto f.continuous
  exact h.homeomorph

end TopComb.TwoTileBraid

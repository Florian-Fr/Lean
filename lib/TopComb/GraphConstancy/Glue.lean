module

public import TopComb.ThinBands.Network
public import TopComb.ZigzagDistance.Metric

/-!
# Gluing a regular band deformation to a closed subset

The deformation of an elementary slab fixes the central level.
It extends by the identity across any closed subset intersecting
the slab in that level. This applies at either end of a regular band.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TopComb.ThinBands TopComb.ZigzagDistance
open CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap Classical

universe u

namespace TopComb.GraphConstancy

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ}
    {a b c : ℝ} {A B : Set X}

/-- The two closed pieces of an inclusion, with the original part fixed. -/
structure Patch (f : X → ℝ) (a b c : ℝ) (A B : Set X) where
  /-- Deformation of the attached slab onto the central fiber. -/
  band : Split f a b c
  closed : IsClosed A
  attach : ∀ x, x ∈ A → f x ∈ Icc a b → f x = c
  core : ∀ x, f x = c → x ∈ A
  eq : ∀ x, x ∈ B ↔ x ∈ A ∨ f x ∈ Icc a b

namespace Patch

variable (P : Patch f a b c A B)

/-- Deform the attached part, leaving the original subset pointwise fixed. -/
def moveOn (z : unitInterval × B) : X :=
  if h : f z.2.val ∈ Icc a b then P.band.slide (z.1,⟨z.2.val,h⟩) else z.2.val

theorem move_on_slab (z : unitInterval × B) (h : f z.2.val ∈ Icc a b) :
    P.moveOn z = P.band.slide (z.1,⟨z.2.val,h⟩) := dite_eq_left h

theorem move_fixed (z : unitInterval × B) (h : z.2.val ∈ A) :
    P.moveOn z = z.2.val := by
  unfold moveOn
  split
  · rename_i hb
    exact P.band.slide_eq _ (P.attach _ h hb)
  rfl

theorem move_mem (z : unitInterval × B) : P.moveOn z ∈ B := by
  rcases (P.eq _).mp z.2.property with h|h
  · rw [P.move_fixed z h]
    exact z.2.property
  apply (P.eq _).mpr
  right
  rw [P.move_on_slab z h,P.band.slide_height]
  exact ThinBands.move_mem P.band.middle h _

theorem move_zero (x : B) : P.moveOn (0,x) ∈ A := by
  rcases (P.eq _).mp x.property with h|h
  · rw [P.move_fixed _ h]
    exact h
  apply P.core
  rw [P.move_on_slab _ h,P.band.slide_height]
  simp [ThinBands.move]

theorem move_one (x : B) : P.moveOn (1,x) = x.val := by
  rcases (P.eq _).mp x.property with h|h
  · exact P.move_fixed _ h
  rw [P.move_on_slab _ h]
  exact P.band.slide_one _

variable [T2Space X]

theorem continuous_move : Continuous P.moveOn := by
  let v (z : unitInterval × B) := z.2.val
  let U := v ⁻¹' A
  let V := {z | f (v z) ∈ Icc a b}
  have hv : Continuous v := continuous_subtype_val.comp continuous_snd
  have hu : IsClosed U := P.closed.preimage hv
  have hw : IsClosed V := isClosed_Icc.preimage (P.band.height.comp hv)
  have h₁ : ContinuousOn P.moveOn U := hv.continuousOn.congr fun z h => P.move_fixed z h
  have h₂ : ContinuousOn P.moveOn V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let w (z : V) : Slab f a b := ⟨v z.val,z.property⟩
    have hc : Continuous w := (hv.comp continuous_subtype_val).subtype_mk _
    have hm := P.band.continuous_slide.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk hc)
    refine hm.congr ?_
    intro z
    exact (P.move_on_slab _ z.property).symm
  have h := h₁.union_of_isClosed h₂ hu hw
  rw [show U ∪ V = univ from eq_univ_of_forall fun z => (P.eq _).mp z.2.property] at h
  exact continuousOn_univ.mp h

end Patch

end TopComb.GraphConstancy

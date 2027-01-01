module

public import TopComb.SquareFix.Flatten

/-!
# A retraction relative to every cubical configuration

At the final time either the flattening already reaches the cubical
space or the subsequent compression runs all the way to its endpoint.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap unitInterval
open scoped Classical

namespace TopComb.SquareFix

variable {n w h : ℕ}

/-- Apply the interpolation to a flattened configuration. -/
def move (n w h : ℕ) : C(I × Board n w h, Board n w h) :=
  ⟨fun u => motion n w h (clock u,flatten n w h u),
    (motion n w h).continuous.comp (clock_continuous.prodMk (flatten n w h).continuous)⟩

theorem start {u : I × Board n w h} (hu : width u = 0) : move n w h u = u.2 := by
  change motion n w h (clock u,flatten n w h u) = _
  rw [clock_one hu,unchanged hu]
  exact (motion n w h).apply_one _

theorem fixed (y : Discrete n w h) (t : I) :
    move n w h (t,inclusion n w h y) = inclusion n w h y :=
  start (by simp [width,radius_zero])

theorem end_mem (x : Board n w h) :
    ∃ y : Discrete n w h, move n w h (1,x) = inclusion n w h y := by
  change ∃ y, motion n w h (clock (1,x),flatten n w h (1,x)) = inclusion n w h y
  rcases (radius_bounds x).2.eq_or_lt with hx | hx
  · rw [clock_zero ((last x).trans hx)]
    exact ⟨compress n w h (flatten n w h (1,x)),(motion n w h).apply_zero _⟩
  obtain ⟨z,hz⟩ := near_flat x hx
  rw [hz]
  exact ⟨discreteMotion n w h (clock (1,x),z),rfl⟩

/-- Endpoint of the deformation, viewed in the cubical space. -/
def retract (n w h : ℕ) : C(Board n w h, Discrete n w h) where
  toFun x := (end_mem x).choose
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have hc : Continuous (fun x : Board n w h => (move n w h (1,x)).val) :=
      continuous_subtype_val.comp ((move n w h).continuous.comp
        (continuous_const.prodMk continuous_id))
    exact hc.congr fun x => congrArg Subtype.val (end_mem x).choose_spec

theorem left_inverse (y : Discrete n w h) :
    retract n w h (inclusion n w h y) = y :=
  Subtype.ext (congrArg (fun z : Board n w h => z.val)
    ((end_mem (inclusion n w h y)).choose_spec.symm.trans (fixed y 1)))

theorem equivariant (x : Board n w h) (t : I) (e : Equiv.Perm (Fin n)) :
    move n w h (t,relabelB e x) = relabelB e (move n w h (t,x)) := by
  have hc : clock (t,relabelB e x) = clock (t,x) :=
    Subtype.ext (congrArg (fun d => 1 - 4*d) (width_perm x t e))
  simp only [move,ContinuousMap.coe_mk,hc,flat_perm]
  rfl

end TopComb.SquareFix

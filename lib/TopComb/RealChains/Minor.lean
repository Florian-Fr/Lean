module

public import TopComb.RealChains.Model

/-!
# Invertible minors and graph recovery

A fixed choice of columns selects a square minor of each quotient
map. Its inverse gives the graph slope, also for rank zero.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}
variable (e : Axes n a r) (j : Columns n a r) (d : Ambient n a) (z : Param n a r)

/-- Square subblocks in the chart. -/
def minor (i : Fin n) := (blocks e d i).comp (j i)

/-- The open locus of invertible selected minors in the ambient space. -/
def regular := {d : Ambient n a | ∀ i, IsUnit (minor e j d i)}

theorem differentiable_minor (i : Fin n) :
    Differentiable ℝ (fun x => minor e j x i) := by
  unfold minor blocks
  fun_prop

theorem regular_open : IsOpen (regular e j) := by
  rw [regular,ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    Units.isOpen.preimage (differentiable_minor e j i).continuous

theorem cancel_minor (h : d ∈ regular e j) (i : Fin n) (u : I r i.val) :
    minor e j d i (Ring.inverse (minor e j d i) u) = u :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h i)) u

/-- Slopes recovered by applying the inverse minor. -/
def slopes : Slopes n a r := fun i =>
  if h : i.val < n then
    let k : Fin n := ⟨i.val,h⟩
    (sndCoord (e i)).comp ((d k).comp
      ((side (e k.succ)).comp ((j k).comp (Ring.inverse (minor e j d k)))))
  else 0

theorem slopes_at (i : Fin n) (u : I r i.val) :
    slopes e j d i.castSucc u =
      sndCoord (e i.castSucc) (d i (side (e i.succ)
        (j i (Ring.inverse (minor e j d i) u)))) := by
  simp only [slopes,Fin.val_castSucc,dite_eq_left i.isLt,ContinuousLinearMap.comp_apply]

/-- Coordinates obtained from a tuple of differentials. -/
def unpack : Param n a r := (slopes e j d,blocks e d)

theorem differentiable_inverse {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {b : F →L[ℝ] F} (hb : IsUnit b) :
    DifferentiableAt ℝ Ring.inverse b := by
  obtain ⟨x,rfl⟩ := hb
  exact (contDiffAt_ringInverse ℝ (n := 1) x).differentiableAt one_ne_zero

theorem differentiable_unpack : DifferentiableOn ℝ (unpack e j) (regular e j) := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  refine DifferentiableAt.prodMk ?_ (differentiable_blocks e x)
  apply differentiableAt_pi.mpr
  intro i
  by_cases h : i.val < n
  · let k : Fin n := ⟨i.val,h⟩
    have ht : DifferentiableAt ℝ (fun y => Ring.inverse (minor e j y k)) x :=
      DifferentiableAt.comp (g := Ring.inverse) (f := fun y => minor e j y k) x
        (differentiable_inverse (b := minor e j x k) (hx k)) (differentiable_minor e j k x)
    simp only [slopes,dite_eq_left h]
    unfold k at ht
    fun_prop
  simp only [slopes,dite_eq_right h]
  exact differentiableAt_const _

end TopComb.RealChains

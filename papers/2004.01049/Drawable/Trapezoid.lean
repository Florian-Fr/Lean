module

public import Drawable.GeometryDefs
public import Mathlib.Tactic.FieldSimp

/-! # The circumradius of an isosceles trapezoid

Lemma 3.4 of arXiv:2004.01049, with an explicit circumcenter on the axis of symmetry.
-/

@[expose] public section

noncomputable section

open Metric

namespace Drawable

/-- The vertices of the isosceles trapezoid in Lemma 3.4 of arXiv:2004.01049. -/
def trapezoidVertices (a b h : ℝ) : Finset P :=
  {pt (-a / 2) h, pt (a / 2) h, pt (-b / 2) 0, pt (b / 2) 0}

/-- Lemma 3.4 of arXiv:2004.01049: the circumradius of an isosceles trapezoid with
parallel sides `a < b`, height `h`, and leg length `c` is `c * √(a * b + c²) / (2 * h)`.
The convention `0 ≤ a` includes the degenerate shorter side. -/
theorem lemma_3_4 {a b h : ℝ} (ha : 0 ≤ a) (hab : a < b) (hh : 0 < h) :
    let c := Real.sqrt ((b - a) ^ 2 / 4 + h ^ 2)
    ∃ O : P, ∀ V ∈ trapezoidVertices a b h,
      dist O V = c * Real.sqrt (a * b + c ^ 2) / (2 * h) := by
  let c := Real.sqrt ((b - a) ^ 2 / 4 + h ^ 2)
  let t := (a ^ 2 - b ^ 2 + 4 * h ^ 2) / (8 * h)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hb : 0 ≤ b := ha.trans hab.le
  have hc2 : c ^ 2 = (b - a) ^ 2 / 4 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hrad : 0 ≤ a * b + c ^ 2 := by positivity
  have hR : 0 ≤ c * Real.sqrt (a * b + c ^ 2) / (2 * h) := by positivity
  have hR2 : (c * Real.sqrt (a * b + c ^ 2) / (2 * h)) ^ 2 =
      c ^ 2 * (a * b + c ^ 2) / (2 * h) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hrad]
  refine ⟨pt 0 t, ?_⟩
  intro V hV
  apply (sq_eq_sq₀ dist_nonneg hR).mp
  simp only [trapezoidVertices, Finset.mem_insert, Finset.mem_singleton] at hV
  rcases hV with rfl | rfl | rfl | rfl <;>
    rw [dist_sq_coordinates, hR2] <;>
    simp only [pt_zero, pt_one, hc2] <;>
    dsimp only [t] <;>
    field_simp [hh.ne'] <;>
    ring

end Drawable

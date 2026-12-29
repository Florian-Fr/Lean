module

public import TopComb.NestedPartitions.Tree
public import TopComb.WheelPartitions.KKM
public import TopComb.MassPartition.HalfSpace

/-!
# A half of a diagonally dissected wheel

For Theorem 1.3 of arXiv:2612.18899 use a horizontal diagonal with
endpoints at abscissas ±w. In either half-plane the apex has height h
above the diagonal in the inward coordinate y and abscissa ah. The ray
through it starts at the midpoint of the diagonal.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter TopComb.NestedPartitions
open scoped Topology

namespace TopComb.DissectedWheel

/-- Signed vertical coordinate measured from the cutting line. -/
def y (t d : ℝ) (p : Plane) := d * (p 1 - t)

/-- Horizontal coordinate sheared to put the apex on the vertical axis. -/
def q (t d a : ℝ) (p : Plane) := p 0 - a * y t d p

/-- Signed side equation with the exterior on its positive side. -/
def wall (t d w a h s : ℝ) (p : Plane) := w * (y t d p - h) + h * s * q t d a p

/-- Half-plane, including the cutting line. -/
def half (t d : ℝ) := {p | 0 ≤ y t d p}

/-- The triangle on the diagonal. -/
def core (t d w a h : ℝ) := {p | 0 ≤ y t d p ∧ wall t d w a h 1 p ≤ 0 ∧
    wall t d w a h (-1) p ≤ 0}

/-- Cell beyond one side, with s equal to 1 on the right and −1 on the left. -/
def outer (t d w a h s : ℝ) := {p | 0 ≤ y t d p ∧ 0 ≤ s * q t d a p ∧
    0 ≤ wall t d w a h s p}

variable {μ : Measure Plane} {d w s : ℝ}

theorem line_null (hμ : μ ≪ volume) (u v c : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    μ {p : Plane | u * p 0 + v * p 1 = c} = 0 := by
  have h : (!₂[u, v] : Plane) ≠ 0 := by
    intro e
    rcases hn with h | h
    · exact h (by simpa using congrArg (fun p : Plane => p 0) e)
    · exact h (by simpa using congrArg (fun p : Plane => p 1) e)
  refine measure_mono_null ?_ (PowerDiagrams.measure_setOf_inner_eq hμ h c)
  intro p hp
  change inner ℝ (!₂[u, v] : Plane) p = c
  simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    using (show u * p 0 + v * p 1 = c from hp)

theorem y_null (hμ : μ ≪ volume) (t c : ℝ) (hd : d ≠ 0) :
    μ {p | y t d p = c} = 0 := by
  refine measure_mono_null ?_ (line_null hμ 0 d (c+d*t) (.inr hd))
  rintro p (hp : d * (p 1 - t) = c)
  change 0 * p 0 + d * p 1 = _
  linarith

theorem q_null (hμ : μ ≪ volume) (t d a : ℝ) :
    μ {p | q t d a p = 0} = 0 := by
  refine measure_mono_null ?_ (line_null hμ 1 (-a*d) (-a*d*t) (.inl one_ne_zero))
  intro p hp
  change p 0 - a * (d * (p 1 - t)) = 0 at hp
  change 1 * p 0 + -a*d*p 1 = _
  linarith

theorem wall_null (hμ : μ ≪ volume) (hd : d ≠ 0) (hw : 0 < w) (hs : s ≠ 0)
    (t a h : ℝ) : μ {p | wall t d w a h s p = 0} = 0 := by
  by_cases he : h = 0
  · simpa [wall, he, hw.ne'] using y_null hμ t 0 hd
  refine measure_mono_null ?_ (line_null hμ (h*s) ((w-h*s*a)*d)
    (w*h+(w-h*s*a)*d*t) (.inl (mul_ne_zero he hs)))
  intro p hp
  simp only [mem_ofPred_eq, wall, q, y] at *
  linarith

theorem closed_outer (t d w a h s : ℝ) : IsClosed (outer t d w a h s) :=
  (isClosed_le continuous_const (by unfold y; fun_prop : Continuous (y t d))).inter
    ((isClosed_le continuous_const (show Continuous fun p => s * q t d a p by
      unfold q y; fun_prop)).inter (isClosed_le continuous_const (show
        Continuous (wall t d w a h s) by unfold wall q y; fun_prop)))

theorem closed_core (t d w a h : ℝ) : IsClosed (core t d w a h) :=
  (isClosed_le continuous_const (by unfold y; fun_prop : Continuous (y t d))).inter
    ((isClosed_le (show Continuous (wall t d w a h 1) by unfold wall q y; fun_prop)
      continuous_const).inter (isClosed_le (show Continuous (wall t d w a h (-1)) by
        unfold wall q y; fun_prop) continuous_const))

theorem cover (t d w a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    core t d w a h ∪ (outer t d w a h 1 ∪ outer t d w a h (-1)) = half t d := by
  ext p
  simp only [core, outer, half, mem_union, mem_ofPred_eq, wall, mul_one, one_mul,
    mul_neg, neg_mul]
  by_cases hq : 0 ≤ q t d a p
  · have := mul_nonneg hh hq
    grind
  · have := mul_nonpos_of_nonneg_of_nonpos hh (le_of_not_ge hq)
    grind

theorem sum_mass [IsFiniteMeasure μ] (hμ : μ ≪ volume) (hd : d ≠ 0) (hw : 0 < w)
    (t a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    μ.real (core t d w a h) + μ.real (outer t d w a h 1) +
      μ.real (outer t d w a h (-1)) = μ.real (half t d) := by
  have hz : AEDisjoint μ (outer t d w a h 1) (outer t d w a h (-1)) := by
    refine measure_mono_null ?_ (q_null hμ t d a)
    rintro p ⟨⟨_, ho, _⟩, _, ho', _⟩
    exact show q t d a p = 0 by linarith
  have hd' : AEDisjoint μ (core t d w a h)
      (outer t d w a h 1 ∪ outer t d w a h (-1)) := by
    refine measure_mono_null ?_ (measure_union_null
      (wall_null hμ hd hw one_ne_zero t a h)
      (wall_null hμ hd hw (neg_ne_zero.mpr one_ne_zero) t a h))
    rintro p ⟨⟨_, h₁, h₂⟩, hp | hp⟩
    · exact .inl (le_antisymm h₁ hp.2.2)
    · exact .inr (le_antisymm h₂ hp.2.2)
  rw [← cover t d w a hh, measureReal_union₀
    ((closed_outer ..).union (closed_outer ..)).measurableSet.nullMeasurableSet hd',
    measureReal_union₀ (closed_outer ..).measurableSet.nullMeasurableSet hz, add_assoc]

end TopComb.DissectedWheel

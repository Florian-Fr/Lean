module

public import TopComb.MotionPlanning.Basic
public import TopComb.MotionPlanning.GeometryExtra

@[expose] public section

/-!
# Extending a good lift from a sphere to a ball

This is the first inductive claim in Theorem 3.5 of arXiv:1906.04417.
The width is the height of the vertical chord. It stays positive at the
endpoints of every nondegenerate chord and also works in dimension zero.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Classical
open TopComb.Examples (Sphere)

namespace TopComb.MotionPlanning

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The hypotheses for the ordered version of the lifted motion planning
theorem. Only the forward implication in the order-equivariance hypothesis
is needed. -/
structure LiftedSystem (φ : Y → Z) (ρ : Y → Y) (σ : Z → Z) (r : Y → Y → Prop) where
  planner : LiftedMPA φ r
  continuous_φ : Continuous φ
  continuous_ρ : Continuous ρ
  continuous_σ : Continuous σ
  involutive_σ : Function.Involutive σ
  equivariant : ∀ y, φ (ρ y) = σ (φ y)
  refl : ∀ y, r y y
  trans : ∀ {a b c}, r a b → r b c → r a c
  step : ∀ y, r y (ρ y)
  mono : ∀ {a b}, r a b → r (ρ a) (ρ b)
  bounds : ∀ w a b t, w ∈ Ioc (0 : ℝ) 1 → r a b → t ∈ Icc (0 : ℝ) 1 →
    r a (planner.s w a b t) ∧ r (planner.s w a b t) b

variable {φ : Y → Z} {ρ : Y → Y} {σ : Z → Z} {r : Y → Y → Prop}

/-- The induction invariant on a sphere. The lift may jump on the equator,
whereas its projection is continuous. -/
structure GoodLift (D : LiftedSystem φ ρ σ r) (n : ℕ) (y₀ : Y)
    (α : Sphere n → Y) : Prop where
  positive_bounds : ∀ x, IsPositive x.val → r y₀ (α x) ∧ r (α x) (ρ^[n] y₀)
  antipodal_positive : ∀ x, IsPositive x.val → α (-x) = ρ (α x)
  vertical_order : ∀ x : Disk n, x ∉ equator n → r (α (upper x)) (α (lower x))
  continuous_upper : ContinuousOn α {x | 0 < x.val (Fin.last n)}
  continuous_projected : Continuous (φ ∘ α)

namespace GoodLift

variable {D : LiftedSystem φ ρ σ r} {n : ℕ} {y₀ : Y} {α : Sphere n → Y}
    (h : GoodLift D n y₀ α)

include h

theorem all_bounds (x : Sphere n) : r y₀ (α x) ∧ r (α x) (ρ^[n + 1] y₀) := by
  rcases sphere_positive_or_neg x with hx | hx
  · obtain ⟨hl, hu⟩ := h.positive_bounds x hx
    refine ⟨hl, D.trans hu ?_⟩
    simpa only [Function.iterate_succ_apply'] using D.step (ρ^[n] y₀)
  · obtain ⟨hl, hu⟩ := h.positive_bounds (-x) hx
    have he : α x = ρ (α (-x)) := by simpa using h.antipodal_positive (-x) hx
    rw [he]
    exact ⟨D.trans (D.step y₀) (D.mono hl), by
      simpa only [Function.iterate_succ_apply'] using D.mono hu⟩

theorem projected_antipodal (x : Sphere n) : φ (α (-x)) = σ (φ (α x)) := by
  rcases sphere_positive_or_neg x with hx | hx
  · rw [h.antipodal_positive x hx, D.equivariant]
  · have he : α x = ρ (α (-x)) := by simpa using h.antipodal_positive (-x) hx
    rw [he, D.equivariant, D.involutive_σ]

theorem continuous_lower : ContinuousOn α {x | x.val (Fin.last n) < 0} := by
  have hc : ContinuousOn (fun x : Sphere n => ρ (α (-x)))
      {x | x.val (Fin.last n) < 0} :=
    D.continuous_ρ.comp_continuousOn (h.continuous_upper.comp
      continuous_neg.continuousOn (fun x hx => by simpa using hx))
  apply hc.congr
  intro x hx
  have hp : IsPositive (-x : Sphere n).val := isPositive_of_last_pos (by simpa using hx)
  simpa using h.antipodal_positive (-x) hp

/-- Extension across the ball by the lifted planner. -/
def extension (_h : GoodLift D n y₀ α) : Disk n → Y :=
  D.planner.splice (equator n) (α ∘ upper) (α ∘ lower) height chordTime

theorem extension_bounds_endpoints (x : Disk n) :
    r (α (upper x)) (h.extension x) ∧ r (h.extension x) (α (lower x)) := by
  by_cases hx : x ∈ equator n
  · simp only [extension, LiftedMPA.splice, ite_eq_left hx, Function.comp_apply]
    rw [← upper_eq_lower_of_equator hx]
    exact ⟨D.refl _, D.refl _⟩
  · simp only [extension, LiftedMPA.splice, ite_eq_right hx, Function.comp_apply]
    exact D.bounds _ _ _ _ (height_mem_Ioc hx) (h.vertical_order x hx) (chordTime_mem_Icc hx)

theorem extension_bounds (x : Disk n) :
    r y₀ (h.extension x) ∧ r (h.extension x) (ρ^[n + 1] y₀) := by
  exact ⟨D.trans (h.all_bounds (upper x)).1 (h.extension_bounds_endpoints x).1,
    D.trans (h.extension_bounds_endpoints x).2 (h.all_bounds (lower x)).2⟩

theorem continuousOn_extension : ContinuousOn h.extension (equator n)ᶜ := by
  apply D.planner.continuousOn_splice
  · exact h.continuous_upper.comp TopComb.MotionPlanning.continuous_upper.continuousOn (fun x hx => by
      simpa [upper] using (height_mem_Ioc hx).1)
  · exact h.continuous_lower.comp TopComb.MotionPlanning.continuous_lower.continuousOn (fun x hx => by
      simpa [lower] using (height_mem_Ioc hx).1)
  · exact continuous_height.continuousOn
  · exact continuousOn_chordTime
  · exact fun x hx => ⟨height_mem_Ioc hx, h.vertical_order x hx, chordTime_mem_Icc hx⟩

theorem continuous_projected_extension : Continuous (φ ∘ h.extension) := by
  apply D.planner.continuous_projected_splice (equator n) (isClosed_equator n)
      (α ∘ upper) (α ∘ lower) height chordTime D.continuous_φ
  · exact h.continuous_upper.comp TopComb.MotionPlanning.continuous_upper.continuousOn (fun x hx => by
      simpa [upper] using (height_mem_Ioc hx).1)
  · exact h.continuous_lower.comp TopComb.MotionPlanning.continuous_lower.continuousOn (fun x hx => by
      simpa [lower] using (height_mem_Ioc hx).1)
  · exact h.continuous_projected.comp TopComb.MotionPlanning.continuous_upper
  · exact h.continuous_projected.comp TopComb.MotionPlanning.continuous_lower
  · intro x hx
    simp only [Function.comp_apply, upper_eq_lower_of_equator hx]
  · exact continuous_height
  · exact fun _ hx => hx
  · exact continuousOn_chordTime
  · exact fun x hx => ⟨height_mem_Ioc hx, h.vertical_order x hx, chordTime_mem_Icc hx⟩

/-- The ball extension retains the lift itself on the boundary, including the
possibly discontinuous equatorial values. -/
theorem extension_toDisk (x : Sphere n) : h.extension (toDisk x) = α x := by
  by_cases hx : toDisk x ∈ equator n
  · simp only [extension, LiftedMPA.splice, ite_eq_left hx, Function.comp_apply,
      upper_toDisk_of_equator hx]
  · have hne : x.val (Fin.last n) ≠ 0 := by simpa only [toDisk_mem_equator_iff] using hx
    simp only [extension, LiftedMPA.splice, ite_eq_right hx, Function.comp_apply]
    rcases hne.lt_or_gt with hneg | hpos
    · rw [chordTime_toDisk_of_last_neg hneg,
        D.planner.finish _ _ _ (height_mem_Ioc hx) (h.vertical_order _ hx),
        lower_toDisk_of_last_nonpos hneg.le]
    · rw [chordTime_toDisk_of_last_pos hpos,
        D.planner.start _ _ _ (height_mem_Ioc hx) (h.vertical_order _ hx),
        upper_toDisk_of_last_nonneg hpos.le]

/-- Order comparison across the antipodal map in the interior of the ball. -/
theorem extension_antipodal_le {x : Disk n} (hx : x ∉ equator n) :
    r (h.extension x) (ρ (h.extension (-x))) := by
  have hnx : -x ∉ equator n := by simpa using hx
  have he : α (lower x) = ρ (α (upper (-x))) := by
    have hh := h.antipodal_positive (upper (-x)) (upper_positive hnx)
    simpa only [upper_neg, neg_neg] using hh
  exact D.trans (h.extension_bounds_endpoints x).2
    (he ▸ D.mono (h.extension_bounds_endpoints (-x)).1)

end GoodLift

end TopComb.MotionPlanning

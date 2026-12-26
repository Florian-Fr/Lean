module

public import TauCeti.Topology.MetricSpace.Length
public import TopComb.MetricCoverings.ArcwiseIsometries
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The systole

The **systole** of a metric space `X` is the infimum of the lengths of the noncontractible loops of
`X`. Its base points are arbitrary, and the length of a loop is its total variation, so that loops
of infinite length do not matter.

* `systole`, `le_systole_iff`.
* `systole_le_edist`: for a covering of `Y` by a length space `X` that preserves the lengths of
  curves, two different points of `X` over the same point of `Y` have distance at least the systole
  of `Y`.
-/

@[expose] public section

open Set TauCeti TopComb.MetricCoverings
open scoped ENNReal unitInterval

namespace TopComb.SystolicGeometry

/-- The **systole** of a metric space: the infimum of the lengths of its noncontractible loops. -/
noncomputable def systole (X : Type*) [PseudoEMetricSpace X] : ℝ≥0∞ :=
  ⨅ (x : X) (γ : Path x x) (_ : ¬ γ.Homotopic (Path.refl x)), eVariationOn γ univ

/-- A number is at most the systole if and only if it is at most the length of every noncontractible
loop. -/
theorem le_systole_iff {X : Type*} [PseudoEMetricSpace X] {c : ℝ≥0∞} :
    c ≤ systole X ↔ ∀ (x : X) (γ : Path x x), ¬ γ.Homotopic (Path.refl x) →
      c ≤ eVariationOn γ univ := by
  simp only [systole, le_iInf_iff]

/-- The projection of a path between different points of a fibre of a covering is a noncontractible
loop. -/
theorem not_homotopic_refl_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsCoveringMap f) {x x' : X} (γ : Path x x') (hx : f x = f x') (hne : x ≠ x') :
    ¬ ((γ.map hf.continuous).cast rfl hx).Homotopic (Path.refl (f x)) := by
  intro h
  have h₀ : ((γ.map hf.continuous).cast rfl hx).toContinuousMap 0 = f x := by simp
  have h₁ : (Path.refl (f x)).toContinuousMap 0 = f x := by simp
  have key := hf.liftPath_apply_one_eq_of_homotopicRel h x h₀ h₁
  have e1 : γ.toContinuousMap = hf.liftPath _ x h₀ :=
    (hf.eq_liftPath_iff' _).2 ⟨by ext t; simp, by simp⟩
  have e2 : ContinuousMap.const I x = hf.liftPath _ x h₁ :=
    (hf.eq_liftPath_iff' _).2 ⟨by ext t; simp, by simp⟩
  rw [← e1, ← e2] at key
  exact hne (by simpa using key.symm)

/-- In a covering of `Y` by a length space that preserves the lengths of curves, the distance of two
different points of a fibre is at least the systole of `Y`. -/
theorem systole_le_edist {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [IsLengthSpace X] {f : X → Y} (hf : IsCoveringMap f) (hf' : IsArcwiseIsometry f) {x x' : X}
    (hx : f x = f x') (hne : x ≠ x') : systole Y ≤ edist x x' := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨g, hg, hlt⟩ := IsLengthSpace.exists_eVariationOn_lt hc
  let γ : Path x x' :=
    { toFun := fun t ↦ g t
      continuous_toFun := hg.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2
      source' := hg.source
      target' := hg.target }
  refine lt_of_le_of_lt (le_systole_iff.1 le_rfl _ _ (not_homotopic_refl_map hf γ hx hne)) ?_
  refine lt_of_eq_of_lt ?_ hlt
  rw [← hf' g 0 1 hg.continuousOn]
  have := eVariationOn.comp_eq_of_monotoneOn (f ∘ g) (t := (univ : Set I)) ((↑) : I → ℝ)
    fun _ _ _ _ h ↦ h
  rw [image_univ, Subtype.range_coe] at this
  exact this

end TopComb.SystolicGeometry

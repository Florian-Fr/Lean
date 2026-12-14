module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# "Bounded times vanishing is continuous"

The maps `G` of Prop. 8.2, `h` of Prop. 7.1 and `f` of App. B have the shape
`x ↦ φ x • g x` where `φ ≥ 0` is continuous, `g` is only defined (and bounded) where `φ > 0`,
and the value is `0` where `φ = 0`. `continuousOn_ite_pos_smul` shows all of them are
continuous.
-/

noncomputable section

open Filter Topology

namespace TopComb

/-- If `φ ≥ 0` is continuous on `X`, and `g` is continuous and bounded by `C` on
`X ∩ {φ > 0}`, then `x ↦ if 0 < φ x then φ x • g x else 0` is continuous on `X`. -/
theorem continuousOn_ite_pos_smul {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : Set E} {φ : E → ℝ} {g : E → F} {C : ℝ}
    (hφ : ContinuousOn φ X) (hφ0 : ∀ x ∈ X, 0 ≤ φ x)
    (hg : ContinuousOn g {x | x ∈ X ∧ 0 < φ x}) (hC : ∀ x ∈ X, 0 < φ x → ‖g x‖ ≤ C) :
    ContinuousOn (fun x => if 0 < φ x then φ x • g x else 0) X := by
  intro x hx
  by_cases hpos : 0 < φ x
  · have hev : ∀ᶠ y in 𝓝[X] x, 0 < φ y := (hφ x hx).eventually (lt_mem_nhds hpos)
    have hmem : {y | y ∈ X ∧ 0 < φ y} ∈ 𝓝[X] x :=
      Filter.inter_mem self_mem_nhdsWithin hev
    have hgx : ContinuousWithinAt g X x := (hg x ⟨hx, hpos⟩).mono_of_mem_nhdsWithin hmem
    have hcont : ContinuousWithinAt (fun y => φ y • g y) X x := (hφ x hx).smul hgx
    exact hcont.congr_of_eventuallyEq (hev.mono fun y hy => ite_eq_left hy) (ite_eq_left hpos)
  · have hx0 : φ x = 0 := le_antisymm (not_lt.mp hpos) (hφ0 x hx)
    rw [ContinuousWithinAt, ite_eq_right hpos]
    have hlim : Tendsto (fun y => |C| * φ y) (𝓝[X] x) (𝓝 0) := by
      have h := (hφ x hx).const_mul |C|
      rw [ContinuousWithinAt, hx0, mul_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    split_ifs with h
    · rw [norm_smul, Real.norm_of_nonneg h.le, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC y hy h).trans (le_abs_self C)) h.le
    · simpa using mul_nonneg (abs_nonneg C) (hφ0 y hy)

/-- A variant with `g` defined by division: `x ↦ φ x • g x` where `g` is only meaningful where
`φ > 0`, packaged for a bound on a compact set. -/
theorem norm_le_of_isCompact_continuousOn {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {g : E → F} (hg : ContinuousOn g K) :
    ∃ C, ∀ x ∈ K, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (continuous_norm.comp_continuousOn hg)).bddAbove
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

end TopComb

end

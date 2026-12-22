module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# Invariant step sizes for transport over an interval

Given a continuous action of a compact group on a space `Y`, take the minimum of a positive
continuous function on each orbit to obtain an invariant minorant. In particular, transport
defined near the diagonal in `Y × I × I` admits a positive continuous step size constant on
orbits (tom Dieck, *Transformation Groups*, Chapter I, §8).
-/

@[expose] public section

open Set unitInterval

namespace TopComb

variable {Γ Y : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [TopologicalSpace Y]

/-- A positive continuous function admits a positive continuous invariant minorant. -/
theorem exists_invariant_minorant [MulAction Γ Y] [ContinuousSMul Γ Y]
    (δ : C(Y, ℝ)) (hδ : ∀ y, 0 < δ y) :
    ∃ ρ : C(Y, ℝ), (∀ y, 0 < ρ y) ∧ (∀ (γ : Γ) y, ρ (γ • y) = ρ y) ∧ ∀ y, ρ y ≤ δ y := by
  let f (y : Y) (g : Γ) := δ (g • y)
  have hf : Continuous ↿f := δ.continuous.comp (continuous_snd.smul continuous_fst)
  let ρ : C(Y, ℝ) := ⟨_, isCompact_univ.continuous_sInf (f := f) hf⟩
  have hmin (y : Y) : ∃ g : Γ, ρ y = f y g ∧ ∀ h : Γ, f y g ≤ f y h := by
    obtain ⟨g, -, hg, hle⟩ := isCompact_univ.exists_sInf_image_eq_and_le
      univ_nonempty (f := f y) (show Continuous (f y) from hf.comp (.prodMk_right y)).continuousOn
    exact ⟨g, hg, fun h => hle h (mem_univ _)⟩
  refine ⟨ρ, fun y => ?_, fun γ y => ?_, fun y => ?_⟩
  · obtain ⟨g, hg, -⟩ := hmin y
    exact hg.symm ▸ hδ (g • y)
  · obtain ⟨g, hg, hgle⟩ := hmin (γ • y)
    obtain ⟨h, hh, hhle⟩ := hmin y
    rw [hg, hh]
    exact le_antisymm (by simpa only [f, mul_smul, inv_smul_smul] using hgle (h * γ⁻¹))
      (by simpa only [f, mul_smul] using hhle (g * γ))
  · obtain ⟨g, hg, hle⟩ := hmin y
    rw [hg]
    simpa only [f, one_smul] using hle 1

/-- A continuous invariant mesh subordinate to any open neighbourhood of the diagonal. The
ordinary mesh comes from the tube lemma and a partition of unity. Passing to orbit minima
preserves the bound, even when the given neighbourhood is not invariant. -/
theorem exists_invariant_mesh [T2Space Y] [ParacompactSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
    (U : Set (Y × I × I)) (ho : IsOpen U) (hd : ∀ y t, (y, t, t) ∈ U) :
    ∃ ρ : C(Y, ℝ), (∀ y, 0 < ρ y) ∧ (∀ (γ : Γ) y, ρ (γ • y) = ρ y) ∧
      ∀ y s t, dist s t ≤ ρ y → (y, s, t) ∈ U := by
  obtain ⟨δ, hpos, hδ⟩ := ho.exists_continuous_pos_forall_dist_le hd
  obtain ⟨ρ, hρ, hi, hle⟩ := exists_invariant_minorant (Γ := Γ) δ fun y => (hpos y).1
  exact ⟨ρ, hρ, hi, fun y s t hst => hδ y s t (hst.trans (hle y))⟩

end TopComb

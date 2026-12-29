module

public import TopComb.CapCovering.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Module

/-! # Farthest cells in the open ball, equations (3) and (4) of arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering

open Finset
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type}

/-- If only `±w` can be farthest inside the unit ball, a translate with
`y+w` and `y-w` in that ball stays inside it. -/
theorem farthest [Fintype I] [Nonempty I] (W : I → E) (w : E)
    (h0 : ∀ i, ‖W i‖ < 1)
    (h : ∀ (y : E) i, ‖y + W i‖ < 1 → (∀ j, ‖y + W j‖ ≤ ‖y + W i‖) →
      W i = w ∨ W i = -w)
    (z : E) (hz : ‖z‖ < 1) (hz' : ‖w‖^2 ≤ ⟪z,w⟫) :
    ∀ i, ‖z - w + W i‖ ≤ ‖z‖ := by
  classical
  let y := z - w
  have hplus : y + w = z := sub_add_cancel _ _
  have hminus : ‖y + -w‖ ≤ ‖z‖ := by
    rw [← sub_eq_add_neg, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
    unfold y
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  let f (i : I) (a : ℝ) := ‖a • y + W i‖
  let g := univ.sup' univ_nonempty f
  have gc : Continuous g :=
    Continuous.finset_sup' univ_nonempty fun i _ =>
      ((continuous_id.smul continuous_const).add continuous_const).norm
  have gm (a : ℝ) : ∃ i, g a = f i a ∧ ∀ j, f j a ≤ g a := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => f i a)
    exact ⟨i, by rwa [show g a = _ from Finset.sup'_apply univ_nonempty f a],
      fun j => (le_sup' f (mem_univ j)) a⟩
  have hb (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hga : g a < 1) :
      g a ≤ max ‖w‖ ‖z‖ := by
    obtain ⟨i, hi, hm⟩ := gm a
    have hv := h (a • y) i (hi.symm.trans_lt hga) fun j => (hm j).trans_eq hi
    rw [hi]
    change ‖a • y + W i‖ ≤ _
    rw [show a • y + W i = a • (y + W i) + (1-a) • W i by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.1,Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
    have ht : ‖y + W i‖ ≤ ‖z‖ ∧ ‖W i‖ = ‖w‖ := by
      rcases hv with h₁|h₁
      · simp [h₁,hplus]
      · exact ⟨by rw [h₁]; exact hminus, by simp [h₁]⟩
    rw [ht.2]
    nlinarith [mul_le_mul_of_nonneg_left (ht.1.trans (le_max_right ‖w‖ ‖z‖)) ha.1,
      mul_le_mul_of_nonneg_left (le_max_left ‖w‖ ‖z‖) (sub_nonneg.mpr ha.2)]
  obtain ⟨i₀,hi₀,hm₀⟩ := gm 0
  have hg₀ : g 0 < 1 := by simpa [hi₀,f] using h0 i₀
  have hw : ‖w‖ < 1 := by
    rcases h (0 • y) i₀ (hi₀.symm.trans_lt hg₀) (fun j => (hm₀ j).trans_eq hi₀) with he|he <;>
      simpa [he] using h0 i₀
  have hg : g 1 < 1 := by
    by_contra! he
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hw hz)
    obtain ⟨a,ha,heq⟩ := intermediate_value_Icc zero_le_one gc.continuousOn
      (show u ∈ Set.Icc (g 0) (g 1) from
        ⟨(hb 0 ⟨le_rfl,zero_le_one⟩ hg₀).trans hu.le,hu'.le.trans he⟩)
    exact hu.not_ge (heq ▸ hb a ha (heq ▸ hu'))
  obtain ⟨i, hi, hm⟩ := gm 1
  have hv := h ((1:ℝ) • y) i (hi.symm.trans_lt hg) fun j => (hm j).trans_eq hi
  intro j
  have hji := (hm j).trans_eq hi
  simp only [f,one_smul] at hji
  rcases hv with he|he
  · rwa [he,hplus] at hji
  · rw [he] at hji
    exact hji.trans hminus

end TopComb.CapCovering

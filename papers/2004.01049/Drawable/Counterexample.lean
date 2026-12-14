module

public import Drawable.Defs
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Linarith

/-! # A measurable checkerboard without monochromatic unit disks

The checkerboard of side length one half supplies the example in the proof of Theorem 1.3
of arXiv:2004.01049, Section 2.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory

namespace Drawable

/-- The checkerboard of side length one half used in Section 2 of arXiv:2004.01049. -/
def fineCheckerboard : Set P := {x | Even (⌊2 * x 0⌋ + ⌊2 * x 1⌋ : ℤ)}

/-- The fine checkerboard in Section 2 of arXiv:2004.01049 is Borel measurable. -/
theorem measurableSet_fineCheckerboard : MeasurableSet fineCheckerboard := by
  have h0 : Measurable (fun x : P => 2 * x 0) :=
    measurable_const.mul (PiLp.continuous_apply 2 _ 0).measurable
  have h1 : Measurable (fun x : P => 2 * x 1) :=
    measurable_const.mul (PiLp.continuous_apply 2 _ 1).measurable
  exact (h0.floor.add h1.floor) (Set.to_countable {n : ℤ | Even n}).measurableSet

private theorem fineCheckerboard_shift (c : P) :
    c + pt (1 / 2) 0 ∈ fineCheckerboard ↔ c ∉ fineCheckerboard := by
  change Even (⌊2 * (c 0 + 1 / 2)⌋ + ⌊2 * (c 1 + 0)⌋ : ℤ) ↔
    ¬Even (⌊2 * c 0⌋ + ⌊2 * c 1⌋ : ℤ)
  have heq : 2 * (c 0 + 1 / 2) = 2 * c 0 + 1 := by ring
  rw [heq, add_zero, Int.floor_add_one, add_right_comm, Int.even_add_one]

private theorem shift_mem_closedBall (c : P) : c + pt (1 / 2) 0 ∈ closedBall c 1 := by
  have hs := EuclideanSpace.real_norm_sq_eq (pt (1 / 2) 0)
  norm_num [Fin.sum_univ_two, pt_zero, pt_one] at hs
  have hn := norm_nonneg (pt (1 / 2) 0)
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  nlinarith

private theorem stageLe_monochromatic_disk (w : ℕ → Set P) (n : ℕ) :
    ∃ c : P, closedBall c 1 ⊆ stageLe w n ∨ closedBall c 1 ⊆ (stageLe w n)ᶜ := by
  induction n with
  | zero => exact ⟨0, Or.inr (by simp)⟩
  | succ n ih =>
    by_cases hw : (w n).Nonempty
    · obtain ⟨c, hc⟩ := hw
      refine ⟨c, ?_⟩
      by_cases he : Even n
      · left
        intro x hx
        simp only [stageLe, stageWith, he, ↓reduceIte, mem_union]
        exact Or.inr (mem_Nle.2 ⟨c, hc, hx⟩)
      · right
        intro x hx
        simp only [stageLe, stageWith, he, ↓reduceIte, mem_compl_iff]
        exact fun h => h.2 (mem_Nle.2 ⟨c, hc, hx⟩)
    · have hw' : w n = ∅ := not_nonempty_iff_eq_empty.mp hw
      simpa [stageLe, stageWith, hw'] using ih

/-- The final nonempty stroke leaves a monochromatic unit disk, as observed in Section 2
of arXiv:2004.01049. The empty drawing also has a monochromatic unit disk. -/
theorem DrawableLe.monochromatic_disk {A : Set P} (hA : DrawableLe A) :
    ∃ c : P, closedBall c 1 ⊆ A ∨ closedBall c 1 ⊆ Aᶜ := by
  obtain ⟨n, _, w, rfl⟩ := hA
  exact stageLe_monochromatic_disk w n

/-- The fine checkerboard in Section 2 of arXiv:2004.01049 is not closed-disk drawable. -/
theorem not_drawableLe_fineCheckerboard : ¬DrawableLe fineCheckerboard := by
  intro h
  obtain ⟨c, hc | hc⟩ := h.monochromatic_disk
  · exact (fineCheckerboard_shift c).1 (hc (shift_mem_closedBall c))
      (hc (mem_closedBall_self (by norm_num)))
  · exact hc (shift_mem_closedBall c)
      ((fineCheckerboard_shift c).2 (hc (mem_closedBall_self (by norm_num))))

end Drawable

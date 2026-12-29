module

public import TopComb.AlgebraicHelly.Basic
import Mathlib.Analysis.Convex.Between

/-! # Critical families on a line -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}
open Module
variable [FiniteDimensional ℝ E]

theorem low_dim (hd : finrank ℝ E ≤ 1) :
    Bound (Hit S) (max 1 (2 * finrank ℝ E)) := by
  rw [bound_iff]
  intro J U s hc hs
  have gone (i : s) : Hit S (cut U (s.erase i.val)) := hs.2 _ (erase_ssubset i.property)
  unfold Hit at gone
  choose x hx using gone
  have avoid (i : s) : x i ∉ U i := by
    intro hi
    refine hs.1 ⟨_,(hx i).1,fun j hj => ?_⟩
    by_cases h : j = i.val
    · exact h.symm ▸ hi
    exact (hx i).2 j (mem_erase.mpr ⟨h,hj⟩)
  have mem (i j : s) (h : i ≠ j) : x i ∈ U j :=
    (hx i).2 _ (mem_erase.mpr ⟨fun he => h (Subtype.ext he.symm),j.property⟩)
  by_cases hz : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.mp hz
    refine le_trans ?_ (le_max_left ..)
    rw [card_le_one]
    intro i hi j hj
    by_contra hn
    have h := mem ⟨i,hi⟩ ⟨j,hj⟩ fun e => hn (congrArg Subtype.val e)
    exact avoid ⟨j,hj⟩ (Subsingleton.elim (x ⟨i,hi⟩) (x ⟨j,hj⟩) ▸ h)
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := two_lt_card.mp (show 2 < #s by omega)
  let i : s := ⟨a,ha⟩
  let j : s := ⟨b,hb⟩
  let l : s := ⟨c,hc'⟩
  have he : Collinear ℝ ({x i,x j,x l} : Set E) :=
    collinear_iff_finrank_le_one.mpr ((Submodule.finrank_le _).trans hd)
  have h₁ : i ≠ j := fun e => hab (congrArg Subtype.val e)
  have h₂ : i ≠ l := fun e => hac (congrArg Subtype.val e)
  have h₃ : j ≠ l := fun e => hbc (congrArg Subtype.val e)
  have hn (i j l : s) (h : i ≠ j) (h' : j ≠ l) (hw : Wbtw ℝ (x i) (x j) (x l)) :=
    avoid j ((hc _ j.property).segment_subset (mem i j h) (mem l j h'.symm) hw.mem_segment)
  rcases he.wbtw_or_wbtw_or_wbtw with e|e|e
  · exact hn i j l h₁ h₃ e
  · exact hn j l i h₃ h₂.symm e
  · exact hn l i j h₂.symm h₁ e

/-- Lemma 3.1 of arXiv:1508.02380, in the upper-bound form in the introduction. -/
theorem line (S : Set ℝ) : Bound (Hit S) 2 := by
  have he : max 1 (2 * finrank ℝ ℝ) = 2 := by simp
  rw [← he]
  intro J U
  exact low_dim (E := ℝ) (S := S) (by simp) U

end TopComb.AlgebraicHelly

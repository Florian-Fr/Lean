module

public import TopComb.PuzzleStability.Board
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Fintype.Option

/-!
# A continuous separation scale

The scale is the minimum of one and the pairwise separations.
The empty and singleton configurations have scale one.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- Pair separations, with a unit value on the diagonal and at the extra index. -/
def sample (q : Option (Fin n × Fin n)) (x : Points n) : ℝ :=
  match q with
  | none => 1
  | some (i,j) => if i = j then 1 else gap (x.val i) (x.val j)

theorem sample_continuous (q : Option (Fin n × Fin n)) :
    Continuous (sample q) := by
  rcases q with _ | ⟨i,j⟩
  · exact continuous_const
  change Continuous (fun x => sample (some (i,j)) x)
  by_cases he : i = j
  · simp only [sample,he,↓reduceIte]
    exact continuous_const
  simp only [sample,he,ite_false,gap]
  have h (k : Fin n) : Continuous (fun x : Points n => x.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  simp only [abs_eq_max_neg]
  exact (((h i).fst.sub (h j).fst).max ((h i).fst.sub (h j).fst).neg).max
    (((h i).snd.sub (h j).snd).max ((h i).snd.sub (h j).snd).neg)

/-- The smaller of one and the minimum pair separation. -/
def radius (x : Points n) := Finset.univ.inf' Finset.univ_nonempty (sample · x)

theorem radius_continuous : Continuous (radius (n := n)) :=
  Continuous.finset_inf'_apply (f := sample) Finset.univ_nonempty
    fun q _ => sample_continuous q

theorem radius_pos (x : Points n) : 0 < radius x := by
  rw [radius,Finset.lt_inf'_iff]
  rintro (_ | ⟨i,j⟩) _
  · exact zero_lt_one
  by_cases he : i = j
  · simp [sample,he]
  simpa [sample,he] using gap_pos (x.property.ne he)

theorem radius_le (x : Points n) : radius x ≤ 1 :=
  Finset.inf'_le (f := (sample · x)) (Finset.mem_univ none)

theorem radius_gap (x : Points n) {i j : Fin n} (h : i ≠ j) :
    radius x ≤ gap (x.val i) (x.val j) := by
  have hl : radius x ≤ sample (some (i,j)) x :=
    Finset.inf'_le (f := (sample · x)) (Finset.mem_univ _)
  simpa [sample,h] using hl

end TopComb.PuzzleStability

module

public import TopComb.GridVacancy.Orbits
public import TopComb.GridWire.Main
public import TopComb.SquareSnap.Symmetry
public import TopComb.Vacancy.Compact

/-!
# Grid separators and barycentric supports

An integral site lies in the carrier of a wire point exactly when the
coefficient of that site is positive. Overlapping carriers have a
common integral site.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

open TopComb.SquareBraids TopComb.GridWire TopComb.SquareSnap

variable {p q n : ℕ}

theorem axis {w : ℕ} {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ w) (hy : 0 ≤ y ∧ y ≤ w)
    (ha : ¬ GridSep x y) (hb : ¬ GridSep y x) :
    ∃ i : Fin (w+1), 0 < tent i.val x ∧ 0 < tent i.val y := by
  let i := max ⌊x⌋₊ ⌊y⌋₊
  have hi : i ≤ w := max_le (Nat.floor_le_of_le hx.2) (Nat.floor_le_of_le hy.2)
  have hf : x < i + (1:ℝ) := (Nat.lt_floor_add_one x).trans_le
    (by gcongr; exact le_max_left _ _)
  have hg : y < i + (1:ℝ) := (Nat.lt_floor_add_one y).trans_le
    (by gcongr; exact le_max_right _ _)
  rw [sep_iff hy.1,Nat.cast_lt] at ha
  rw [sep_iff hx.1,Nat.cast_lt] at hb
  have hu : (i:ℝ) < x + 1 := lt_of_le_of_lt
    (Nat.cast_le.mpr (max_le (Nat.floor_le_ceil x) (le_of_not_gt ha))) (Nat.ceil_lt_add_one hx.1)
  have hv : (i:ℝ) < y + 1 := lt_of_le_of_lt
    (Nat.cast_le.mpr (max_le (le_of_not_gt hb) (Nat.floor_le_ceil y))) (Nat.ceil_lt_add_one hy.1)
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,?_,?_⟩
  · exact lt_max_of_lt_right (sub_pos.mpr (abs_lt.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩))
  · exact lt_max_of_lt_right (sub_pos.mpr (abs_lt.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩))

theorem nearby {v : Site p q} {x : Pt} (h : weight v x ≠ 0) : Vacancy.Near x v := by
  have ha {i : ℕ} {t : ℝ} (ht : tent i t ≠ 0) :
      (i:ℝ)-1 < t ∧ t < i+1 := by
    have hu : 0 < 1 - |t - i| := lt_of_not_ge fun e => ht (max_eq_left e)
    have he := abs_lt.mp (show |t - i| < 1 by linarith)
    constructor <;> linarith
  exact ⟨ha (mul_ne_zero_iff.mp h).1,ha (mul_ne_zero_iff.mp h).2⟩

theorem apart (x y : (grid p q).Realization)
    (h : ∀ v, x.val v = 0 ∨ y.val v = 0) :
    let a := draw x.val
    let b := draw y.val
    GridSep a.1 b.1 ∨ GridSep b.1 a.1 ∨ GridSep a.2 b.2 ∨ GridSep b.2 a.2 := by
  intro a b
  by_contra! hn
  have hx := (range_draw x).1
  have hy := (range_draw y).1
  obtain ⟨i,hi,hj⟩ := axis hx.1 hy.1 hn.1 hn.2.1
  obtain ⟨j,hu,hv⟩ := axis hx.2 hy.2 hn.2.2.1 hn.2.2.2
  specialize h (toLex (i,j))
  rw [← weight_draw,← weight_draw] at h
  exact h.elim (mul_pos hi hu).ne' (mul_pos hj hv).ne'

end TopComb.GridVacancy

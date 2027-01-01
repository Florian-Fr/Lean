module

public import TopComb.SquareSnap.Separation

/-!
# Flattening near integral coordinates

A strip of width d at each end of every unit interval is mapped
to the corresponding endpoint. The remaining interval is expanded
linearly. When d vanishes the map fixes the board.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.SquareFix

/-- Sum the clipped affine coordinates of the successive unit segments. -/
def flat (w : ℕ) (d x : ℝ) : ℝ :=
  ∑ i ∈ range w, min 1 (max 0 ((x-i-d)/(1-2*d)))

variable {w i : ℕ} {d x y : ℝ}

theorem flat_origin (w : ℕ) (hx : 0 ≤ x) : flat w 0 x = min (w:ℝ) x := by
  induction w with
  | zero => simp [flat,hx]
  | succ w ih =>
    rw [flat,sum_range_succ,← flat,ih,Nat.cast_succ]
    simp only [mul_zero,sub_zero,div_one]
    rcases le_total x (w : ℝ) with h|h
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one,
        add_zero,min_eq_right (by linarith : x ≤ (w:ℝ)+1)]
    rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    rcases le_total x ((w : ℝ)+1) with h₁|h₁
    · rw [min_eq_right (by linarith : x-w ≤ 1),min_eq_right h₁]
      linarith
    rw [min_eq_left (by linarith : 1 ≤ x-w),min_eq_left h₁]

theorem flat_zero (hx : 0 ≤ x) (hx' : x ≤ w) : flat w 0 x = x :=
  (flat_origin w hx).trans (min_eq_right hx')

theorem flat_bounds (w : ℕ) (d x : ℝ) : 0 ≤ flat w d x ∧ flat w d x ≤ w := by
  refine ⟨sum_nonneg fun _ _ => le_min zero_le_one (le_max_left _ _),?_⟩
  have h : flat w d x ≤ ∑ _ ∈ range w, (1:ℝ) :=
    sum_le_sum (fun _ _ => min_le_left _ _)
  simpa using h

theorem flat_mono (w : ℕ) (hd' : d ≤ 1/4) (h : x ≤ y) :
    flat w d x ≤ flat w d y := by
  refine sum_le_sum (fun i _ => min_le_min le_rfl (max_le_max le_rfl ?_))
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem flat_left (hd' : d ≤ 1/4) (hx : x ≤ i + d) :
    min 1 (max 0 ((x-i-d)/(1-2*d))) = 0 := by
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith : x-i-d ≤ 0)
    (by linarith : 0 ≤ 1-2*d)),min_eq_right zero_le_one]

theorem flat_right (hd' : d ≤ 1/4) (hy : (i:ℝ)+1 ≤ y+d) :
    min 1 (max 0 ((y-i-d)/(1-2*d))) = 1 := by
  exact min_eq_left (((one_le_div (by linarith : 0 < 1-2*d)).mpr
    (by linarith : 1-2*d ≤ y-i-d)).trans (le_max_right _ _))

theorem flat_translate (hd : 0 ≤ d) (hd' : d ≤ 1/4) (hx : 0 ≤ x) (hx' : x ≤ w) :
    flat (w+1) d (x+1) = flat (w+1) d x + 1 := by
  have hl := flat_left (i := w) hd' (hx'.trans (le_add_of_nonneg_right hd))
  have hr := flat_right (i := 0) (y := x+1) hd' (by simp; linarith)
  rw [flat,sum_range_succ',hr,flat,sum_range_succ,hl,add_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_succ,add_sub_add_right_eq_sub]

theorem flat_step (hd : 0 ≤ d) (hd' : d ≤ 1/4) (hx : 0 ≤ x) (hy : y ≤ w)
    (h : x+1 ≤ y) : flat w d x + 1 ≤ flat w d y := by
  cases w with
  | zero => simp only [Nat.cast_zero] at hy; linarith
  | succ w =>
    rw [Nat.cast_succ] at hy
    rw [← flat_translate hd hd' hx (by linarith : x ≤ w)]
    exact flat_mono _ hd' h

theorem flat_gap (_hd : 0 ≤ d) (hd' : d ≤ 1/4) (hi : i < w)
    (hx : x ≤ i+d) (hy : (i:ℝ)+1 ≤ y+d) :
    flat w d x ≤ i ∧ (i:ℝ)+1 ≤ flat w d y := by
  constructor
  · have he : flat i d x = flat w d x := by
      refine sum_subset (range_mono hi.le) (fun j _ hj => ?_)
      have h : (i:ℝ) ≤ j := by exact_mod_cast le_of_not_gt (mt mem_range.mpr hj)
      exact flat_left hd' (hx.trans (add_le_add_left h _))
    rw [← he]
    exact (flat_bounds _ _ _).2
  have he : flat (i+1) d y = ∑ _ ∈ range (i+1), (1:ℝ) := by
    refine sum_congr rfl (fun j hj => ?_)
    have hu : (j:ℝ) ≤ i := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    exact flat_right hd' (by linarith)
  have hs : flat (i+1) d y ≤ flat w d y :=
    sum_le_sum_of_subset_of_nonneg (range_mono (show i+1 ≤ w from hi))
      (fun _ _ _ => le_min zero_le_one (le_max_left _ _))
  rw [he] at hs
  simpa using hs

theorem flat_continuous {X : Type} [TopologicalSpace X] (w : ℕ)
    {d x : X → ℝ} (hd : Continuous d) (hx : Continuous x) (h : ∀ a, d a ≤ 1/4) :
    Continuous (fun a => flat w (d a) (x a)) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.min (continuous_const.max (((hx.sub continuous_const).sub hd).div
    (continuous_const.sub (continuous_const.mul hd)) (fun a => by
      dsimp
      linarith [h a])))

end TopComb.SquareFix

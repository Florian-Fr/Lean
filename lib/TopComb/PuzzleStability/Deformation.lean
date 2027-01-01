module

public import TopComb.PuzzleStability.Interpolation

/-!
# Deformation into a board with at least n rows and columns

Proposition 2.1 of González, Kahle and Wawrykow. The continuous
ranking map gives a homotopy inverse to the inclusion.
-/

@[expose] public section

noncomputable section

open Finset Set unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

theorem motion_continuous : Continuous (fun x : I × Points n => motion x.1 x.2) := by
  have he (j : Fin n) : Continuous (fun x : I × Points n => x.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous (fun x : I × Points n => radius x.2) :=
    radius_continuous.comp continuous_snd
  have ht : Continuous (fun x : I × Points n => (x.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h (z : I × Points n → Fin n → ℝ) (hz : ∀ i, Continuous (fun x => z x i)) (i : Fin n) :
      Continuous (fun x => mix x.1 (radius x.2) (z x) i) := by
    refine ((continuous_const.sub ht).mul (continuous_const.sub ?_)).add (ht.mul (hz i))
    refine continuous_finsetSum _ fun j _ =>
      continuous_const.min (continuous_const.max ?_)
    exact ((hz j).sub (hz i)).div hr (fun p => (radius_pos p.2).ne')
  exact continuous_pi fun i =>
    (h _ (fun j => (he j).fst) i).prodMk (h _ (fun j => (he j).snd) i)

variable (hw : n ≤ w) (hh : n ≤ h)

include hw hh in
theorem motion_zero (p : Points n) : Fits w h (motion 0 p) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · simp only [motion,mix_zero]
    exact ⟨axis_inside hw _ _ i,axis_inside hh _ _ i⟩
  have hpos := radius_pos p
  have ha (x : Fin n → ℝ) (h : radius p ≤ |x i - x j|) :
      1 ≤ |mix 0 (radius p) x i - mix 0 (radius p) x j| := by
    rw [mix_zero,mix_zero,abs_eq_max_neg]
    rw [abs_eq_max_neg] at h
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (axis_step _ _ _ hpos h)
    rw [neg_sub] at h ⊢
    exact le_max_of_le_right (axis_step _ _ _ hpos h)
  rcases le_max_iff.mp (radius_gap p hij) with h | h
  · exact le_max_of_le_left (ha (fun j => (p.val j).1) h)
  exact le_max_of_le_right (ha (fun j => (p.val j).2) h)

include hw hh in
theorem motion_square (p : Squares n w h) (t : I) :
    Fits w h (motion t (inclusion n w h p)) := by
  refine ⟨fun i => ?_,fun i j hij => motion_gap _ _ _ _ (radius_le _) le_rfl ?_⟩
  · exact ⟨mix_inside hw t _ (fun i => (p.val i).1) i (p.property.1 i).1,
      mix_inside hh t _ (fun i => (p.val i).2) i (p.property.1 i).2⟩
  exact p.property.2 i j hij

/-- Place the points by their continuous ranks on both axes. -/
def pack (hw : n ≤ w) (hh : n ≤ h) : C(Points n, Squares n w h) where
  toFun p := ⟨_,motion_zero hw hh p⟩
  continuous_toFun :=
    (motion_continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

/-- Proposition 2.1, with the given inclusion as forward map. -/
def boardEquiv (hw : n ≤ w) (hh : n ≤ h) : Squares n w h ≃ₕ Points n where
  toFun := inclusion n w h
  invFun := pack hw hh
  left_inv := ⟨{
    toFun := fun ⟨t,p⟩ => ⟨_,motion_square hw hh p t⟩
    continuous_toFun := (motion_continuous.comp
      (continuous_fst.prodMk ((inclusion n w h).continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun p => Subtype.ext (motion_one (inclusion n w h p)) }⟩
  right_inv := ⟨{
    toFun := fun ⟨t,p⟩ => ⟨_,motion_point t p⟩
    continuous_toFun := motion_continuous.subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun p => Subtype.ext (motion_one p) }⟩

end TopComb.PuzzleStability

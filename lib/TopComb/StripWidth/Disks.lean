module

public import TopComb.StripWidth.Vertical

/-!
# From square configurations to disk configurations

In an infinite strip the inclusion of squares into disks is a homotopy
equivalence. Stretch the horizontal axis first, then adjust the heights.
During the adjustment, a pair still within one horizontal unit was
originally so close horizontally that the vertical ramps separate it.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap TopComb.PuzzleStability unitInterval Set

namespace TopComb.StripWidth

variable {n h : ℕ} {u v : Pt}

/-- Disjoint interiors of disks of diameter one, in Cartesian coordinates. -/
def Round (u v : Pt) := 1 ≤ (u.1-v.1)^2 + (u.2-v.2)^2

/-- Unit disks in an infinite strip of height h+1. -/
def Disks (h : ℕ) (p : Layout n) :=
  (∀ i, 0 ≤ (p i).2 ∧ (p i).2 ≤ h) ∧ ∀ i j, i ≠ j → Round (p i) (p j)

theorem apart_iff : Apart u v ↔ 1 ≤ |u.1-v.1| ∨ 1 ≤ |u.2-v.2| := by
  simp only [Apart,abs_eq_max_neg,le_max_iff,neg_sub]
  constructor
  · rintro (ha|ha|ha|ha)
    · exact .inl (.inr (by linarith))
    · exact .inl (.inl (by linarith))
    · exact .inr (.inr (by linarith))
    exact .inr (.inl (by linarith))
  rintro ((ha|ha)|(ha|ha))
  · exact .inr (.inl (by linarith))
  · exact .inl (by linarith)
  · exact .inr (.inr (.inr (by linarith)))
  exact .inr (.inr (.inl (by linarith)))

theorem Apart.round (ha : Apart u v) : Round u v := by
  unfold Round
  rw [← sq_abs (u.1-v.1),← sq_abs (u.2-v.2)]
  rcases apart_iff.mp ha with hb|hb <;> nlinarith [sq_nonneg (|u.1-v.1|),sq_nonneg (|u.2-v.2|)]

theorem Round.sum (ha : Round u v) : 1 ≤ |u.1-v.1| + |u.2-v.2| := by
  unfold Round at ha
  rw [← sq_abs (u.1-v.1),← sq_abs (u.2-v.2)] at ha
  nlinarith [abs_nonneg (u.1-v.1),abs_nonneg (u.2-v.2)]

/-- The vertical return is complete at the midpoint. -/
def early (t : I) : I :=
  ⟨min 1 (2*t.val),le_min zero_le_one (by linarith [t.property.1]),min_le_left _ _⟩

/-- The horizontal stretch stays above the required scale until the midpoint. -/
def factor (h : ℕ) (t : I) := 1 + (1-t.val)*2*scale h

theorem factor_ge (h : ℕ) (t : I) : 1 ≤ factor h t := by
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (by norm_num))
      (zero_le_one.trans (scale_ge h)))

theorem factor_first (h : ℕ) {t : I} (ht : 2*t.val ≤ 1) : scale h ≤ factor h t := by
  unfold factor
  linarith [mul_le_mul_of_nonneg_right ht (zero_le_one.trans (scale_ge h))]

/-- Simultaneous motion of all disk centers, read from the packed end. -/
def shift (h : ℕ) (t : I) (u : Pt) : Pt := (factor h t*u.1,back (early t) h u.2)

theorem shift_x (h : ℕ) (t : I) (u v : Pt) :
    |(shift h t u).1 - (shift h t v).1| = factor h t * |u.1-v.1| := by
  simp only [shift,← mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans (factor_ge h t))]

theorem shift_le (h : ℕ) (t : I) (u v : Pt) :
    |u.1-v.1| ≤ |(shift h t u).1 - (shift h t v).1| := by
  rw [shift_x]
  exact le_mul_of_one_le_left (abs_nonneg _) (factor_ge h t)

theorem shift_apart (t : I) (hu : 0 ≤ u.2 ∧ u.2 ≤ h) (hv : 0 ≤ v.2 ∧ v.2 ≤ h)
    (ha : Apart u v) : Apart (shift h t u) (shift h t v) := by
  apply apart_iff.mpr
  rcases apart_iff.mp ha with he|he
  · exact .inl (he.trans (shift_le h t u v))
  refine .inr (back_abs _ hv hu le_rfl ?_ he)
  linarith [mul_le_mul_of_nonneg_left he (zero_le_one.trans (scale_ge h))]

theorem short_horizontal (ha : Round u v) {t : I} (ht : 2*t.val ≤ 1)
    (hx : |(shift h t u).1 - (shift h t v).1| < 1) :
    scale h - 1 ≤ scale h * |u.2-v.2| := by
  rw [shift_x] at hx
  linarith [mul_le_mul_of_nonneg_right (factor_first h ht) (abs_nonneg (u.1-v.1)),
    mul_le_mul_of_nonneg_left ha.sum (zero_le_one.trans (scale_ge h))]

theorem shift_initial (hu : 0 ≤ u.2 ∧ u.2 ≤ h) (hv : 0 ≤ v.2 ∧ v.2 ≤ h)
    (ha : Round u v) : Apart (shift h 0 u) (shift h 0 v) := by
  apply apart_iff.mpr
  rcases le_or_gt 1 |(shift h 0 u).1 - (shift h 0 v).1| with hx|hx
  · exact .inl hx
  have he := short_horizontal ha (by simp) hx
  right
  simp [shift,back,blend,early]
  rcases le_total v.2 u.2 with hy|hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)] at he
    exact le_trans (by linarith [liftY_step hv.1 hu.2 he]) (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hy)] at he
  rw [abs_sub_comm]
  exact le_trans (by linarith [liftY_step hu.1 hv.2 he]) (le_abs_self _)

theorem shift_round (t : I) (hu : 0 ≤ u.2 ∧ u.2 ≤ h) (hv : 0 ≤ v.2 ∧ v.2 ≤ h)
    (ha : Round u v) : Round (shift h t u) (shift h t v) := by
  by_cases hs : Apart u v
  · exact (shift_apart t hu hv hs).round
  rcases le_or_gt 1 |(shift h t u).1 - (shift h t v).1| with hx|hx
  · exact (apart_iff.mpr (.inl hx)).round
  have hy : |u.2-v.2| ≤ |(shift h t u).2 - (shift h t v).2| := by
    rcases le_total (2*t.val) 1 with ht|ht
    · have hle := le_of_not_ge fun he => hs (apart_iff.mpr (.inr he))
      exact back_abs _ hv hu hle (short_horizontal ha ht hx) le_rfl
    simp [shift,back,blend,early,min_eq_left ht]
  unfold Round at ha ⊢
  apply ha.trans
  apply add_le_add
  · rw [← sq_abs,← sq_abs ((shift h t u).1 - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (shift_le h t u v) _
  rw [← sq_abs,← sq_abs ((shift h t u).2 - _)]
  exact pow_le_pow_left₀ (abs_nonneg _) hy _

/-- The deformation giving the comparison with disks. -/
def changeShape (n h : ℕ) : Motion (n := n) (InStrip univ h) (Disks h) where
  sub _ hp := ⟨fun i => (hp.1 i).2,fun i j hij => (hp.2 i j hij).round⟩
  move t p := shift h t ∘ p
  cont := by
    unfold Function.comp shift factor back early blend liftY layer weight
    fun_prop
  perm _ _ _ _ he i := congrArg _ (he i)
  start _ hp := ⟨fun i => ⟨mem_univ _,back_bounds _ (hp.1 i)⟩,fun i j hij =>
    shift_initial (hp.1 i) (hp.1 j) (hp.2 i j hij)⟩
  finish p := by funext i; simp [shift,back,blend,early,factor]
  small t _ hp := ⟨fun i => ⟨mem_univ _,back_bounds _ (hp.1 i).2⟩,fun i j hij =>
    shift_apart t (hp.1 i).2 (hp.1 j).2 (hp.2 i j hij)⟩
  large t _ hp := ⟨fun i => back_bounds _ (hp.1 i),fun i j hij =>
    shift_round t (hp.1 i) (hp.1 j) (hp.2 i j hij)⟩

end TopComb.StripWidth

module

public import TopComb.GridVacancy.Cut

/-!
# The motion removing overlaps

Linear interpolation to the normalized positive part remains in the
carrier simplex and keeps the two points distinct.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

open unitInterval

variable [Fintype V]

/-- Interpolation parameter zero gives disjoint supports. -/
def blend (t : I) (x y : K.Realization) (v : V) :=
  (1-t.val) * cut x y v + t.val * x.val v

theorem realize_blend (t : I) {x y : K.Realization} (h : x ≠ y) :
    ∃ z : K.Realization, ∀ v, z.val v = blend t x y v := by
  apply realize x
  · intro v
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
      (div_nonneg (le_max_left _ _) (positive h).le))
      (mul_nonneg t.property.1 (Realization.nonneg K x v))
  · simp only [blend,sum_add_distrib,← mul_sum,cut_sum h,total,mul_one,sub_add_cancel]
  · intro v hv
    simp [blend,absent (show x.val v ≤ y.val v from hv.le.trans (Realization.nonneg K y v)),hv]

theorem ordered (t : I) {x y : K.Realization} {v : V} (h : y.val v < x.val v) :
    blend t y x v < blend t x y v := by
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ h
  have hu : 0 < cut x y v :=
    div_pos ((sub_pos.mpr h).trans_le (le_max_right _ _)) (positive hne)
  unfold blend
  rw [absent h.le,mul_zero,zero_add]
  rcases t.property.1.eq_or_lt with he | he
  · simpa only [← he,sub_zero,one_mul,zero_mul,add_zero] using hu
  exact lt_add_of_nonneg_of_lt (mul_nonneg (sub_nonneg.mpr t.property.2) hu.le)
    (mul_lt_mul_of_pos_left h he)

theorem blend_continuous {Z : Type} [TopologicalSpace Z]
    {x y : Z → K.Realization} {t : Z → I} (hx : Continuous x) (hy : Continuous y)
    (ht : Continuous t) (hne : ∀ u, x u ≠ y u) (v : V) :
    Continuous fun u => blend (t u) (x u) (y u) v := by
  have he (w : V) : Continuous fun u => excess (x u) (y u) w :=
    (excess_continuous w).comp (hx.prodMk hy)
  have hn : Continuous fun u => norm (x u) (y u) :=
    continuous_finsetSum _ fun w _ => he w
  have hd := continuous_subtype_val.comp ht
  exact ((continuous_const.sub hd).mul ((he v).div hn fun u => (positive (hne u)).ne')).add
    (hd.mul ((continuous_apply v).comp ((continuous_realization_coe K).comp hx)))

end TopComb.GridVacancy

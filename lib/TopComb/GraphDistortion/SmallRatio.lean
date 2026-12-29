module

public import TopComb.GraphDistortion.Star

/-! # An arbitrarily small ratio via cyclic relabeling of a star -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

namespace Star

variable {n : ℕ}

/-- Cyclic permutation moving each arm to its predecessor. -/
def shift (n : ℕ) : Equiv.Perm (Fin (n+1)) := Equiv.subRight 1

theorem shift_zero (n : ℕ) : shift n 0 = Fin.last n :=
  sub_eq_iff_eq_add.mpr (Fin.last_add_one n).symm

theorem shorter (i : Fin (n+1)) : arm i - 1 ≤ arm (shift n i) := by
  by_cases h : i = 0
  · subst i
    rw [shift_zero,arm,arm,Fin.val_zero,Nat.cast_zero,Fin.val_last]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [arm,arm,shift,Equiv.subRight_apply,Fin.val_sub_one_of_ne_zero h,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr h))]
  push_cast
  linarith

/-- Shorten every ray by one, then move it onto its cyclic predecessor. -/
noncomputable def sample (n : ℕ) : Set (Star n) :=
  ⋃ i : Fin (n+1), ray (shift n i) '' Icc 0 (arm i - 1)

theorem compact_sample (n : ℕ) : IsCompact (sample n) :=
  isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
    ((ray_continuous (shift n i)).mono (Icc_subset_Icc_right (shorter i)))

theorem sample_nonempty (n : ℕ) : (sample n).Nonempty :=
  ⟨_,mem_iUnion.mpr ⟨0,0,⟨le_rfl,sub_nonneg.mpr (arm_one _)⟩,ray_of_zero _⟩⟩

theorem gap_lower (n : ℕ) : ENNReal.ofReal (n + 1) ≤ gap (sample n) := by
  let j := Fin.last n
  have he : arm j ∈ Icc 0 (arm j) := ⟨arm_zero j,le_rfl⟩
  refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem (mem_univ (ray j (arm j))))
  rw [le_infEDist]
  intro y hy
  obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hy
  rw [edist_dist,ray_dist he (show t ∈ Icc 0 (arm (shift n i)) from ⟨ht.1,ht.2.trans (shorter i)⟩)]
  apply ENNReal.ofReal_le_ofReal
  split
  next h =>
    have hi : i = 0 := (shift n).injective (h.symm.trans (shift_zero n).symm)
    subst i
    have hu := ht.2
    rw [arm,Fin.val_zero,Nat.cast_zero] at hu
    rw [arm,Fin.val_last]
    exact (show (n:ℝ)+1 ≤ (n:ℝ)+2+n-t by linarith).trans (le_abs_self _)
  next =>
    rw [arm,Fin.val_last]
    linarith [ht.1,Nat.cast_nonneg (α := ℝ) n]

private theorem change_dist {a b c d : ℝ} (h₁ : |a-c| ≤ 1) (h₂ : |b-d| ≤ 1) :
    |(|a-b| - |c-d|)| ≤ 2 := by
  have ha := abs_le.mp h₁
  have hb := abs_le.mp h₂
  rw [abs_le]
  constructor
  · have hh : |(c-d)-(a-b)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_sub_abs_le_abs_sub (c-d) (a-b)]
  have hh : |(a-b)-(c-d)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  linarith [abs_sub_abs_le_abs_sub (a-b) (c-d)]

theorem gh_upper (n : ℕ) : correspondenceEGHDist (Star n) (sample n) ≤ ENNReal.ofReal 1 := by
  let P := fun x y => ∃ i : Fin (n+1), ∃ s ∈ Icc 0 (arm i), ∃ t ∈ Icc 0 (arm i-1),
    |s-t| ≤ 1 ∧ x = ray i s ∧ y = ray (shift n i) t
  refine Match.upper ⟨P,?_,?_,?_,?_⟩
  · intro x
    let t := min x.radius (arm x.label - 1)
    have ht : t ∈ Icc 0 (arm x.label-1) :=
      ⟨le_min x.bounds.1 (sub_nonneg.mpr (arm_one _)),min_le_right _ _⟩
    have hd : |x.radius-t| ≤ 1 := by
      have h := x.bounds.2
      unfold t
      grind
    exact ⟨_,x.label,x.radius,x.bounds,t,ht,hd,x.ray_self.symm,rfl⟩
  · intro y hy
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hy
    exact ⟨_,i,t,⟨ht.1,by linarith [ht.2]⟩,t,ht,by simp,rfl,rfl⟩
  · rintro _ _ ⟨i,s,_,t,ht,_,_,rfl⟩
    exact mem_iUnion.mpr ⟨i,t,ht,rfl⟩
  · rintro _ _ _ _ ⟨i,s,hs,t,ht,h₁,rfl,rfl⟩ ⟨j,u,hu,v,hv,h₂,rfl,rfl⟩
    rw [ray_dist hs hu,
      ray_dist (show t ∈ Icc 0 (arm (shift n i)) from ⟨ht.1,ht.2.trans (shorter i)⟩)
      (show v ∈ Icc 0 (arm (shift n j)) from ⟨hv.1,hv.2.trans (shorter j)⟩),mul_one]
    by_cases h : i = j
    · subst i
      simp only
      exact change_dist h₁ h₂
    rw [ite_eq_right h,ite_eq_right ((shift n).injective.ne h),abs_le]
    constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

end Star

/-- Theorem 3.1, with a positive Hausdorff gap and nonempty closed subset. -/
theorem small_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Type) (_ : MetricSpace T), FiniteTree T ∧ CompactSpace T ∧
      ∃ S : Set T, S.Nonempty ∧ IsClosed S ∧ 0 < gap S ∧
        correspondenceEGHDist T S ≤ ENNReal.ofReal ε * gap S := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ hε] at hn
  have h := Star.gap_lower n
  refine ⟨Star n,inferInstance,Star.finite_tree n,inferInstance,Star.sample n,
    Star.sample_nonempty n,(Star.compact_sample n).isClosed,
    (ENNReal.ofReal_pos.mpr (by positivity)).trans_le h,
    (Star.gh_upper n).trans (le_trans ?_ (mul_le_mul_right h _))⟩
  rw [← ENNReal.ofReal_mul hε.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end TopComb.GraphDistortion

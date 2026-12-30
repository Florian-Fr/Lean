module

public import TopComb.PosetSorting.CorrelationPositions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second moments of positions in a uniform linear extension

The covariance is the average product of the centered statistics. In particular
the mean square dominates the square of the mean, with equality precisely for a
constant statistic. For a position this means comparability with every element
of the poset. The positive minimum term of the two-position bound gives a
strict upper bound for both the mixed moment and the second moment.

## References

* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*,
  (1.4), Corollary 3.5 and (3.4).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X]

/-- The covariance of two natural-valued statistics of a uniform linear extension. -/
def extensionCovariance (r : X → X → Prop) (F G : (X → X → Prop) → ℕ) : ℝ :=
  (∑ s ∈ linearExtensions r, ((F s : ℝ) - extensionMean r F) *
    ((G s : ℝ) - extensionMean r G)) / #(linearExtensions r)

variable (r : X → X → Prop) [IsPartialOrder X r]

private theorem count_pos_real : (0 : ℝ) < #(linearExtensions r) := by
  exact_mod_cast card_linearExtensions_pos r

private theorem sum_eq_card_mul_mean (F : (X → X → Prop) → ℕ) :
    ∑ s ∈ linearExtensions r, (F s : ℝ) = #(linearExtensions r) * extensionMean r F := by
  rw [extensionMean, Nat.cast_sum, mul_div_cancel₀ _ (count_pos_real r).ne']

/-- Expansion of the average product of centered statistics. -/
theorem extensionCovariance_eq (F G : (X → X → Prop) → ℕ) :
    extensionCovariance r F G = extensionMean r (fun s => F s * G s) -
      extensionMean r F * extensionMean r G := by
  rw [extensionCovariance, div_eq_iff (count_pos_real r).ne']
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
    ← Nat.cast_mul, sum_eq_card_mul_mean]
  ring

/-- The variance of a statistic of a uniform linear extension is nonnegative. -/
theorem extensionVariance_nonneg (F : (X → X → Prop) → ℕ) :
    0 ≤ extensionCovariance r F F :=
  div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (count_pos_real r).le

/-- The second moment dominates the square of the first moment. -/
theorem sq_extensionMean_le (F : (X → X → Prop) → ℕ) :
    extensionMean r F ^ 2 ≤ extensionMean r (fun s => F s ^ 2) := by
  simpa only [extensionCovariance_eq, sub_nonneg, sq] using extensionVariance_nonneg r F

/-- Equality in the second moment inequality is equivalent to a constant statistic. -/
theorem extensionMean_sq_eq_iff (F : (X → X → Prop) → ℕ) :
    extensionMean r (fun s => F s ^ 2) = extensionMean r F ^ 2 ↔
      ∀ s ∈ linearExtensions r, (F s : ℝ) = extensionMean r F := by
  simp only [sq]
  rw [← sub_eq_zero, ← extensionCovariance_eq]
  rw [extensionCovariance, div_eq_zero_iff, or_iff_left (count_pos_real r).ne',
    sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)]
  simp [sub_eq_zero]

omit [IsPartialOrder X r] in
theorem extensionMean_position (x : X) :
    extensionMean r (fun s => position s x) = height r x := by
  rw [extensionMean, Nat.cast_sum, height]

private theorem height_pos_real (x : X) : 0 < height r x :=
  zero_lt_one.trans_le (height_mem_Icc x).1

/-- Chan and Pak, (3.4). The positive minimum term in Theorem 1.2 makes the
mixed moment strictly smaller than twice the product of the means. -/
theorem correlation_positions_lt_two (x y : X) :
    extensionMean r (fun s => position s x * position s y) / (height r x * height r y) < 2 := by
  have hmin : 0 < extensionMean r (fun s => min (position s x) (position s y)) := by
    apply div_pos _ (count_pos_real r)
    apply Nat.cast_pos.mpr
    refine sum_pos (fun s hs => ?_) (linearExtensions_nonempty r)
    have := (mem_linearExtensions.mp hs).1
    exact lt_min (mem_Icc.mp (position_mem_Icc (s := s) x)).1
      (mem_Icc.mp (position_mem_Icc (s := s) y)).1
  refine lt_of_lt_of_le ?_ (correlation_positions r x y)
  exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hmin)
    (mul_pos (height_pos_real r x) (height_pos_real r y))

/-- Chan and Pak, (1.4), with a strict upper bound. -/
theorem correlation_covariance (x y : X) :
    extensionCovariance r (fun s => position s x) (fun s => position s y) /
        (height r x * height r y) =
      extensionMean r (fun s => position s x * position s y) / (height r x * height r y) - 1 ∧
    extensionCovariance r (fun s => position s x) (fun s => position s y) /
      (height r x * height r y) < 1 := by
  have h := mul_pos (height_pos_real r x) (height_pos_real r y)
  rw [extensionCovariance_eq, extensionMean_position, extensionMean_position, sub_div,
    div_self h.ne']
  exact ⟨rfl, by linarith only [correlation_positions_lt_two r x y]⟩

/-- Chan and Pak, Corollary 3.5, equation (3.3). -/
theorem correlation_second_moment (x : X) :
    1 ≤ extensionMean r (fun s => position s x ^ 2) / height r x ^ 2 ∧
      extensionMean r (fun s => position s x ^ 2) / height r x ^ 2 < 2 := by
  constructor
  · rw [le_div_iff₀ (pow_pos (height_pos_real r x) 2), one_mul]
    simpa only [extensionMean_position] using sq_extensionMean_le r (fun s => position s x)
  · simpa only [sq] using correlation_positions_lt_two r x x

/-- An extension placing the principal ideal of x first realizes the smallest
possible position of x. -/
theorem exists_extension_position_eq (x : X) :
    ∃ s ∈ linearExtensions r, position s x = position r x := by
  classical
  let q : X → X → Prop := fun a b => r a b ∨ r a x ∧ ¬ r b x
  have : IsPartialOrder X q := by
    refine { refl := fun a => Or.inl (refl_of r a), trans := ?_, antisymm := ?_ }
    · rintro a b c (h₁ | ⟨h₁, h₂⟩) (h₃ | ⟨h₃, h₄⟩)
      · exact Or.inl (trans_of r h₁ h₃)
      · exact Or.inr ⟨trans_of r h₁ h₃, h₄⟩
      · exact Or.inr ⟨h₁, fun h => h₂ (trans_of r h₃ h)⟩
      · exact (h₂ h₃).elim
    · rintro a b (h₁ | ⟨h₁, h₂⟩) (h₃ | ⟨h₃, h₄⟩)
      · exact antisymm_of r h₁ h₃
      · exact (h₄ (trans_of r h₁ h₃)).elim
      · exact (h₂ (trans_of r h₃ h₁)).elim
      · exact (h₂ h₃).elim
  obtain ⟨s, hs⟩ := linearExtensions_nonempty q
  obtain ⟨hs, hq⟩ := mem_linearExtensions.mp hs
  refine ⟨s, mem_linearExtensions.mpr ⟨hs, fun a b h => hq a b (.inl h)⟩, ?_⟩
  unfold position
  congr 1
  ext z
  rw [mem_filter_univ, mem_filter_univ]
  refine ⟨fun hz => ?_, fun hz => hq _ _ (.inl hz)⟩
  by_contra h
  have hzx := antisymm_of s hz (hq _ _ (.inr ⟨refl_of r _, h⟩))
  exact h (hzx ▸ refl_of r x)

private theorem comparable_of_constant_position (x : X)
    (h : ∀ s ∈ linearExtensions r, (position s x : ℝ) = height r x) :
    ∀ y, r x y ∨ r y x := by
  classical
  obtain ⟨s, hs, hmin⟩ := exists_extension_position_eq r x
  intro y
  by_contra! hn
  have := isPartialOrder_addPair hn.1
  obtain ⟨t, ht⟩ := linearExtensions_nonempty (addPair r y x)
  rw [linearExtensions_addPair] at ht
  obtain ⟨ht, hty⟩ := mem_filter.mp ht
  have hlt : position r x < position t x := by
    unfold position
    refine card_lt_card ((ssubset_iff_of_subset ?_).mpr ⟨y, ?_, ?_⟩)
    · intro z hz
      rw [mem_filter_univ] at hz ⊢
      exact (mem_linearExtensions.mp ht).2 _ _ hz
    · rwa [mem_filter_univ]
    · rw [mem_filter_univ]
      exact hn.2
  have he := (h s hs).trans (h t ht).symm
  rw [Nat.cast_inj, hmin] at he
  exact hlt.ne he

/-- Equality in the lower bound of (3.3) holds exactly when x is comparable
with every element. In particular every element of a chain attains equality. -/
theorem correlation_second_moment_eq_one_iff (x : X) :
    extensionMean r (fun s => position s x ^ 2) / height r x ^ 2 = 1 ↔
      ∀ y, r x y ∨ r y x := by
  rw [div_eq_iff (pow_pos (height_pos_real r x) 2).ne', one_mul, ← extensionMean_position,
    extensionMean_sq_eq_iff, extensionMean_position]
  refine ⟨comparable_of_constant_position r x, ?_⟩
  intro h
  have he (s) (hs : s ∈ linearExtensions r) : position s x = position r x := by
    classical
    obtain ⟨hs, he⟩ := mem_linearExtensions.mp hs
    unfold position
    congr 1
    ext z
    rw [mem_filter_univ, mem_filter_univ]
    refine ⟨fun hz => ?_, he z x⟩
    rcases h z with hzx | hzx
    · rw [antisymm_of s hz (he x z hzx)]
      exact refl_of r x
    · exact hzx
  intro s hs
  have hm : height r x = position r x := by
    rw [height, div_eq_iff (count_pos_real r).ne', mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun t ht => by rw [he t ht]
  rw [he s hs, hm]

end TopComb.PosetSorting

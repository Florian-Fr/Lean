module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TopComb.PosetSorting.LinearExtensions
import Mathlib.Tactic

/-!
# Heights of elements in a partial order

The position of an element `a` in a linear ordering `s` of a finite set is the number of the
elements up to `a`, including `a`. For a partial ordering `r` the height of `a` is the mean of the
positions of `a` in the linear extensions of `r`.

* `TopComb.PosetSorting.position`, `TopComb.PosetSorting.height`: the definitions.
* `position_ofEquiv`, `height_eq_position`: positions in the ordering given by a bijection with
  `Fin n`; for a linear ordering the height is the position.
* `height_add_one_le`: if `a < b` in `r`, then the height of `b` exceeds that of `a` by at least
  `1`.
* `exists_abs_height_sub_lt_one`: if `r` is not linear, then there are two different elements whose
  heights differ by less than `1`. They are incomparable (`not_rel_of_abs_height_sub_lt_one`).

For the last result, suppose that the heights of different elements differ by at least `1`. Then
their integer parts are `1, …, n` in some order, and because of the sum of all heights the heights
are integers. The sum of the squares of the positions is the same for all linear extensions. So the
mean of the squares of the positions equals the square of the mean, all linear extensions agree, and
`r` is linear.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
-/

@[expose] public section

open Finset

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s : X → X → Prop} {a b : X}

open Classical in
/-- The position of `a` in the ordering `s`: the number of the elements `x` with `s x a`. In a
linear ordering the first element has the position `1`. -/
noncomputable def position (s : X → X → Prop) (a : X) : ℕ := #{x | s x a}

/-- The height of `a` in the ordering `r`: the mean of the positions of `a` in the linear extensions
of `r`. -/
noncomputable def height (r : X → X → Prop) (a : X) : ℝ :=
  (∑ s ∈ linearExtensions r, (position s a : ℝ)) / #(linearExtensions r)

theorem position_ofEquiv {n : ℕ} (e : X ≃ Fin n) (a : X) : position (ofEquiv e) a = e a + 1 := by
  classical
  rw [← card_ofEquiv e a, position]

theorem position_add_one_le [IsPartialOrder X s] (h : s a b) (hab : a ≠ b) :
    position s a + 1 ≤ position s b := by
  classical
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨b, ?_, ?_⟩)
  · rw [mem_filter_univ] at hx ⊢
    exact trans_of s hx h
  · rw [mem_filter_univ]
    exact refl_of s b
  · rw [mem_filter_univ]
    exact fun h1 => hab (antisymm_of s h h1)

theorem position_mem_Icc [IsLinearOrder X s] (a : X) :
    position s a ∈ Icc 1 (Fintype.card X) := by
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl s
  rw [position_ofEquiv, mem_Icc]
  omega

theorem position_injective (s : X → X → Prop) [IsLinearOrder X s] :
    Function.Injective (position s) := by
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl s
  intro a b h
  rw [position_ofEquiv, position_ofEquiv] at h
  exact e.injective (Fin.ext (by omega))

/-- A linear ordering is determined by the positions of the elements. -/
theorem eq_of_position_eq [IsLinearOrder X r] [IsLinearOrder X s]
    (h : ∀ a, position r a = position s a) :
    r = s := by
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl r
  obtain ⟨f, rfl⟩ := exists_eq_ofEquiv rfl s
  congr 1
  ext a
  have := h a
  rw [position_ofEquiv, position_ofEquiv] at this
  omega

/-- For a linear ordering the height is the position. -/
theorem height_eq_position [IsLinearOrder X r] (a : X) : height r a = position r a := by
  simp [height, linearExtensions_eq_singleton]

/-- The sum of the positions over the linear extensions. -/
theorem sum_position (r : X → X → Prop) [IsPartialOrder X r] (a : X) :
    ∑ s ∈ linearExtensions r, (position s a : ℝ) = #(linearExtensions r) * height r a := by
  have h : (#(linearExtensions r) : ℝ) ≠ 0 := by
    exact_mod_cast (card_linearExtensions_pos r).ne'
  rw [height, mul_div_cancel₀ _ h]

theorem height_mem_Icc [IsPartialOrder X r] (a : X) :
    height r a ∈ Set.Icc (1 : ℝ) (Fintype.card X) := by
  have h : (0 : ℝ) < #(linearExtensions r) := by exact_mod_cast card_linearExtensions_pos r
  have h1 (s) (hs : s ∈ linearExtensions r) :
      (1 : ℝ) ≤ position s a ∧ (position s a : ℝ) ≤ Fintype.card X := by
    have := (mem_linearExtensions.1 hs).1
    exact_mod_cast mem_Icc.1 (position_mem_Icc (s := s) a)
  constructor
  · rw [height, le_div_iff₀ h, one_mul]
    simpa using card_nsmul_le_sum _ _ _ fun s hs => (h1 s hs).1
  · rw [height, div_le_iff₀ h, mul_comm]
    simpa using sum_le_card_nsmul _ _ _ fun s hs => (h1 s hs).2

/-- If `a < b`, then the height of `b` is at least the height of `a` plus `1`. -/
theorem height_add_one_le [IsPartialOrder X r] (h : r a b) (hab : a ≠ b) :
    height r a + 1 ≤ height r b := by
  have h0 : (0 : ℝ) < #(linearExtensions r) := by exact_mod_cast card_linearExtensions_pos r
  rw [height, height, div_add_one h0.ne', div_le_div_iff_of_pos_right h0, card_eq_sum_ones,
    Nat.cast_sum, ← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_linearExtensions.1 hs
  exact_mod_cast position_add_one_le (h2 a b h) hab

/-- Two different elements whose heights differ by less than `1` are incomparable. -/
theorem not_rel_of_abs_height_sub_lt_one [IsPartialOrder X r] (hab : a ≠ b)
    (h : |height r a - height r b| < 1) : ¬ r a b ∧ ¬ r b a := by
  rw [abs_lt] at h
  exact ⟨fun h1 => by linarith [height_add_one_le h1 hab],
    fun h1 => by linarith [height_add_one_le h1 hab.symm]⟩

private theorem sum_eq_of_injective {f : X → ℕ} (hf : Function.Injective f)
    (h : ∀ a, f a ∈ Icc 1 (Fintype.card X)) (g : ℕ → ℝ) :
    ∑ a, g (f a) = ∑ i ∈ Icc 1 (Fintype.card X), g i := by
  classical
  have h1 : univ.image f = Icc 1 (Fintype.card X) := by
    refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hi
      exact h a
    · rw [card_image_of_injective _ hf, card_univ, Nat.card_Icc]
      omega
  rw [← h1, sum_image fun a _ b _ h => hf h]

/-- **Close heights.** If a partial ordering of a finite set is not linear, then there are two
different elements whose heights differ by less than `1`. -/
theorem exists_abs_height_sub_lt_one [IsPartialOrder X r] (hr : ¬ IsLinearOrder X r) :
    ∃ a b, a ≠ b ∧ |height r a - height r b| < 1 := by
  by_contra! h
  set N := Fintype.card X
  have hpos (a : X) : 0 ≤ height r a := zero_le_one.trans (height_mem_Icc a).1
  -- the integer parts of the heights are `1, …, n` in some order
  have hf : Function.Injective fun a => ⌊height r a⌋₊ := fun a b hab => by
    by_contra h1
    have h2 := h a b h1
    simp only at hab
    have h3 := Nat.floor_le (hpos a)
    have h4 := Nat.floor_le (hpos b)
    have h5 := Nat.lt_floor_add_one (height r a)
    have h6 := Nat.lt_floor_add_one (height r b)
    rw [hab] at h3 h5
    exact absurd h2 (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hf1 (a : X) : ⌊height r a⌋₊ ∈ Icc 1 N :=
    mem_Icc.2 ⟨Nat.le_floor (by exact_mod_cast (height_mem_Icc a).1),
      Nat.floor_le_of_le (height_mem_Icc a).2⟩
  have hpos1 (s) (hs : s ∈ linearExtensions r) (g : ℕ → ℝ) :
      ∑ a, g (position s a) = ∑ i ∈ Icc 1 N, g i := by
    have := (mem_linearExtensions.1 hs).1
    exact sum_eq_of_injective (position_injective s) (fun a => position_mem_Icc (s := s) a) g
  have h0 : (#(linearExtensions r) : ℝ) ≠ 0 := by
    exact_mod_cast (card_linearExtensions_pos r).ne'
  -- the sum of the heights is `1 + ⋯ + n`
  have h1 : ∑ a, height r a = ∑ i ∈ Icc 1 N, (i : ℝ) := by
    refine mul_left_cancel₀ h0 ?_
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun s hs => hpos1 s hs (·), sum_comm]
    exact sum_congr rfl fun a _ => (sum_position r a).symm
  have h2 (a : X) : (⌊height r a⌋₊ : ℝ) = height r a := by
    refine (sum_eq_sum_iff_of_le fun a _ => Nat.floor_le (hpos a)).1 ?_ a (mem_univ a)
    rw [h1]
    exact sum_eq_of_injective hf hf1 (·)
  -- the squares
  have h3 : ∑ a, height r a ^ 2 = ∑ i ∈ Icc 1 N, (i : ℝ) ^ 2 := by
    rw [← sum_eq_of_injective hf hf1 fun i => (i : ℝ) ^ 2]
    exact sum_congr rfl fun a _ => by rw [h2]
  have h4 : ∑ s ∈ linearExtensions r, ∑ a, ((position s a : ℝ) - height r a) ^ 2 = 0 := by
    have h5 (s) (hs : s ∈ linearExtensions r) : ∑ a, ((position s a : ℝ) - height r a) ^ 2 =
        2 * ∑ i ∈ Icc 1 N, (i : ℝ) ^ 2 - 2 * ∑ a, height r a * position s a := by
      have h6 : ∑ a, ((position s a : ℝ) - height r a) ^ 2 = ∑ a, (position s a : ℝ) ^ 2 -
          2 * ∑ a, height r a * position s a + ∑ a, height r a ^ 2 := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
      rw [h6, hpos1 s hs fun i => (i : ℝ) ^ 2, h3]
      ring
    have h6 : ∑ s ∈ linearExtensions r, ∑ a, height r a * position s a =
        #(linearExtensions r) * ∑ a, height r a ^ 2 := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, sum_position]
      ring
    rw [sum_congr rfl h5, sum_sub_distrib, ← mul_sum, ← mul_sum, h6, ← h3, sum_const, nsmul_eq_mul]
    ring
  have h5 (s) (hs : s ∈ linearExtensions r) (a : X) : (position s a : ℝ) = height r a := by
    have h6 := (sum_eq_zero_iff_of_nonneg fun s _ => sum_nonneg fun a _ => sq_nonneg _).1 h4 s hs
    have h7 := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h6 a (mem_univ a)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)
  refine hr (card_linearExtensions_eq_one_iff.1 (card_eq_one.2 ?_))
  obtain ⟨s, hs⟩ := linearExtensions_nonempty r
  refine ⟨s, eq_singleton_iff_unique_mem.2 ⟨hs, fun q hq => ?_⟩⟩
  have := (mem_linearExtensions.1 hs).1
  have := (mem_linearExtensions.1 hq).1
  exact eq_of_position_eq fun a => by exact_mod_cast (h5 q hq a).trans (h5 s hs a).symm

end TopComb.PosetSorting

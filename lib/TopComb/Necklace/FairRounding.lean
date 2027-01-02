module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Fair roundings of a balanced vector

Let the elements of a finite set `X` be colored by `b : X → κ`, each color occurring an even number
of times, and let `v ≥ 0` be values of the elements. Let `s : X → [-1, 1]` be a vector with sum zero
on every color and with `∑ x, s x * v x = 0`.

`exists_fair_rounding`: there is a set `A` with half of the elements of every color that contains
all elements with `s x = 1` and no element with `s x = -1`, such that after the choice of the
names of the two parts `A`, `Aᶜ` there are elements `x`, `y` of one color in the first and in the
second part whose difference of values is at least the difference `≥ 0` of the values of the
parts.

The set `A` minimizes the absolute value of the difference of the values of the parts among all such
sets.

## References

* N. Alon, Z. Grabarz, J. Grytczuk, M. Więcławska, *Fair splitting of necklaces with valued beads*,
  arXiv:2612.09956, Section 2.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Necklace

variable {X κ : Type*} [Fintype X] [DecidableEq X] [DecidableEq κ] {b : X → κ} {v s : X → ℝ}
  {A : Finset X}

/-- **Fair roundings** of a vector `s`: sets with half of the elements of every color that contain
all elements with `s x = 1` and no element with `s x = -1`. -/
structure IsFairRounding (b : X → κ) (s : X → ℝ) (A : Finset X) : Prop where
  /-- Elements with the entry `1` belong to the set. -/
  mem : ∀ x, s x = 1 → x ∈ A
  /-- Elements with the entry `-1` do not belong to the set. -/
  notMem : ∀ x, s x = -1 → x ∉ A
  /-- The set contains half of the elements of every color. -/
  fair : ∀ c, 2 * #{x ∈ A | b x = c} = #{x | b x = c}

/-- The difference of the values of a set and its complement. -/
def valueDiff (v : X → ℝ) (A : Finset X) : ℝ := ∑ x ∈ A, v x - ∑ x ∈ Aᶜ, v x

theorem valueDiff_compl : valueDiff v Aᶜ = -valueDiff v A := by
  rw [valueDiff, valueDiff, compl_compl, neg_sub]

theorem valueDiff_eq_sum : valueDiff v A = ∑ x, (if x ∈ A then 1 else -1) * v x := by
  rw [valueDiff, ← sum_add_sum_compl A, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun x hx => by simp [hx]
  · exact sum_congr rfl fun x hx => by simp [mem_compl.1 hx]

theorem IsFairRounding.compl (hA : IsFairRounding b s A) :
    IsFairRounding b (fun x => -s x) Aᶜ where
  mem x hx := mem_compl.2 (hA.notMem x (by linarith))
  notMem x hx h := mem_compl.1 h (hA.mem x (by linarith))
  fair c := by
    have h := hA.fair c
    have h' : #{x ∈ A | b x = c} + #{x ∈ Aᶜ | b x = c} = #{x | b x = c} := by
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
        union_compl]
    omega

/-- Fair roundings exist. -/
theorem exists_isFairRounding (hs : ∀ x, |s x| ≤ 1) (hsum : ∀ c, ∑ x with b x = c, s x = 0)
    (heven : ∀ c, Even #{x | b x = c}) : ∃ A, IsFairRounding b s A := by
  classical
  have key : ∀ c, ∃ B : Finset X, ({x | b x = c ∧ s x = 1} : Finset X) ⊆ B ∧
      B ⊆ ({x | b x = c ∧ s x ≠ -1} : Finset X) ∧ 2 * #B = #{x | b x = c} := by
    intro c
    obtain ⟨m, hm⟩ := heven c
    have hsub : ({x | b x = c ∧ s x = 1} : Finset X) ⊆
        ({x | b x = c ∧ s x ≠ -1} : Finset X) := fun x hx => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, h1, by rw [h2]; norm_num⟩
    have hcard : (#{x | b x = c} : ℝ) = ∑ x with b x = c, (1 : ℝ) := by simp
    have h1 : 2 * #{x | b x = c ∧ s x = 1} ≤ #{x | b x = c} := by
      have : (2 * #{x | b x = c ∧ s x = 1} : ℝ) ≤ #{x | b x = c} := by
        calc (2 * #{x | b x = c ∧ s x = 1} : ℝ)
            = ∑ x with b x = c, if s x = 1 then (2 : ℝ) else 0 := by
              rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ x with b x = c, (1 + s x) := sum_le_sum fun x _ => by
              split_ifs with h
              · rw [h]; norm_num
              · linarith [(abs_le.1 (hs x)).1]
          _ = #{x | b x = c} := by rw [sum_add_distrib, hsum, add_zero, hcard]
      exact_mod_cast this
    have h2 : #{x | b x = c} ≤ 2 * #{x | b x = c ∧ s x ≠ -1} := by
      have : (#{x | b x = c} : ℝ) ≤ 2 * #{x | b x = c ∧ s x ≠ -1} := by
        calc (#{x | b x = c} : ℝ) = ∑ x with b x = c, (1 + s x) := by
              rw [sum_add_distrib, hsum, add_zero, hcard]
          _ ≤ ∑ x with b x = c, if s x ≠ -1 then (2 : ℝ) else 0 := sum_le_sum fun x _ => by
              split_ifs with h
              · linarith [(abs_le.1 (hs x)).2]
              · rw [not_not.1 h]; norm_num
          _ = (2 * #{x | b x = c ∧ s x ≠ -1} : ℝ) := by
              rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact_mod_cast this
    obtain ⟨B, hB1, hB2, hB3⟩ := exists_subsuperset_card_eq hsub (n := m) (by omega) (by omega)
    exact ⟨B, hB1, hB2, by omega⟩
  choose B hB1 hB2 hB3 using key
  refine ⟨univ.filter fun x => x ∈ B (b x), fun x hx => ?_, fun x hx h => ?_, fun c => ?_⟩
  · exact mem_filter.2 ⟨mem_univ _, hB1 _ (mem_filter.2 ⟨mem_univ _, rfl, hx⟩)⟩
  · exact (mem_filter.1 (hB2 _ (mem_filter.1 h).2)).2.2 hx
  · rw [← hB3 c, filter_filter]
    congr 2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact h
    · intro h
      have := (mem_filter.1 (hB2 c h)).2.1
      exact ⟨this ▸ h, this⟩

/-- The exchange of two elements of one color that are not fixed by `s` gives a fair rounding. -/
theorem IsFairRounding.exchange (hA : IsFairRounding b s A) {x y : X} (hx : x ∈ A) (hy : y ∉ A)
    (hxy : b x = b y) (hsx : s x ≠ 1) (hsy : s y ≠ -1) :
    IsFairRounding b s (insert y (A.erase x)) ∧
      valueDiff v (insert y (A.erase x)) = valueDiff v A - 2 * (v x - v y) := by
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  have hy' : y ∉ A.erase x := fun h => hy (mem_of_mem_erase h)
  refine ⟨⟨fun z hz => ?_, fun z hz h => ?_, fun c => ?_⟩, ?_⟩
  · exact mem_insert_of_mem (mem_erase.2 ⟨fun h => hsx (h ▸ hz), hA.mem z hz⟩)
  · rcases mem_insert.1 h with rfl | h
    · exact hsy hz
    · exact hA.notMem z hz (mem_of_mem_erase h)
  · rw [← hA.fair c, filter_insert, filter_erase]
    congr 1
    split_ifs with hc
    · rw [card_insert_of_notMem fun h => hy' (mem_erase.2 ⟨(mem_erase.1 h).1,
        (mem_filter.1 (mem_erase.1 h).2).1⟩),
        card_erase_add_one (mem_filter.2 ⟨hx, hxy.trans hc⟩)]
    · rw [erase_eq_of_notMem (s := {z ∈ A | b z = c}) (a := x) fun h =>
        hc (hxy.symm.trans (mem_filter.1 h).2)]
  · have h1 : ∑ z ∈ insert y (A.erase x), v z = ∑ z ∈ A, v z - v x + v y := by
      rw [sum_insert hy', ← sum_erase_add _ _ hx]; ring
    have htot : ∀ C : Finset X, ∑ z ∈ Cᶜ, v z = ∑ z, v z - ∑ z ∈ C, v z := fun C => by
      rw [← sum_add_sum_compl C]; ring
    rw [valueDiff, valueDiff, htot, htot, h1]
    ring

/-- If the first part has the larger value, then there are an element `x` of the first part and an
element `y` of the second part, of one color and not fixed by `s`, with `v y < v x`. -/
theorem IsFairRounding.exists_lt (hA : IsFairRounding b s A) (hv : 0 ≤ v)
    (hs : ∀ x, |s x| ≤ 1) (hsum : ∀ c, ∑ x with b x = c, s x = 0) (hval : ∑ x, s x * v x = 0)
    (hpos : 0 < valueDiff v A) :
    ∃ x ∈ A, ∃ y ∉ A, b x = b y ∧ s x ≠ 1 ∧ s y ≠ -1 ∧ v y < v x := by
  classical
  by_contra! hno
  set σ : X → ℝ := fun x => if x ∈ A then 1 else -1 with hσ
  have hfair : ∀ c, ∑ x with b x = c, (σ x - s x) = 0 := fun c => by
    have h := hA.fair c
    have h' := card_filter_add_card_filter_not (s := univ.filter fun x => b x = c) (· ∈ A)
    have h1 : ({x ∈ univ.filter fun x => b x = c | x ∈ A} : Finset X) = {x ∈ A | b x = c} := by
      ext x; simp [and_comm]
    rw [h1] at h'
    have h2 : ∑ x with b x = c, σ x = 0 := by
      rw [hσ, sum_ite, sum_const, sum_const, h1]
      have : #{x ∈ univ.filter fun x => b x = c | x ∉ A} = #{x ∈ A | b x = c} := by omega
      rw [this]; simp
    rw [sum_sub_distrib, h2, hsum, sub_zero]
  have hcol : ∀ c, ∑ x with b x = c, (σ x - s x) * v x ≤ 0 := by
    intro c
    obtain ⟨M, h1, h2⟩ : ∃ M, (∀ x ∈ A, b x = c → s x ≠ 1 → v x ≤ M) ∧
        ∀ y ∉ A, b y = c → s y ≠ -1 → M ≤ v y := by
      rcases (A.filter fun x => b x = c ∧ s x ≠ 1).eq_empty_or_nonempty with h | h
      · exact ⟨0, fun x hx hc hsx => absurd (mem_filter.2 ⟨hx, hc, hsx⟩) (h ▸ notMem_empty x),
          fun y _ _ _ => hv y⟩
      · obtain ⟨x, hx, hmax⟩ := exists_max_image _ v h
        obtain ⟨hxA, hxc, hsx⟩ := mem_filter.1 hx
        exact ⟨v x, fun z hz hc hsz => hmax z (mem_filter.2 ⟨hz, hc, hsz⟩),
          fun y hy hc hsy => hno x hxA y hy (hxc.trans hc.symm) hsx hsy⟩
    have h3 : ∑ x with b x = c, (σ x - s x) * v x =
        ∑ x with b x = c, (σ x - s x) * (v x - M) := by
      simp only [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hfair, zero_mul, sub_zero]
    rw [h3]
    refine sum_nonpos fun x hx => ?_
    have hxc := (mem_filter.1 hx).2
    have habs := abs_le.1 (hs x)
    by_cases hxA : x ∈ A
    · simp only [hσ, hxA, ite_true]
      by_cases hsx : s x = 1
      · simp [hsx]
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [h1 x hxA hxc hsx])
    · simp only [hσ, hxA, ite_false]
      by_cases hsx : s x = -1
      · simp [hsx]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [h2 x hxA hxc hsx])
  have htot : valueDiff v A = ∑ c ∈ univ.image b, ∑ x with b x = c, (σ x - s x) * v x := by
    rw [sum_fiberwise_of_maps_to fun x _ => mem_image_of_mem b (mem_univ x)]
    simp only [sub_mul]
    rw [sum_sub_distrib, hval, sub_zero, valueDiff_eq_sum]
  exact absurd (htot ▸ sum_nonpos fun c _ => hcol c) (not_le.2 hpos)

/-- **Best fair roundings.** If `s` is balanced for all colors and for the values, then there is a
fair rounding `A` such that, for one of the two orders of the parts, the difference of the values of
the parts is nonnegative and at most `v x - v y` for elements `x` of the first and `y` of the second
part that have the same color. -/
theorem exists_fair_rounding [Nonempty X] (hv : 0 ≤ v) (hs : ∀ x, |s x| ≤ 1)
    (hsum : ∀ c, ∑ x with b x = c, s x = 0) (hval : ∑ x, s x * v x = 0)
    (heven : ∀ c, Even #{x | b x = c}) :
    ∃ A, IsFairRounding b s A ∧
      ((∃ x ∈ A, ∃ y ∉ A, b x = b y ∧ 0 ≤ valueDiff v A ∧ valueDiff v A ≤ v x - v y) ∨
        ∃ x ∉ A, ∃ y ∈ A, b x = b y ∧ 0 ≤ valueDiff v Aᶜ ∧ valueDiff v Aᶜ ≤ v x - v y) := by
  classical
  obtain ⟨A, hA, hmin⟩ := exists_min_image (univ.filter (IsFairRounding b s))
    (fun A => |valueDiff v A|) ((exists_isFairRounding hs hsum heven).imp fun A hA =>
      mem_filter.2 ⟨mem_univ _, hA⟩)
  have hA := (mem_filter.1 hA).2
  have hmin : ∀ A', IsFairRounding b s A' → |valueDiff v A| ≤ |valueDiff v A'| := fun A' hA' =>
    hmin A' (mem_filter.2 ⟨mem_univ _, hA'⟩)
  refine ⟨A, hA, ?_⟩
  rcases lt_trichotomy (valueDiff v A) 0 with hlt | h0 | hgt
  · right
    have hpos : 0 < valueDiff v Aᶜ := by rw [valueDiff_compl]; linarith
    obtain ⟨x, hx, y, hy, hxy, hsx, hsy, hvxy⟩ := hA.compl.exists_lt hv (by simpa using hs)
      (fun c => by rw [sum_neg_distrib, hsum, neg_zero])
      (by simp only [neg_mul]; rw [sum_neg_distrib, hval, neg_zero]) hpos
    have hx' := mem_compl.1 hx
    have hy' := not_not.1 fun h => hy (mem_compl.2 h)
    refine ⟨x, hx', y, hy', hxy, hpos.le, ?_⟩
    obtain ⟨h1, h2⟩ := hA.exchange (v := v) hy' hx' hxy.symm (fun h => hsy (by rw [h]))
      (fun h => hsx (by rw [h, neg_neg]))
    have h3 := hmin _ h1
    rw [h2, abs_of_neg hlt] at h3
    rw [valueDiff_compl]
    rcases abs_cases (valueDiff v A - 2 * (v y - v x)) with h | h <;> linarith
  · obtain ⟨x, -, hmax⟩ := exists_max_image univ v univ_nonempty
    have hA' := hA.compl
    have hhalf : ∀ B : Finset X, 2 * #{z ∈ B | b z = b x} = #{z | b z = b x} →
        ∃ y ∈ B, b x = b y := fun B hB => by
      have : 0 < #{z | b z = b x} := card_pos.2 ⟨x, by simp⟩
      obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #{z ∈ B | b z = b x})
      exact ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2.symm⟩
    by_cases hx : x ∈ A
    · obtain ⟨y, hy, hxy⟩ := hhalf _ (hA'.fair (b x))
      exact Or.inl ⟨x, hx, y, mem_compl.1 hy, hxy, h0.ge, by
        rw [h0]; linarith [hmax y (mem_univ y)]⟩
    · obtain ⟨y, hy, hxy⟩ := hhalf _ (hA.fair (b x))
      refine Or.inr ⟨x, hx, y, hy, hxy, ?_, ?_⟩ <;> rw [valueDiff_compl, h0, neg_zero]
      linarith [hmax y (mem_univ y)]
  · left
    obtain ⟨x, hx, y, hy, hxy, hsx, hsy, hvxy⟩ := hA.exists_lt hv hs hsum hval hgt
    refine ⟨x, hx, y, hy, hxy, hgt.le, ?_⟩
    obtain ⟨h1, h2⟩ := hA.exchange (v := v) hx hy hxy hsx hsy
    have h3 := hmin _ h1
    rw [h2, abs_of_pos hgt] at h3
    rcases abs_cases (valueDiff v A - 2 * (v x - v y)) with h | h <;> linarith

end TopComb.Necklace

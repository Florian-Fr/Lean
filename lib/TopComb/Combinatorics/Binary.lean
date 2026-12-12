module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-!
# Binary digits and odd binomial and multinomial coefficients

`DisjointBits a b`: no binary digit `1` of `a` is also a digit `1` of `b`. Lucas's theorem in the
form `odd_choose_iff_disjointBits`: `(a+b choose a)` is odd if and only if the addition `a + b`
has no carry. Its multinomial form `odd_multinomial_iff`: the multinomial coefficient of
`h₀, …, h_{k-1}` is odd if and only if the `hᵢ` have pairwise disjoint binary digits. Numbers
whose sum is `2ᵏ - 1`, and a number below `2ᵏ` and a multiple of `2ᵏ`, have disjoint digits.
Multiplying both numbers by the same power of two keeps their digits disjoint
(`DisjointBits.mul_two_pow`, from arXiv:2107.09816).

From the formalization of arXiv:2109.05985 (`papers/2109.05985`), where these facts decide the
Hopf obstruction.
-/

namespace TopComb

/-- No binary place is occupied by both numbers. -/
def DisjointBits (a b : ℕ) : Prop := ∀ i, ¬(a.testBit i ∧ b.testBit i)

theorem DisjointBits.symm {a b : ℕ} (h : DisjointBits a b) : DisjointBits b a :=
  fun i ⟨hb,ha⟩ => h i ⟨ha,hb⟩

private theorem DisjointBits.low {a b : ℕ} (h : DisjointBits a b) : a%2+b%2<2 := by
  have h0 := h 0
  simp only [Nat.testBit_zero,decide_eq_true_eq] at h0
  omega

private theorem DisjointBits.halves {a b : ℕ} (h : DisjointBits a b) :
    DisjointBits (a/2) (b/2) := by
  intro i
  simpa only [Nat.testBit_div_two] using h (i+1)

/-- Addition of disjoint binary supports is bitwise union. -/
theorem DisjointBits.testBit_add {a b : ℕ} (h : DisjointBits a b) (i : ℕ) :
    (a+b).testBit i = (a.testBit i || b.testBit i) := by
  induction i generalizing a b with
  | zero =>
    have low := h.low
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_zero,Bool.or_eq_true,decide_eq_true_eq]
    omega
  | succ i ih =>
    have low := h.low
    have div : (a+b)/2=a/2+b/2 := by omega
    simpa only [Nat.testBit_add_one,div] using ih h.halves

/-- Two summands and their sum are all disjoint from a third binary support. -/
theorem DisjointBits.add_left {a b c : ℕ} (ha : DisjointBits a c) (hb : DisjointBits b c)
    (hab : DisjointBits a b) : DisjointBits (a+b) c := by
  rintro i ⟨hi,hc⟩
  rw [hab.testBit_add,Bool.or_eq_true] at hi
  exact hi.elim (fun h => ha i ⟨h,hc⟩) (fun h => hb i ⟨h,hc⟩)

/-- Shifting binary expansions preserves disjointness of their nonzero digits. -/
theorem DisjointBits.mul_two_pow {a b : ℕ} (h : DisjointBits a b) (k : ℕ) :
    DisjointBits (a*2^k) (b*2^k) := by
  intro i hi
  simp only [Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact h (i-k) ⟨hi.1.2, hi.2.2⟩

/-- The binary condition for `a, b` also holds for `2a, 2b`. The dimension calculation in
Theorem 1.9 of arXiv:2107.09816. -/
theorem DisjointBits.two_mul {a b : ℕ} (h : DisjointBits a b) :
    DisjointBits (2*a) (2*b) := by
  simpa only [pow_one, Nat.mul_comm] using h.mul_two_pow 1

/-- If no bit of the first summand disappears, addition was carry-free. -/
private theorem disjointBits_of_bit_subset {a b : ℕ}
    (h : ∀ i, a.testBit i → (a+b).testBit i) : DisjointBits a b := by
  intro i
  induction i generalizing a b with
  | zero =>
    have bit := h 0
    simp only [Nat.testBit_zero,decide_eq_true_eq] at bit ⊢
    omega
  | succ i ih =>
    have bit := h 0
    simp only [Nat.testBit_zero,decide_eq_true_eq] at bit
    have div : (a+b)/2=a/2+b/2 := by omega
    simp only [Nat.testBit_add_one]
    apply ih
    intro j
    simpa only [Nat.testBit_add_one,div] using h (j+1)

private theorem lucas_bits (n k : ℕ) :
    n.choose k % 2 = (∏ i ∈ Finset.range (n+k+1),
      (n.testBit i).toNat.choose (k.testBit i).toNat) % 2 := by
  have bound : n+k+1 < 2^(n+k+1) := Nat.lt_two_pow_self
  simpa only [Nat.toNat_testBit,Nat.ModEq] using
    (Choose.lucas_theorem_nat (p := 2) (n := n) (k := k) (a := n+k+1) (by omega) (by omega))

/-- Lucas's digit criterion for an odd binomial coefficient. -/
private theorem odd_choose_iff_bit_subset (n k : ℕ) :
    Odd (n.choose k) ↔ ∀ i, k.testBit i → n.testBit i := by
  rw [Nat.odd_iff,lucas_bits]
  constructor
  · intro odd i hi
    by_contra! hn
    have bound : i < n+k+1 := by
      by_contra! le
      have pow : 2^(n+k+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) le
      have small : k < 2^i := by have : n+k+1 < 2^(n+k+1) := Nat.lt_two_pow_self; omega
      simp [Nat.testBit_lt_two_pow small] at hi
    have term : (n.testBit i).toNat.choose (k.testBit i).toNat = 0 := by simp [hi,hn]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr bound) term] at odd
    contradiction
  · intro h
    have term (i : ℕ) : (n.testBit i).toNat.choose (k.testBit i).toNat = 1 := by
      cases hk : k.testBit i
      · simp
      · simp [h i hk]
    simp [term]

/-- The carry-free criterion for oddness, including zero summands. -/
theorem odd_choose_iff_disjointBits (a b : ℕ) :
    Odd ((a+b).choose a) ↔ DisjointBits a b := by
  rw [odd_choose_iff_bit_subset]
  exact ⟨disjointBits_of_bit_subset, fun h i hi => by simp [h.testBit_add,hi]⟩

theorem DisjointBits.odd_choose {a b : ℕ} (h : DisjointBits a b) : Odd ((a+b).choose a) :=
  (odd_choose_iff_disjointBits a b).2 h

/-- Any two numbers whose sum is a string of binary ones have disjoint bits. -/
theorem disjointBits_of_sum_two_pow_sub_one {a b k : ℕ} (sum : a+b=2^k-1) : DisjointBits a b := by
  apply disjointBits_of_bit_subset
  intro i hi
  rw [sum,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  by_contra! le
  have pow : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) le
  have pos := Nat.two_pow_pos k
  have small : a < 2^i := by omega
  simp [Nat.testBit_lt_two_pow small] at hi

/-- A number below a power of two has no bit in common with any multiple of that power. -/
theorem disjointBits_of_lt_pow_dvd {a b k : ℕ} (lo : a < 2^k) (high : 2^k ∣ b) :
    DisjointBits a b := by
  obtain ⟨t,rfl⟩ := high
  rintro i ⟨ha,hb⟩
  by_cases hi : k ≤ i
  · have h := Nat.testBit_lt_two_pow (lo.trans_le (Nat.pow_le_pow_right (by decide) hi))
    simp [h] at ha
  · simp [Nat.testBit_two_pow_mul,hi] at hb

/-- For `r > 0`, the gap `2^⌈log₂ r⌉ - r` to the next power of two is less than `r`. -/
theorem ceiling_gap_succ_le {r : ℕ} (hr : 0<r) : 2^Nat.clog 2 r-r+1 ≤ r := by
  rcases eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | hr'
  · simp
  · have hr1 : 1 < r := by omega
    have hg := Nat.clog_pos (by decide : 1<2) hr1
    have next : Nat.clog 2 r = (Nat.clog 2 r).pred + 1 := (Nat.succ_pred_eq_of_pos hg).symm
    have hp : 2^(Nat.clog 2 r) = 2^(Nat.clog 2 r).pred * 2 := by
      conv_lhs => rw [next,pow_succ]
    have prev := Nat.pow_pred_clog_lt_self 2 hr1
    omega

/-- Over a family with pairwise disjoint digits, the digits of the sum are the union of the
digits. -/
theorem testBit_sum_of_pairwise {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    (hs : (s : Set α).Pairwise fun a b => DisjointBits (f a) (f b)) :
    ∀ i, (∑ b ∈ s, f b).testBit i = true ↔ ∃ b ∈ s, (f b).testBit i = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert] at hs
    have ih := ih (hs.mono (Set.subset_insert a _))
    have hd : DisjointBits (f a) (∑ b ∈ s, f b) := by
      rintro j ⟨h1, h2⟩
      obtain ⟨b, hb, hbj⟩ := (ih j).mp h2
      exact hs (Set.mem_insert a _) (Set.mem_insert_of_mem a hb)
        (fun hab => ha (hab ▸ hb)) j ⟨h1, hbj⟩
    intro i
    rw [Finset.sum_insert ha, hd.testBit_add, Bool.or_eq_true, ih, Finset.exists_mem_insert]

/-- Lucas's theorem for multinomial coefficients over a finite set: the multinomial coefficient
is odd if and only if the numbers have pairwise disjoint binary digits. -/
theorem odd_multinomial_iff_pairwise {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    Odd (Nat.multinomial s f) ↔ (s : Set α).Pairwise fun a b => DisjointBits (f a) (f b) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have : Std.Symm fun a b => DisjointBits (f a) (f b) := ⟨fun _ _ h => h.symm⟩
    rw [Nat.multinomial_insert ha, Nat.odd_mul, odd_choose_iff_disjointBits, ih,
      Finset.coe_insert, Set.pairwise_insert_of_symm]
    constructor
    · rintro ⟨hd, hs⟩
      refine ⟨hs, fun b hb _ i ⟨h1, h2⟩ => hd i ⟨h1, ?_⟩⟩
      exact (testBit_sum_of_pairwise hs i).mpr ⟨b, hb, h2⟩
    · rintro ⟨hs, hb⟩
      refine ⟨fun i ⟨h1, h2⟩ => ?_, hs⟩
      obtain ⟨b, hbs, hbi⟩ := (testBit_sum_of_pairwise hs i).mp h2
      exact hb b hbs (fun hab => ha (hab ▸ hbs)) i ⟨h1, hbi⟩

/-- **Lucas's theorem for multinomial coefficients.** The multinomial coefficient of
`h₀, …, h_{k-1}` is odd if and only if the `hᵢ` have pairwise disjoint binary digits. -/
theorem odd_multinomial_iff {k : ℕ} (h : Fin k → ℕ) :
    Odd (Nat.multinomial Finset.univ h) ↔ Pairwise fun i j => DisjointBits (h i) (h j) := by
  rw [odd_multinomial_iff_pairwise, Finset.coe_univ, Set.pairwise_univ]

end TopComb

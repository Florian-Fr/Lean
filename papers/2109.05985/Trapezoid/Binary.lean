module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Binary digits and odd binomial coefficients in the Hopf obstruction -/

namespace Trapezoid

/-- No binary place is occupied by both numbers. -/
def DisjointBits (a b : ℕ) : Prop := ∀ i, ¬(a.testBit i ∧ b.testBit i)

theorem DisjointBits.symm {a b : ℕ} (h : DisjointBits a b) : DisjointBits b a :=
  fun i ⟨hb,ha⟩ => h i ⟨ha,hb⟩

private theorem DisjointBits.low {a b : ℕ} (h : DisjointBits a b) : a%2+b%2<2 := by
  have h0 := h 0
  simp only [Nat.testBit_zero,decide_eq_true_eq] at h0
  omega

private theorem DisjointBits.halves {a b : ℕ} (h : DisjointBits a b) : DisjointBits (a/2) (b/2) := by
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

/-- The first bilinear input in the refined test map fits in its ambient dimension. -/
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

end Trapezoid

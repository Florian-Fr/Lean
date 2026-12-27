module

public import TopComb.TverbergNumbers.CarryCocycle
public import TopComb.TverbergNumbers.RankTensor

/-!
# The two-label form of the carry cocycle

Let `p = 2 a + 1` be an odd prime. The sum `∑ x, ∑ y, carry u x y * g x y` does not depend on `u` if
the sums of `g` over each of its two variables are zero.

* `sum_carry_eq`: this independence;
* `carry_neg_one`: `carry (-1) x y` is `1` if `x < y` for the representatives in `{0, …, p - 1}`,
  and `0` otherwise;
* `eq_zero_of_two_label_form`: the form
  `∑ x, ∑ y, carry u x y * ((x - y + 1) * F x y * (R x * S y))` is nondegenerate in `F`, for
  functions of degree less than `a` in each variable.

This is the lemma on the nonsingularity of the two-label matrix in Section 3 of A. Lopez, P.
Soberón, *Asymptotically sharp bounds for the number of Tverberg partitions*, arXiv:2612.22686.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Module

variable {p : ℕ}

/-- The simultaneous translation of two labels. -/
def twoLabelShift (p : ℕ) : End (ZMod p) (ZMod p → ZMod p → ZMod p) where
  toFun F x y := F (x + 1) (y + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem twoLabelShift_apply (F : ZMod p → ZMod p → ZMod p) (x y : ZMod p) :
    twoLabelShift p F x y = F (x + 1) (y + 1) := rfl

theorem twoLabelShift_pow_apply (k : ℕ) (F : ZMod p → ZMod p → ZMod p) (x y : ZMod p) :
    (twoLabelShift p ^ k) F x y = F (x + k) (y + k) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, twoLabelShift_apply, ih]
    congr 1 <;> (push_cast; ring)

variable [Fact p.Prime]

theorem sum_sum_add_one (G : ZMod p → ZMod p → ZMod p) :
    ∑ x, ∑ y, G (x + 1) (y + 1) = ∑ x, ∑ y, G x y := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun x => ∑ y, G x y)
  exact Finset.sum_congr rfl fun x _ =>
    Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun y => G (x + 1) y

theorem carry_spec (u x y : ZMod p) :
    p * (((u - x).val + (x - y).val - (u - y).val) / p) + (u - y).val =
      (u - x).val + (x - y).val := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h : (u - y).val = ((u - x).val + (x - y).val) % p := by
    rw [← ZMod.val_add]; congr 1; ring
  rw [h]
  generalize (u - x).val + (x - y).val = m
  have h1 := Nat.div_add_mod m p
  have h2 : m - m % p = p * (m / p) := by omega
  rw [h2, Nat.mul_div_cancel_left _ hp, h1]

/-- The cocycle identity for the carry. -/
theorem carry_change (u v x y : ZMod p) :
    carry u x y = carry v x y + carry u v y - carry u v x := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 := carry_spec u x y
  have h2 := carry_spec v x y
  have h3 := carry_spec u v y
  have h4 := carry_spec u v x
  rw [eq_sub_iff_add_eq]
  unfold carry
  norm_cast
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
  rw [mul_add, mul_add]
  omega

theorem carry_neg_one (x y : ZMod p) : carry (-1) x y = if x.val < y.val then 1 else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hneg : ∀ z : ZMod p, (-1 - z).val = p - 1 - z.val := fun z => by
    have hz := z.val_lt
    have : (-1 - z : ZMod p) = ((p - 1 - z.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hp]; simp
    rw [this, ZMod.val_cast_of_lt (by omega)]
  have h := carry_spec (-1) x y
  have hx := x.val_lt
  have hy := y.val_lt
  rw [hneg, hneg] at h
  unfold carry
  rw [hneg, hneg]
  split_ifs with hxy
  · have h1 : (x - y).val = p + x.val - y.val := by
      have : (x - y : ZMod p) = ((p + x.val - y.val : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this, ZMod.val_cast_of_lt (by omega)]
    have h2 : (p - 1 - x.val + (x - y).val - (p - 1 - y.val)) = p := by omega
    rw [h2, Nat.div_self hp, Nat.cast_one]
  · have h1 : (x - y).val = x.val - y.val := by
      have : (x - y : ZMod p) = ((x.val - y.val : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this, ZMod.val_cast_of_lt (by omega)]
    have h2 : (p - 1 - x.val + (x - y).val - (p - 1 - y.val)) = 0 := by omega
    rw [h2, Nat.zero_div, Nat.cast_zero]

theorem carry_add_one (u x y : ZMod p) : carry (u + 1) (x + 1) (y + 1) = carry u x y := by
  simp [carry]

/-- The sum of `carry u x y * g x y` does not depend on `u` if the sums of `g` over each variable
are zero. -/
theorem sum_carry_eq {g : ZMod p → ZMod p → ZMod p} (h1 : ∀ y, ∑ x, g x y = 0)
    (h2 : ∀ x, ∑ y, g x y = 0) (u v : ZMod p) :
    ∑ x, ∑ y, carry u x y * g x y = ∑ x, ∑ y, carry v x y * g x y := by
  have h3 : ∑ x, ∑ y, carry u v y * g x y = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by rw [← Finset.mul_sum, h1, mul_zero]
  have h4 : ∑ x, ∑ y, carry u v x * g x y = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [← Finset.mul_sum, h2, mul_zero]
  have h5 : ∀ x y, carry u x y * g x y =
      carry v x y * g x y + carry u v y * g x y - carry u v x * g x y := fun x y => by
    rw [carry_change u v]; ring
  simp only [h5, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3, h4, add_zero, sub_zero]

/-- The product of an affine function and two functions of degree less than `a` has the sum zero. -/
theorem sum_affine_mul_eq_zero {a : ℕ} (hp : p = 2 * a + 1) {w f g : ZMod p → ZMod p}
    (hw : (diff ^ 2) w = 0) (hf : (diff ^ a) f = 0) (hg : (diff ^ a) g = 0) :
    ∑ x, w x * f x * g x = 0 := by
  have h1 := diff_pow_mul_eq_zero hw hf (k := a + 1) (by omega)
  have h2 := diff_pow_mul_eq_zero h1 hg (k := p - 1) (by omega)
  exact sum_eq_zero_of_diff_pow h2

/-- The functions of two labels of degree less than `a` in each of them that pair to zero with all
products of functions of degree less than `a`. -/
structure InTwoLabelKernel (a : ℕ) (F : ZMod p → ZMod p → ZMod p) : Prop where
  left : ∀ y, (diff ^ a) (fun x => F x y) = 0
  right : ∀ x, (diff ^ a) (fun y => F x y) = 0
  pairing : ∀ R S : ZMod p → ZMod p, (diff ^ a) R = 0 → (diff ^ a) S = 0 →
    ∑ x, ∑ y, carry (-1) x y * ((x - y + 1) * F x y * (R x * S y)) = 0

theorem InTwoLabelKernel.sum_carry_eq_zero {a : ℕ} (hp : p = 2 * a + 1)
    {F : ZMod p → ZMod p → ZMod p} (hF : InTwoLabelKernel a F) {R S : ZMod p → ZMod p}
    (hR : (diff ^ a) R = 0) (hS : (diff ^ a) S = 0) (u : ZMod p) :
    ∑ x, ∑ y, carry u x y * ((x - y + 1) * F x y * (R x * S y)) = 0 := by
  rw [← hF.pairing R S hR hS]
  refine sum_carry_eq (fun y => ?_) (fun x => ?_) _ _
  · have h := sum_affine_mul_eq_zero hp (diff_pow_two_affine 1 (1 - y)) (hF.left y) hR
    rw [← mul_eq_zero_of_left h (S y), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  · have h := sum_affine_mul_eq_zero hp (diff_pow_two_affine (-1) (1 + x)) (hF.right x) hS
    rw [← mul_eq_zero_of_left h (R x), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem InTwoLabelKernel.shift_sub {a : ℕ} (hp : p = 2 * a + 1) {F : ZMod p → ZMod p → ZMod p}
    (hF : InTwoLabelKernel a F) : InTwoLabelKernel a ((twoLabelShift p - 1) F) where
  left y := by
    have h := diff_pow_translate (fun x => F x (y + 1)) a
    rw [hF.left, map_zero] at h
    have h1 := map_sub (diff ^ a) (translate fun x => F x (y + 1)) (fun x => F x y)
    rw [h, hF.left, sub_zero] at h1
    exact h1
  right x := by
    have h := diff_pow_translate (fun y => F (x + 1) y) a
    rw [hF.right, map_zero] at h
    have h1 := map_sub (diff ^ a) (translate fun y => F (x + 1) y) (fun y => F x y)
    rw [h, hF.right, sub_zero] at h1
    exact h1
  pairing R S hR hS := by
    have hshift : ∀ {f : ZMod p → ZMod p}, (diff ^ a) f = 0 →
        (diff ^ a) (fun x => f (x - 1)) = 0 := by
      intro f hf
      have h1 := diff_pow_translate (fun x => f (x - 1)) a
      have h2 : translate (fun x => f (x - 1)) = f := by ext x; simp
      rw [h2, hf] at h1
      ext x
      have := congrFun h1 (x - 1)
      simpa using this.symm
    have h1 := hF.sum_carry_eq_zero hp (hshift hR) (hshift hS) 0
    rw [← sum_sum_add_one] at h1
    have h2 := hF.pairing R S hR hS
    have h4 := congrArg₂ (· - ·) h1 h2
    simp only [sub_zero] at h4
    rw [← Finset.sum_sub_distrib] at h4
    refine Eq.trans ?_ h4
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h3 : carry 0 (x + 1) (y + 1) = carry (-1) x y := by
      rw [← carry_add_one (-1) x y]; congr 1; ring
    simp only [h3, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply,
      twoLabelShift_apply, add_sub_cancel_right]
    ring

theorem InTwoLabelKernel.eq_zero_of_shift {a : ℕ} (hp : p = 2 * a + 1)
    {F : ZMod p → ZMod p → ZMod p} (hF : InTwoLabelKernel a F)
    (hinv : (twoLabelShift p - 1) F = 0) :
    F = 0 := by
  have ha : 1 ≤ a := by have := (Fact.out : p.Prime).two_le; omega
  have h0 : twoLabelShift p F = F := sub_eq_zero.1 hinv
  set f : ZMod p → ZMod p := fun t => F t 0 with hf
  have hFf : ∀ x y, F x y = f (x - y) := fun x y => by
    have h1 : ∀ k : ℕ, (twoLabelShift p ^ k) F = F := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, mul_apply_eq_comp, h0, ih]
    have h2 := twoLabelShift_pow_apply y.val F (x - y) 0
    rw [h1, ZMod.natCast_zmod_val, sub_add_cancel, zero_add] at h2
    exact h2.symm
  have hcast : ∀ m n : ℕ, m < p → n < m → ((m : ZMod p) - n) ≠ 0 := fun m n hm hn => by
    rw [← Nat.cast_sub hn.le, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have key : ∀ i : ℕ, i < a → f ((a + (a - 1 - i) : ℕ) : ZMod p) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi
    set j := a - 1 - i with hj
    have hvan : ∀ t : ℕ, a + j < t → t < p - 1 → f (t : ZMod p) = 0 := fun t h1 h2 => by
      have := ih (2 * a - 1 - t) (by omega) (by omega)
      rwa [show a + (a - 1 - (2 * a - 1 - t)) = t by omega] at this
    set R : ZMod p → ZMod p := fun x => ∏ i ∈ Finset.range (a - 1), (1 * x + -(i : ZMod p)) with hR
    set S : ZMod p → ZMod p := fun y => ∏ i ∈ Finset.range j, (-1 * y + (-1 - (i : ZMod p))) with hS
    have hR0 : (diff ^ a) R = 0 :=
      diff_pow_eq_zero_of_le (diff_pow_prod_affine _ _ (a - 1)) (by omega)
    have hS0 : (diff ^ a) S = 0 :=
      diff_pow_eq_zero_of_le (diff_pow_prod_affine _ _ j) (by omega)
    have h := hF.pairing R S hR0 hS0
    set x0 : ZMod p := ((a - 1 : ℕ) : ZMod p) with hx0
    set y0 : ZMod p := ((p - 1 - j : ℕ) : ZMod p) with hy0
    have vx0 : x0.val = a - 1 := ZMod.val_cast_of_lt (by omega)
    have vy0 : y0.val = p - 1 - j := ZMod.val_cast_of_lt (by omega)
    -- the difference `x - y` as a natural number
    have hdiff : ∀ x y : ZMod p, x - y = ((x.val + (p - 1 - y.val) + 1 : ℕ) : ZMod p) := by
      intro x y
      have hy := y.val_lt
      rw [Nat.cast_succ, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp; ring
    have hzero : ∀ x y : ZMod p, (x, y) ≠ (x0, y0) →
        carry (-1) x y * ((x - y + 1) * F x y * (R x * S y)) = 0 := by
      intro x y hxy
      rw [carry_neg_one]
      split_ifs with hlt
      swap
      · rw [zero_mul]
      have hy := y.val_lt
      rcases lt_or_ge x.val (a - 1) with hx1 | hx1
      · have : R x = 0 := Finset.prod_eq_zero (Finset.mem_range.2 hx1) (by simp)
        rw [this]; ring
      rcases lt_or_ge (p - 1 - y.val) j with hy1 | hy1
      · have : S y = 0 := Finset.prod_eq_zero (Finset.mem_range.2 hy1) (by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp)
        rw [this]; ring
      have hne : a + j < x.val + (p - 1 - y.val) + 1 := by
        by_contra hcon
        apply hxy
        have e1 : x.val = a - 1 := by omega
        have e2 : y.val = p - 1 - j := by omega
        rw [hx0, hy0, ← e1, ← e2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rcases eq_or_ne (x.val + (p - 1 - y.val) + 1) (p - 1) with ht | ht
      · have : x - y + 1 = 0 := by
          rw [hdiff, ht, Nat.cast_sub (by omega)]; simp
        rw [this]; ring
      · rw [hFf, hdiff, hvan _ hne (by omega)]; ring
    rw [Fintype.sum_eq_single x0 fun x hx => Finset.sum_eq_zero fun y _ =>
        hzero x y fun hh => hx (Prod.ext_iff.1 hh).1,
      Fintype.sum_eq_single y0 fun y hy => hzero x0 y fun hh => hy (Prod.ext_iff.1 hh).2,
      carry_neg_one, vx0, vy0, ite_eq_left (by omega), one_mul, hFf, hdiff, vx0, vy0] at h
    have e : a - 1 + (p - 1 - (p - 1 - j)) + 1 = a + j := by omega
    rw [e] at h
    have n1 : ((a + j : ℕ) : ZMod p) + 1 ≠ 0 := by
      have := hcast (a + j + 1) 0 (by omega) (by omega)
      simpa using this
    have n2 : R x0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => by
      have := hcast (a - 1) i (by omega) (Finset.mem_range.1 hi)
      rw [one_mul, ← sub_eq_add_neg]; exact this
    have n3 : S y0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => by
      have := hcast j i (by omega) (Finset.mem_range.1 hi)
      have h2 : -1 * y0 + (-1 - (i : ZMod p)) = (j : ZMod p) - i := by
        rw [hy0, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp; ring
      rw [h2]; exact this
    rcases mul_eq_zero.1 h with h | h
    · exact (mul_eq_zero.1 h).resolve_left n1
    · exact absurd h (mul_ne_zero n2 n3)
  have hf0 : f = 0 := by
    refine eq_zero_of_diff_pow (hF.left 0) (a : ZMod p) fun i hi => ?_
    have := key (a - 1 - i) (by omega)
    rwa [show a + (a - 1 - (a - 1 - i)) = a + i by omega, Nat.cast_add] at this
  ext x y
  rw [hFf, hf0]; rfl

/-- The two-label form is nondegenerate: a function of degree less than `a` in each of the two
labels that pairs to zero with all products of functions of degree less than `a` is zero. -/
theorem eq_zero_of_two_label_form {a : ℕ} (hp : p = 2 * a + 1) {F : ZMod p → ZMod p → ZMod p}
    (hF : InTwoLabelKernel a F) : F = 0 := by
  have hker : ∀ k : ℕ, InTwoLabelKernel a (((twoLabelShift p - 1) ^ k) F) := fun k => by
    induction k with
    | zero => exact hF
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact ih.shift_sub hp
  have hnil : ((twoLabelShift p - 1) ^ p) F = 0 := by
    have h : twoLabelShift p ^ p = 1 := by
      refine LinearMap.ext fun F => funext fun x => funext fun y => ?_
      rw [twoLabelShift_pow_apply]; simp
    rw [sub_one_pow_eq_zero h, LinearMap.zero_apply]
  have hdown : ∀ k : ℕ, k ≤ p → ((twoLabelShift p - 1) ^ (p - k)) F = 0 := fun k => by
    induction k with
    | zero => exact fun _ => hnil
    | succ k ih =>
      intro hk
      refine (hker _).eq_zero_of_shift hp ?_
      rw [← mul_apply_eq_comp, ← pow_succ', show p - (k + 1) + 1 = p - k by omega]
      exact ih (by omega)
  simpa using hdown p le_rfl

end TopComb.TverbergNumbers

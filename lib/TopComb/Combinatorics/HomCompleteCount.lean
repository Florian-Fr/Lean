module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.Option
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The numbers of spheres of the Hom complexes of complete graphs

For `1 ≤ m ≤ n` the complex `Hom(K_m, K_n)` is homotopy equivalent to a wedge of spheres of
dimension `n - m`. This file contains the arithmetic of the number `f(m, n)` of these spheres and of
the Euler characteristic `χ(m, n) = 1 + (-1)^(n - m) f(m, n)`; the topological statements are in
`TopComb.Hom.Complete`.

* `homCompleteCount m n`: the number `f(m, n)`, defined by the recurrence
  `f(m, n) = m f(m - 1, n - 1) + (m - 1) f(m, n - 1)` for `n > m` and by `f(n, n) = n! - 1` and
  `f(m, n) = 0` for `m > n`; it is positive exactly for `2 ≤ m ≤ n` (`homCompleteCount_pos_iff`).
* `homCompleteEuler m n`: the number `χ(m, n)`, defined by the recurrence
  `χ(m, n) = m χ(m - 1, n - 1) - (m - 1) χ(m, n - 1)`; `homCompleteEuler_eq` is the relation with
  `f(m, n)`, and `homCompleteEuler_eq_sum` the formula `χ(m, n) = ∑ₖ (-1)^k C(m, k) (1 - k)^n`.
* `sum_neg_one_pow_coveringMaps`: `χ(m, n)` is a signed number of families of `m` disjoint nonempty
  subsets of a set with `n` elements, encoded by maps to `Option (Fin m)`.
* `stirlingSeries k`: the generating function `∑_{n ≥ k} S(n, k) x^n` of the Stirling numbers of the
  second kind, with `stirlingSeries_mul_prod`: it is `x^k / ((1 - x)(1 - 2x) ⋯ (1 - kx))`.
* `homCompleteSeries m`: the generating function `F_m(x) = ∑_{n ≥ 1} f(m, n) x^n`, with
  `homCompleteSeries_eq`: `(1 + x) F_m(x) = m! x SF_{m-1}(x) - x^m`.
* `homCompleteCount_eq_sum_stirling`, `homCompleteCount_eq_sum_choose`: the two closed formulas.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 19.11 with the
  displays (19.3)–(19.7), pp. 332–333.
-/

@[expose] public section

open Finset
open scoped Nat
open Nat (stirlingSecond stirlingSecond_succ_succ stirlingSecond_self stirlingSecond_eq_zero_of_lt)

namespace TopComb

/-! ### The two families of numbers -/

/-- The number `f(m, n)` of spheres in the wedge `Hom(K_m, K_n)`: it is `0` for `m > n`, `n! - 1`
for `m = n ≥ 1`, and `f(m, n) = m f(m - 1, n - 1) + (m - 1) f(m, n - 1)` for `n > m ≥ 1`. -/
def homCompleteCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | m + 1, n + 1 =>
    if n < m then 0 else if n = m then (m + 1)! - 1
    else (m + 1) * homCompleteCount m n + m * homCompleteCount (m + 1) n

/-- The Euler characteristic `χ(m, n)` of `Hom(K_m, K_n)`, defined by the recurrence
`χ(m, n) = m χ(m - 1, n - 1) - (m - 1) χ(m, n - 1)`, with the value `1` for `m = 0` and `0` for
`m > n = 0`. -/
def homCompleteEuler : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, n + 1 => (m + 1) * homCompleteEuler m n - m * homCompleteEuler (m + 1) n

/-- `f(0, n) = 0`. -/
@[simp] theorem homCompleteCount_zero_left (n : ℕ) : homCompleteCount 0 n = 0 := by
  cases n <;> rfl

/-- `f(m, 0) = 0`. -/
@[simp] theorem homCompleteCount_zero_right (m : ℕ) : homCompleteCount m 0 = 0 := by
  cases m <;> rfl

/-- `f(m, n) = 0` for `m > n`. -/
theorem homCompleteCount_of_lt {m n : ℕ} (h : n < m) : homCompleteCount m n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  cases n with
  | zero => rfl
  | succ n =>
    rw [homCompleteCount]
    exact ite_eq_left (by omega)

/-- `f(n, n) = n! - 1`. -/
theorem homCompleteCount_self (n : ℕ) : homCompleteCount n n = (n)! - 1 := by
  cases n with
  | zero => rfl
  | succ n => rw [homCompleteCount, ite_eq_right (lt_irrefl n), ite_eq_left rfl]

/-- **The recurrence** `f(m, n) = m f(m - 1, n - 1) + (m - 1) f(m, n - 1)` for `n > m ≥ 1`, with
shifted indices. -/
theorem homCompleteCount_succ_succ {m n : ℕ} (h : m < n) : homCompleteCount (m + 1) (n + 1) =
    (m + 1) * homCompleteCount m n + m * homCompleteCount (m + 1) n := by
  rw [homCompleteCount, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The recurrence** `f(m, n) = m f(m - 1, n - 1) + (m - 1) f(m, n - 1)` for `n > m ≥ 1`. -/
theorem homCompleteCount_rec {m n : ℕ} (hm : 1 ≤ m) (h : m < n) : homCompleteCount m n =
    m * homCompleteCount (m - 1) (n - 1) + (m - 1) * homCompleteCount m (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (hm.trans h.le)
  exact homCompleteCount_succ_succ (by omega)

/-- `f(1, n) = 0`. -/
@[simp] theorem homCompleteCount_one_left (n : ℕ) : homCompleteCount 1 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rfl
    · rw [homCompleteCount_succ_succ h, ih]
      simp

/-- `f(2, n) = 1` for `n ≥ 2`. -/
theorem homCompleteCount_two_left {n : ℕ} (hn : 2 ≤ n) : homCompleteCount 2 n = 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [homCompleteCount_succ_succ (by omega), ih]
    simp

/-- There is at least one sphere exactly for `2 ≤ m ≤ n`. -/
theorem homCompleteCount_pos_iff {m n : ℕ} : 0 < homCompleteCount m n ↔ 2 ≤ m ∧ m ≤ n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hm
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · simp at h
      · simp at h
    · by_contra hm
      rw [homCompleteCount_of_lt (by omega)] at h
      exact lt_irrefl _ h
  · rintro ⟨hm, hn⟩
    induction n, hn using Nat.le_induction with
    | base =>
      rw [homCompleteCount_self]
      have := Nat.self_le_factorial m
      omega
    | succ n hn ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [homCompleteCount_succ_succ (by omega)]
      exact Nat.add_pos_right _ (Nat.mul_pos (by omega) ih)

/-- `χ(0, n) = 1`. -/
@[simp] theorem homCompleteEuler_zero_left (n : ℕ) : homCompleteEuler 0 n = 1 := by
  cases n <;> rfl

/-- `χ(m, 0) = 0` for `m ≥ 1`. -/
@[simp] theorem homCompleteEuler_succ_zero (m : ℕ) : homCompleteEuler (m + 1) 0 = 0 := rfl

/-- **The recurrence for the Euler characteristic**, with shifted indices. -/
theorem homCompleteEuler_succ_succ (m n : ℕ) : homCompleteEuler (m + 1) (n + 1) =
    (m + 1) * homCompleteEuler m n - m * homCompleteEuler (m + 1) n := rfl

/-- `χ(m, n) = 0` for `m > n`. -/
theorem homCompleteEuler_of_lt {m n : ℕ} (h : n < m) : homCompleteEuler m n = 0 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rfl
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [homCompleteEuler_succ_succ, ih (by omega), ih (by omega)]
    ring

/-- `χ(n, n) = n!`. -/
theorem homCompleteEuler_self (n : ℕ) : homCompleteEuler n n = (n)! := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [homCompleteEuler_succ_succ, ih, homCompleteEuler_of_lt (Nat.lt_succ_self n),
      Nat.factorial_succ]
    push_cast
    ring

/-- `χ(1, n) = 1` for `n ≥ 1`. -/
theorem homCompleteEuler_one_left {n : ℕ} (hn : 1 ≤ n) : homCompleteEuler 1 n = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [homCompleteEuler_succ_succ]
  simp

/-- **The Euler characteristic and the number of spheres**: `χ(m, n) = 1 + (-1)^(n - m) f(m, n)`
for `n ≥ m`. -/
theorem homCompleteEuler_eq {m n : ℕ} (h : m ≤ n) :
    homCompleteEuler m n = 1 + (-1) ^ (n - m) * homCompleteCount m n := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ n ih =>
    rcases m with - | m
    · simp
    · rcases h.eq_or_lt with h | h
      · obtain rfl : m = n := by omega
        rw [homCompleteEuler_self, homCompleteCount_self,
          Nat.cast_sub (Nat.succ_le_of_lt (Nat.factorial_pos _))]
        simp
      · rw [homCompleteEuler_succ_succ, homCompleteCount_succ_succ (by omega), ih (by omega),
          ih (by omega), show n + 1 - (m + 1) = n - (m + 1) + 1 by omega,
          show n - m = n - (m + 1) + 1 by omega]
        push_cast
        ring

/-- `f(m, n) = (-1)^(m + n) (χ(m, n) - 1)` for `n ≥ m`. -/
theorem homCompleteCount_eq {m n : ℕ} (h : m ≤ n) :
    (homCompleteCount m n : ℤ) = (-1) ^ (m + n) * (homCompleteEuler m n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [homCompleteEuler_eq h, Nat.add_sub_cancel_left, add_sub_cancel_left, ← mul_assoc, ← pow_add,
    Even.neg_one_pow (α := ℤ) ⟨m + d, by ring⟩, one_mul]

/-- `χ(m, n) = ∑ₖ (-1)^k C(m, k) (1 - k)^n`, for all `m` and `n`. -/
theorem homCompleteEuler_eq_sum (m n : ℕ) :
    homCompleteEuler m n = ∑ k ∈ range (m + 1), (-1) ^ k * (m.choose k : ℤ) * (1 - k) ^ n := by
  induction n generalizing m with
  | zero =>
    rcases m with - | m
    · simp
    · have := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero m)
      simpa using this.symm
  | succ n ih =>
    rcases m with - | m
    · simp
    · have h : ((m : ℤ) + 1) * homCompleteEuler m n =
          ∑ k ∈ range (m + 2), (-1) ^ k * ((m + 1 - k) * ((m + 1).choose k : ℤ)) * (1 - k) ^ n := by
        rw [sum_range_succ, ih, mul_sum]
        push_cast
        rw [sub_self, zero_mul, mul_zero, zero_mul, add_zero]
        refine sum_congr rfl fun k hk => ?_
        have h₁ : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
        have h₂ := Nat.add_one_mul_choose_eq m k
        have h₃ := Nat.choose_succ_right_eq (m + 1) k
        have h₄ : ((m + 1 - k : ℕ) : ℤ) = (m : ℤ) + 1 - k := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        have h₅ : ((m : ℤ) + 1) * (m.choose k : ℤ) =
            ((m : ℤ) + 1 - k) * ((m + 1).choose k : ℤ) := by
          rw [← h₄]
          exact_mod_cast h₂.trans (h₃.trans (mul_comm _ _))
        linear_combination (-1) ^ k * (1 - (k : ℤ)) ^ n * h₅
      rw [homCompleteEuler_succ_succ, h, ih (m + 1), mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring

/-! ### Signed numbers of families of disjoint sets -/

/-- Maps `g : W → Option V` describe families of disjoint subsets of `W` indexed by `V`; the sets
are nonempty if every `some v` is a value of `g`. The number of these maps, with the sign given by
the number of elements of `W` that belong to the sets, is `(-1)^m χ(m, n)`. -/
theorem sum_neg_one_pow_coveringMaps (V W : Type*) [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] : ∑ g : W → Option V with (∀ v, ∃ w, g w = some v),
      (-1 : ℤ) ^ #{w | g w ≠ none} =
      (-1) ^ Fintype.card V * homCompleteEuler (Fintype.card V) (Fintype.card W) := by
  let c (S : Finset V) (o : Option V) : ℤ := o.elim 1 fun v => if v ∈ S then 0 else -1
  have hc (S : Finset V) : ∑ o, c S o = 1 - ((Fintype.card V - #S : ℕ) : ℤ) := by
    have h : ∑ v, (if v ∈ S then (0 : ℤ) else -1) = -((Fintype.card V - #S : ℕ) : ℤ) := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
      rw [sum_congr rfl fun v hv => ite_eq_left (mem_filter.1 hv).2,
        sum_congr rfl fun v hv => ite_eq_right (mem_filter.1 hv).2, sum_const_zero, zero_add,
        sum_const, ← card_compl, nsmul_eq_mul, mul_neg_one]
      congr 3
      ext v
      simp
    rw [Fintype.sum_option]
    exact congrArg (1 + ·) h
  -- the sign of a map, multiplied by the indicator of the maps that avoid `S`
  have hprod (S : Finset V) (g : W → Option V) : ∏ w, c S (g w) =
      if ∀ v ∈ S, ∀ w, g w ≠ some v then (-1 : ℤ) ^ #{w | g w ≠ none} else 0 := by
    split_ifs with h
    · rw [← prod_const, prod_filter]
      refine prod_congr rfl fun w _ => ?_
      rcases hw : g w with - | v
      · simp [c]
      · have : v ∉ S := fun hv => h v hv w hw
        simp [c, this]
    · push Not at h
      obtain ⟨v, hv, w, hw⟩ := h
      exact prod_eq_zero (mem_univ w) (by simp [c, hw, hv])
  have hincl (g : W → Option V) : (if ∀ v, ∃ w, g w = some v then (1 : ℤ) else 0) =
      ∑ S : Finset V, (-1) ^ #S * if ∀ v ∈ S, ∀ w, g w ≠ some v then 1 else 0 := by
    have h : (if ∀ v, ∃ w, g w = some v then (1 : ℤ) else 0) =
        ∏ v, (1 - if ∀ w, g w ≠ some v then (1 : ℤ) else 0) := by
      split_ifs with h
      · refine (prod_eq_one fun v _ => ?_).symm
        rw [ite_eq_right fun h' => (h v).elim h', sub_zero]
      · push Not at h
        obtain ⟨v, hv⟩ := h
        exact (prod_eq_zero (mem_univ v) (by rw [ite_eq_left hv, sub_self])).symm
    simp only [h, sub_eq_add_neg]
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_neg, prod_ite_zero, prod_const_one]
    congr
  calc ∑ g : W → Option V with (∀ v, ∃ w, g w = some v), (-1 : ℤ) ^ #{w | g w ≠ none}
      = ∑ g : W → Option V, ∑ S : Finset V, (-1) ^ #S * ∏ w, c S (g w) := by
        rw [sum_filter]
        refine sum_congr rfl fun g _ => ?_
        rw [← mul_boole, hincl, mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [hprod]
        split_ifs <;> ring
    _ = ∑ S : Finset V, (-1 : ℤ) ^ #S *
          (1 - ((Fintype.card V - #S : ℕ) : ℤ)) ^ Fintype.card W := by
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← mul_sum, ← hc S, ← Fintype.piFinset_univ, ← prod_univ_sum, prod_const, card_univ]
    _ = ∑ k ∈ range (Fintype.card V + 1), (Fintype.card V).choose k *
          ((-1 : ℤ) ^ k * (1 - ((Fintype.card V - k : ℕ) : ℤ)) ^ Fintype.card W) := by
        rw [← powerset_univ, sum_powerset_apply_card (fun k => (-1 : ℤ) ^ k *
          (1 - ((Fintype.card V - k : ℕ) : ℤ)) ^ Fintype.card W), card_univ]
        exact sum_congr rfl fun k _ => nsmul_eq_mul _ _
    _ = _ := by
        rw [homCompleteEuler_eq_sum, mul_sum, ← sum_range_reflect]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ Fintype.card V := by simpa [Nat.lt_succ_iff] using hk
        rw [show Fintype.card V + 1 - 1 - k = Fintype.card V - k by omega, Nat.choose_symm hk',
          Nat.sub_sub_self hk']
        have h : (-1 : ℤ) ^ (Fintype.card V - k) = (-1) ^ Fintype.card V * (-1) ^ k := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk'
          rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← pow_add,
            Even.neg_one_pow (α := ℤ) ⟨k, rfl⟩, one_mul]
        rw [h]
        ring

/-! ### The generating functions -/

open PowerSeries

/-- The generating function `SF_k(x) = ∑_{n ≥ k} S(n, k) x^n` of the Stirling numbers of the second
kind. -/
noncomputable def stirlingSeries (k : ℕ) : ℤ⟦X⟧ := mk fun n => (stirlingSecond n k : ℤ)

/-- The coefficients of `SF_k` are the Stirling numbers `S(n, k)`. -/
@[simp] theorem coeff_stirlingSeries (k n : ℕ) :
    coeff n (stirlingSeries k) = stirlingSecond n k := coeff_mk _ _

/-- `SF_0 = 1`. -/
@[simp] theorem stirlingSeries_zero : stirlingSeries 0 = 1 := by
  ext n
  rw [coeff_stirlingSeries, coeff_one]
  cases n <;> simp

/-- `(1 - (k + 1) x) SF_{k+1}(x) = x SF_k(x)`. -/
theorem stirlingSeries_succ (k : ℕ) :
    stirlingSeries (k + 1) * (1 - (k + 1 : ℤ⟦X⟧) * X) = X * stirlingSeries k := by
  have h : stirlingSeries (k + 1) * (1 - (k + 1 : ℤ⟦X⟧) * X) =
      stirlingSeries (k + 1) - C (k + 1 : ℤ) * (stirlingSeries (k + 1) * X) := by
    simp only [map_add, map_natCast, map_one]
    ring
  ext n
  rw [h, map_sub, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_mul_X, coeff_succ_X_mul]
    simp only [coeff_stirlingSeries, stirlingSecond_succ_succ]
    push_cast
    ring

/-- **The generating function of the Stirling numbers of the second kind**:
`SF_k(x) (1 - x)(1 - 2x) ⋯ (1 - kx) = x^k`. -/
theorem stirlingSeries_mul_prod (k : ℕ) :
    stirlingSeries k * ∏ i ∈ range k, (1 - (i + 1 : ℤ⟦X⟧) * X) = X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm (∏ i ∈ range k, _), ← mul_assoc, stirlingSeries_succ, mul_assoc,
      ih, _root_.pow_succ']

/-- The generating function `F_m(x) = ∑_{n ≥ 1} f(m, n) x^n`. -/
noncomputable def homCompleteSeries (m : ℕ) : ℤ⟦X⟧ := mk fun n => (homCompleteCount m n : ℤ)

/-- The coefficients of `F_m` are the numbers `f(m, n)`. -/
@[simp] theorem coeff_homCompleteSeries (m n : ℕ) :
    coeff n (homCompleteSeries m) = homCompleteCount m n := coeff_mk _ _

/-- The differences of the Euler characteristics are Stirling numbers:
`χ(m, n + 1) - χ(m, n) = (-1)^(m + n + 1) m! S(n, m - 1)` for `m ≥ 1`. -/
theorem homCompleteEuler_succ_sub (m n : ℕ) :
    homCompleteEuler (m + 1) (n + 1) - homCompleteEuler (m + 1) n =
      (-1) ^ (m + n) * ((m + 1)! * stirlingSecond n m) := by
  induction n generalizing m with
  | zero =>
    rw [homCompleteEuler_succ_succ]
    rcases m with - | m <;> simp
  | succ n ih =>
    rcases m with - | m
    · rw [homCompleteEuler_one_left (by omega), homCompleteEuler_one_left (by omega)]
      simp
    · have h₁ := ih m
      have h₂ := ih (m + 1)
      rw [homCompleteEuler_succ_succ (m + 1) (n + 1), homCompleteEuler_succ_succ (m + 1) n,
        stirlingSecond_succ_succ]
      rw [homCompleteEuler_succ_succ (m + 1) n] at h₂
      have h₃ : ((m + 1 + 1)! : ℤ) = (m + 2) * (m + 1)! := by
        rw [Nat.factorial_succ (m + 1)]
        push_cast
        ring
      rw [h₃] at h₂ ⊢
      push_cast at h₁ h₂ ⊢
      linear_combination ((m : ℤ) + 2) * h₁ - ((m : ℤ) + 1) * h₂

/-- `f(m, n) + f(m, n - 1) = m! S(n - 1, m - 1) - δ_{m, n}` for `m, n ≥ 1`, with shifted indices. -/
theorem homCompleteCount_add (m n : ℕ) :
    (homCompleteCount (m + 1) (n + 1) : ℤ) + homCompleteCount (m + 1) n =
      (m + 1)! * stirlingSecond n m - if n = m then 1 else 0 := by
  have h := homCompleteEuler_succ_sub m n
  rcases lt_trichotomy n m with hn | rfl | hn
  · rw [homCompleteCount_of_lt (by omega), homCompleteCount_of_lt (by omega),
      stirlingSecond_eq_zero_of_lt hn, ite_eq_right hn.ne]
    simp
  · rw [homCompleteCount_of_lt (Nat.lt_succ_self n), homCompleteCount_self, stirlingSecond_self,
      ite_eq_left rfl, Nat.cast_sub (Nat.succ_le_of_lt (Nat.factorial_pos _))]
    simp
  · rw [homCompleteCount_eq (by omega), homCompleteCount_eq (by omega), ite_eq_right hn.ne']
    have h' : ((-1 : ℤ) ^ (m + n)) * (-1) ^ (m + n) = 1 := by
      rw [← pow_add, Even.neg_one_pow (α := ℤ) ⟨m + n, rfl⟩]
    rw [show m + 1 + (n + 1) = m + n + 2 by omega, show m + 1 + n = m + n + 1 by omega, pow_add,
      pow_succ]
    linear_combination (-1) ^ (m + n) * h + ((m + 1)! * stirlingSecond n m : ℤ) * h'

/-- **The generating function of the numbers of spheres**:
`(1 + x) F_m(x) = m! x SF_{m-1}(x) - x^m` for `m ≥ 1`. -/
theorem homCompleteSeries_eq {m : ℕ} (hm : 1 ≤ m) : (1 + X) * homCompleteSeries m =
    (m ! : ℤ⟦X⟧) * X * stirlingSeries (m - 1) - X ^ m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h : ((m + 1)! : ℤ⟦X⟧) * X * stirlingSeries (m + 1 - 1) =
      C ((m + 1)! : ℤ) * (X * stirlingSeries m) := by
    rw [Nat.add_sub_cancel, map_natCast, mul_assoc]
  rw [h, add_mul, one_mul]
  ext n
  rw [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [coeff_homCompleteSeries, coeff_stirlingSeries, Nat.add_right_cancel_iff]
    exact homCompleteCount_add m n

/-- `F_1 = 0`. -/
@[simp] theorem homCompleteSeries_one : homCompleteSeries 1 = 0 := by
  ext n
  simp

/-- `F_2(x) = x² / (1 - x)`. -/
theorem homCompleteSeries_two : homCompleteSeries 2 * (1 - X) = X ^ 2 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_X_pow, coeff_homCompleteSeries]
  rcases n with - | n
  · simp
  rw [coeff_succ_mul_X, coeff_homCompleteSeries]
  rcases lt_trichotomy n 1 with hn | rfl | hn
  · obtain rfl : n = 0 := by omega
    simp [homCompleteCount_of_lt]
  · rw [homCompleteCount_two_left le_rfl, homCompleteCount_of_lt (by omega)]
    simp
  · rw [homCompleteCount_two_left (by omega), homCompleteCount_two_left (by omega),
      ite_eq_right (by omega)]
    simp

/-! ### The closed formulas -/

/-- `χ(m, n) = m! ∑_{k = m}^{n} (-1)^(m + k) S(k - 1, m - 1)` for `m ≥ 1` and all `n`. -/
theorem homCompleteEuler_eq_sum_stirling {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : homCompleteEuler m n =
    m ! * ∑ k ∈ Icc m n, (-1) ^ (m + k) * (stirlingSecond (k - 1) (m - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n with
  | zero => simp
  | succ n ih =>
    have h := homCompleteEuler_succ_sub m n
    rcases lt_or_ge (n + 1) (m + 1) with hn | hn
    · rw [homCompleteEuler_of_lt hn, Icc_eq_empty (by omega), sum_empty, mul_zero]
    · rw [← insert_Icc_right_eq_Icc_add_one hn, sum_insert (by simp), mul_add, ← ih,
        Nat.add_sub_cancel, Nat.add_sub_cancel, show m + 1 + (n + 1) = m + n + 2 by omega, pow_add]
      linear_combination h

/-- **First closed formula**:
`f(m, n) = (-1)^(m + n + 1) + m! (-1)^n ∑_{k = m}^{n} (-1)^k S(k - 1, m - 1)` for `n ≥ m ≥ 1`. -/
theorem homCompleteCount_eq_sum_stirling {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    (homCompleteCount m n : ℤ) = (-1) ^ (m + n + 1) +
      m ! * (-1) ^ n * ∑ k ∈ Icc m n, (-1) ^ k * (stirlingSecond (k - 1) (m - 1) : ℤ) := by
  have h' : ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := by rw [← pow_add, Even.neg_one_pow (α := ℤ) ⟨m, rfl⟩]
  have hs : ∑ k ∈ Icc m n, (-1) ^ (m + k) * (stirlingSecond (k - 1) (m - 1) : ℤ) =
      (-1) ^ m * ∑ k ∈ Icc m n, (-1) ^ k * (stirlingSecond (k - 1) (m - 1) : ℤ) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [homCompleteCount_eq h, homCompleteEuler_eq_sum_stirling hm, hs, pow_succ, pow_add]
  linear_combination (m ! * (-1) ^ n *
    ∑ k ∈ Icc m n, (-1) ^ k * (stirlingSecond (k - 1) (m - 1) : ℤ)) * h'

/-- **Second closed formula**:
`f(m, n) = ∑_{k = 1}^{m - 1} (-1)^(m + k + 1) C(m, k + 1) k^n` for `n ≥ m ≥ 1`. -/
theorem homCompleteCount_eq_sum_choose {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    (homCompleteCount m n : ℤ) =
      ∑ k ∈ Icc 1 (m - 1), (-1) ^ (m + k + 1) * (m.choose (k + 1) : ℤ) * k ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn : n ≠ 0 := by omega
  rw [homCompleteCount_eq h, homCompleteEuler_eq_sum, sum_range_succ', sum_range_succ',
    Nat.add_sub_cancel]
  have hs : ∑ k ∈ Icc 1 m, (-1 : ℤ) ^ (m + 1 + k + 1) * ((m + 1).choose (k + 1) : ℤ) * k ^ n =
      ∑ k ∈ range m, (-1) ^ (m + 1 + n) * ((-1) ^ (k + 1 + 1) *
        ((m + 1).choose (k + 1 + 1) : ℤ) * (1 - ((k + 1 + 1 : ℕ) : ℤ)) ^ n) := by
    rw [range_eq_Ico, sum_Ico_add' (fun k => (-1 : ℤ) ^ (m + 1 + n) * ((-1) ^ (k + 1) *
        ((m + 1).choose (k + 1) : ℤ) * (1 - ((k + 1 : ℕ) : ℤ)) ^ n)) 0 m 1, zero_add,
      Ico_add_one_right_eq_Icc]
    refine sum_congr rfl fun k _ => ?_
    have h₁ : (1 - ((k + 1 : ℕ) : ℤ)) ^ n = (-1) ^ n * k ^ n := by
      rw [← mul_pow]
      push_cast
      ring
    have h₂ : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← pow_add, Even.neg_one_pow (α := ℤ) ⟨n, rfl⟩]
    rw [h₁, show m + 1 + k + 1 = m + 1 + (k + 1) by omega, pow_add, pow_add]
    linear_combination -((-1) ^ (m + 1) * (-1) ^ (k + 1) * ((m + 1).choose (k + 1) : ℤ) *
      k ^ n) * h₂
  rw [hs, ← mul_sum]
  simp [zero_pow hn]

end TopComb

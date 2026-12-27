module

public import Mathlib.Computability.Ackermann
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# The Ackermann hierarchy and the inverse Ackermann function

The hierarchy of functions `A_1(n) = 2 n` and `A_k(n) = A_{k-1} ∘ ⋯ ∘ A_{k-1} (1)`, with `n`
factors, for `k ≥ 2`, the diagonal function `A(n) = A_n(n)`, and its inverse
`α(n) = min {k ≥ 1 : A(k) ≥ n}`. The hierarchy is related to the two-argument Ackermann function
`ack` of Mathlib by the identity `A_k(n + 3) = ack (k + 1) n + 3` for `k ≥ 1`.

## Main definitions

* `TopComb.ackermannHierarchy k n`: the number `A_k(n)`, with `A_0(n) = n`.
* `TopComb.ackermannDiagonal n`: the number `A(n) = A_n(n)`.
* `TopComb.inverseAckermann n`: the number `α(n)`.

## Main results

* `TopComb.ackermannHierarchy_two`, `TopComb.ackermannHierarchy_three_succ`: `A_2(n) = 2 ^ n`, and
  `A_3(n)` is a tower of `n` twos.
* `TopComb.ackermannHierarchy_strictMono`, `TopComb.ackermannHierarchy_mono_left`: monotonicity.
* `TopComb.ackermannHierarchy_add_three`: the identity with `ack`.
* `TopComb.exists_forall_lt_ackermannDiagonal_of_primrec`: the function `A` eventually exceeds every
  primitive recursive function; `TopComb.not_primrec_ackermannDiagonal`.
* `TopComb.inverseAckermann_le_iff`: `α(n) ≤ k` if and only if `n ≤ A(k)`, for `k ≥ 1`.
* `TopComb.tendsto_inverseAckermann`: `α` tends to infinity.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.3.
-/

@[expose] public section

open Function Filter

namespace TopComb

variable {k l m n : ℕ}

/-! ### The hierarchy -/

/-- The Ackermann hierarchy: `A_1(n) = 2 n`, and `A_k(n)` for `k ≥ 2` is the value at `1` of the
`n`-fold iterate of `A_{k-1}`. For `k = 0` the function is the identity. -/
def ackermannHierarchy : ℕ → ℕ → ℕ
  | 0 => id
  | 1 => fun n => 2 * n
  | k + 2 => fun n => (ackermannHierarchy (k + 1))^[n] 1

@[simp]
theorem ackermannHierarchy_zero (n : ℕ) : ackermannHierarchy 0 n = n := rfl

@[simp]
theorem ackermannHierarchy_one (n : ℕ) : ackermannHierarchy 1 n = 2 * n := rfl

/-- `A_k(n)` is the `n`-fold iterate of `A_{k-1}` at `1`, for `k ≥ 2`. -/
theorem ackermannHierarchy_succ_eq_iterate (hk : 1 ≤ k) (n : ℕ) :
    ackermannHierarchy (k + 1) n = (ackermannHierarchy k)^[n] 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

theorem ackermannHierarchy_succ_zero (hk : 1 ≤ k) : ackermannHierarchy (k + 1) 0 = 1 := by
  rw [ackermannHierarchy_succ_eq_iterate hk, iterate_zero, id]

/-- The recursion `A_{k+1}(n+1) = A_k(A_{k+1}(n))` for `k ≥ 1`. -/
theorem ackermannHierarchy_succ_succ (hk : 1 ≤ k) (n : ℕ) :
    ackermannHierarchy (k + 1) (n + 1) = ackermannHierarchy k (ackermannHierarchy (k + 1) n) := by
  rw [ackermannHierarchy_succ_eq_iterate hk, ackermannHierarchy_succ_eq_iterate hk,
    iterate_succ_apply']

/-- `A_k(1) = 2` for `k ≥ 1`. -/
theorem ackermannHierarchy_apply_one (hk : 1 ≤ k) : ackermannHierarchy k 1 = 2 := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [ackermannHierarchy_succ_succ hk, ackermannHierarchy_succ_zero hk, ih]

/-- `A_k(2) = 4` for `k ≥ 1`. -/
theorem ackermannHierarchy_apply_two (hk : 1 ≤ k) : ackermannHierarchy k 2 = 4 := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ackermannHierarchy_succ_succ hk, ackermannHierarchy_apply_one (by omega), ih]

/-- `A_{k+1}(3) = A_k(4)` for `k ≥ 1`. -/
theorem ackermannHierarchy_succ_apply_three (hk : 1 ≤ k) :
    ackermannHierarchy (k + 1) 3 = ackermannHierarchy k 4 := by
  rw [ackermannHierarchy_succ_succ hk, ackermannHierarchy_apply_two (by omega)]

/-- `A_2(n) = 2 ^ n`. -/
theorem ackermannHierarchy_two (n : ℕ) : ackermannHierarchy 2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ackermannHierarchy_succ_succ le_rfl, ih, ackermannHierarchy_one, pow_succ, mul_comm]

/-- `A_3(n + 1) = 2 ^ A_3(n)`: together with `A_3(0) = 1` this says that `A_3(n)` is a tower of `n`
twos. -/
theorem ackermannHierarchy_three_succ (n : ℕ) :
    ackermannHierarchy 3 (n + 1) = 2 ^ ackermannHierarchy 3 n := by
  rw [ackermannHierarchy_succ_succ (by omega), ackermannHierarchy_two]

private theorem strictMono_and_lt (hk : 1 ≤ k) : StrictMono (ackermannHierarchy k) ∧
    ∀ n, 1 ≤ n → n < ackermannHierarchy k n := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun m n h => ?_, fun n hn => ?_⟩ <;> simp only [ackermannHierarchy_one] <;> omega
  | succ k hk ih =>
    have h1 : ∀ n, n < ackermannHierarchy (k + 1) n := by
      intro n
      induction n with
      | zero =>
        rw [ackermannHierarchy_succ_zero hk]
        exact one_pos
      | succ n ihn =>
        rw [ackermannHierarchy_succ_succ hk]
        exact Nat.lt_of_le_of_lt ihn (ih.2 _ (by omega))
    refine ⟨strictMono_nat_of_lt_succ fun n => ?_, fun n _ => h1 n⟩
    rw [ackermannHierarchy_succ_succ hk]
    exact ih.2 _ (Nat.zero_lt_of_lt (h1 n))

/-- The functions `A_k` are strictly increasing. -/
theorem ackermannHierarchy_strictMono (k : ℕ) : StrictMono (ackermannHierarchy k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact strictMono_id
  · exact (strictMono_and_lt hk).1

theorem ackermannHierarchy_mono_right (k : ℕ) : Monotone (ackermannHierarchy k) :=
  (ackermannHierarchy_strictMono k).monotone

/-- `n < A_k(n)` for `k, n ≥ 1`. -/
theorem lt_ackermannHierarchy (hk : 1 ≤ k) (hn : 1 ≤ n) : n < ackermannHierarchy k n :=
  (strictMono_and_lt hk).2 n hn

/-- `n ≤ A_k(n)`. -/
theorem le_ackermannHierarchy (k n : ℕ) : n ≤ ackermannHierarchy k n :=
  (ackermannHierarchy_strictMono k).le_apply

theorem ackermannHierarchy_pos (k : ℕ) (hn : 1 ≤ n) : 1 ≤ ackermannHierarchy k n :=
  hn.trans (le_ackermannHierarchy k n)

/-- `n < A_k(n)` for `k ≥ 2` and every `n`. -/
theorem lt_ackermannHierarchy_of_two_le (hk : 2 ≤ k) (n : ℕ) : n < ackermannHierarchy k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [ackermannHierarchy_succ_zero (by omega)]
    exact one_pos
  · exact lt_ackermannHierarchy (by omega) hn

/-- The numbers `A_k(n)` are monotone in `k`. -/
theorem ackermannHierarchy_mono_left (n : ℕ) : Monotone fun k => ackermannHierarchy k n := by
  refine monotone_nat_of_le_succ fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_ackermannHierarchy 1 n
  cases n with
  | zero =>
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      exact Nat.zero_le _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [ackermannHierarchy_succ_zero (by omega), ackermannHierarchy_succ_zero (by omega)]
  | succ n =>
    rw [ackermannHierarchy_succ_succ hk]
    exact ackermannHierarchy_mono_right k (lt_ackermannHierarchy_of_two_le (by omega) n)

@[gcongr]
theorem ackermannHierarchy_le_ackermannHierarchy (hk : k ≤ l) (hn : m ≤ n) :
    ackermannHierarchy k m ≤ ackermannHierarchy l n :=
  (ackermannHierarchy_mono_left m hk).trans (ackermannHierarchy_mono_right l hn)

/-- `2 n ≤ A_k(n)` for `k ≥ 1`. -/
theorem two_mul_le_ackermannHierarchy (hk : 1 ≤ k) (n : ℕ) : 2 * n ≤ ackermannHierarchy k n :=
  ackermannHierarchy_mono_left n hk

/-- `2 ^ n ≤ A_k(n)` for `k ≥ 2`. -/
theorem two_pow_le_ackermannHierarchy (hk : 2 ≤ k) (n : ℕ) : 2 ^ n ≤ ackermannHierarchy k n :=
  (ackermannHierarchy_two n).ge.trans (ackermannHierarchy_mono_left n hk)

/-- `2 A_k(n) ≤ A_k(n + 1)` for `k ≥ 2`. -/
theorem two_mul_ackermannHierarchy_le_succ (hk : 2 ≤ k) (n : ℕ) :
    2 * ackermannHierarchy k n ≤ ackermannHierarchy k (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [ackermannHierarchy_succ_succ (by omega)]
  exact two_mul_le_ackermannHierarchy (by omega) _

/-- The values `A_k(n)` for `k ≥ 2` are powers of `2`. -/
theorem exists_ackermannHierarchy_eq_two_pow (hk : 2 ≤ k) (n : ℕ) :
    ∃ j, ackermannHierarchy k n = 2 ^ j := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => exact ⟨n, ackermannHierarchy_two n⟩
  | succ k hk ih =>
    cases n with
    | zero => exact ⟨0, ackermannHierarchy_succ_zero (by omega)⟩
    | succ n =>
      rw [ackermannHierarchy_succ_succ (by omega)]
      exact ih _

/-- `k + 5 ≤ A_k(3)` for `k ≥ 1`. -/
theorem add_five_le_ackermannHierarchy_three (hk : 1 ≤ k) : k + 5 ≤ ackermannHierarchy k 3 := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [ackermannHierarchy_succ_apply_three hk]
    exact Nat.succ_le_of_lt (ih.trans_lt (ackermannHierarchy_strictMono k (by omega : 3 < 4)))

/-- `2 A_k(k) ≤ A_{k+1}(4)` for `k ≥ 1`: the function `A_{k+1}` at the constant argument `4` exceeds
twice the diagonal value. -/
theorem two_mul_ackermannHierarchy_self_le (hk : 1 ≤ k) :
    2 * ackermannHierarchy k k ≤ ackermannHierarchy (k + 1) 4 := by
  rw [ackermannHierarchy_succ_succ hk, ackermannHierarchy_succ_apply_three hk]
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    simp
  refine (two_mul_ackermannHierarchy_le_succ h k).trans (ackermannHierarchy_mono_right k ?_)
  have h1 := add_five_le_ackermannHierarchy_three hk
  have h2 := ackermannHierarchy_mono_right k (by omega : 3 ≤ 4)
  omega

/-- **Comparison with the function `ack` of Mathlib**: `A_k(n + 3) = ack (k + 1) n + 3` for
`k ≥ 1`. -/
theorem ackermannHierarchy_add_three (hk : 1 ≤ k) (n : ℕ) :
    ackermannHierarchy k (n + 3) = ack (k + 1) n + 3 := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    rw [ackermannHierarchy_one, ack_two]
    omega
  | succ k hk ih =>
    induction n with
    | zero => rw [zero_add, ackermannHierarchy_succ_apply_three hk, ack_succ_zero, ← ih 1]
    | succ n ihn =>
      rw [show n + 1 + 3 = n + 3 + 1 by omega, ackermannHierarchy_succ_succ hk, ihn, ih,
        ← ack_succ_succ]

/-! ### The diagonal function -/

/-- The one-argument Ackermann function `A(n) = A_n(n)`. -/
def ackermannDiagonal (n : ℕ) : ℕ := ackermannHierarchy n n

/-- The function `A` is strictly increasing. -/
theorem ackermannDiagonal_strictMono : StrictMono ackermannDiagonal := fun _ n h =>
  (ackermannHierarchy_mono_left _ h.le).trans_lt (ackermannHierarchy_strictMono n h)

theorem ackermannDiagonal_mono : Monotone ackermannDiagonal := ackermannDiagonal_strictMono.monotone

@[simp]
theorem ackermannDiagonal_zero : ackermannDiagonal 0 = 0 := rfl

@[simp]
theorem ackermannDiagonal_one : ackermannDiagonal 1 = 2 := rfl

@[simp]
theorem ackermannDiagonal_two : ackermannDiagonal 2 = 4 := rfl

@[simp]
theorem ackermannDiagonal_three : ackermannDiagonal 3 = 16 := by
  rw [ackermannDiagonal, ackermannHierarchy_three_succ, ackermannHierarchy_apply_two (by omega)]
  norm_num

/-- `A(4)` is a tower of `2 ^ 16` twos. -/
theorem ackermannDiagonal_four : ackermannDiagonal 4 = ackermannHierarchy 3 (2 ^ 16) := by
  rw [ackermannDiagonal, ackermannHierarchy_succ_succ (by omega),
    ackermannHierarchy_succ_apply_three (by omega), ackermannHierarchy_three_succ,
    ackermannHierarchy_three_succ, ackermannHierarchy_apply_two (by omega)]
  norm_num

theorem le_ackermannDiagonal (n : ℕ) : n ≤ ackermannDiagonal n := le_ackermannHierarchy n n

/-- `A(n + 3) = ack (n + 4) n + 3`. -/
theorem ackermannDiagonal_add_three (n : ℕ) : ackermannDiagonal (n + 3) = ack (n + 4) n + 3 :=
  ackermannHierarchy_add_three (by omega) n

/-- `ack n n < A(n + 3)`. -/
theorem ack_self_lt_ackermannDiagonal (n : ℕ) : ack n n < ackermannDiagonal (n + 3) := by
  rw [ackermannDiagonal_add_three]
  have := ack_mono_left n (by omega : n ≤ n + 4)
  simp only at this
  omega

/-- `A(n) ≤ ack (n + 1) (n + 1)`. -/
theorem ackermannDiagonal_le_ack (n : ℕ) : ackermannDiagonal n ≤ ack (n + 1) (n + 1) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [ackermannDiagonal_add_three]
    have h1 : ∀ i, ack (n + 4) n + i ≤ ack (n + 4) (n + i) := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact ih.trans_lt (ack_strictMono_right _ (Nat.lt_succ_self _))
    exact (h1 3).trans (ack_mono_right _ (by omega))

/-- **The function `A` eventually exceeds every primitive recursive function.** -/
theorem exists_forall_lt_ackermannDiagonal_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ N, ∀ n, N ≤ n → f n < ackermannDiagonal n := by
  have h1 : Primrec fun n => f (n + 3) :=
    hf.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.succ))
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec (Primrec.nat_iff.1 h1)
  refine ⟨m + 3, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  rw [ackermannDiagonal_add_three]
  exact (hm n).trans_le ((ack_mono_left n (by omega : m ≤ n + 4)).trans (Nat.le_add_right _ _))

/-- The function `A` is not primitive recursive. -/
theorem not_primrec_ackermannDiagonal : ¬ Primrec ackermannDiagonal := fun h => by
  obtain ⟨N, hN⟩ := exists_forall_lt_ackermannDiagonal_of_primrec h
  exact (hN N le_rfl).false

/-! ### The inverse function -/

theorem exists_le_ackermannDiagonal (n : ℕ) : ∃ k, 1 ≤ k ∧ n ≤ ackermannDiagonal k :=
  ⟨n + 1, by omega, (Nat.le_succ n).trans (le_ackermannDiagonal _)⟩

/-- The inverse Ackermann function `α(n) = min {k ≥ 1 : A(k) ≥ n}`. -/
def inverseAckermann (n : ℕ) : ℕ := Nat.find (exists_le_ackermannDiagonal n)

theorem one_le_inverseAckermann (n : ℕ) : 1 ≤ inverseAckermann n :=
  (Nat.find_spec (exists_le_ackermannDiagonal n)).1

/-- `n ≤ A(α(n))`. -/
theorem le_ackermannDiagonal_inverseAckermann (n : ℕ) :
    n ≤ ackermannDiagonal (inverseAckermann n) :=
  (Nat.find_spec (exists_le_ackermannDiagonal n)).2

/-- `α(n) ≤ k` if and only if `n ≤ A(k)`, for `k ≥ 1`. -/
theorem inverseAckermann_le_iff (hk : 1 ≤ k) : inverseAckermann n ≤ k ↔ n ≤ ackermannDiagonal k :=
  ⟨fun h => (le_ackermannDiagonal_inverseAckermann n).trans (ackermannDiagonal_mono h),
    fun h => Nat.find_min' _ ⟨hk, h⟩⟩

/-- `k < α(n)` if and only if `A(k) < n`, for `k ≥ 1`. -/
theorem lt_inverseAckermann_iff (hk : 1 ≤ k) :
    k < inverseAckermann n ↔ ackermannDiagonal k < n := by
  rw [← not_le, inverseAckermann_le_iff hk, not_le]

/-- `α(A(k)) = k` for `k ≥ 1`. -/
theorem inverseAckermann_ackermannDiagonal (hk : 1 ≤ k) :
    inverseAckermann (ackermannDiagonal k) = k :=
  le_antisymm ((inverseAckermann_le_iff hk).2 le_rfl)
    (ackermannDiagonal_strictMono.le_iff_le.1 (le_ackermannDiagonal_inverseAckermann _))

/-- The function `α` is monotone. -/
theorem inverseAckermann_mono : Monotone inverseAckermann := fun _ n h =>
  (inverseAckermann_le_iff (one_le_inverseAckermann n)).2
    (h.trans (le_ackermannDiagonal_inverseAckermann n))

/-- The function `α` tends to infinity. -/
theorem tendsto_inverseAckermann : Tendsto inverseAckermann atTop atTop :=
  tendsto_atTop_atTop_of_monotone inverseAckermann_mono fun k =>
    ⟨ackermannDiagonal (k + 1), by
      rw [inverseAckermann_ackermannDiagonal (by omega)]
      exact Nat.le_succ k⟩

/-- `α(n) ≤ 4` for all `n` that are at most a tower of `2 ^ 16` twos. -/
theorem inverseAckermann_le_four (h : n ≤ ackermannHierarchy 3 (2 ^ 16)) :
    inverseAckermann n ≤ 4 :=
  (inverseAckermann_le_iff (by omega)).2 (h.trans_eq ackermannDiagonal_four.symm)

/-- `2 n ≤ A_{α(n)+1}(4)`. -/
theorem two_mul_le_ackermannHierarchy_inverseAckermann (n : ℕ) :
    2 * n ≤ ackermannHierarchy (inverseAckermann n + 1) 4 :=
  (Nat.mul_le_mul_left 2 (le_ackermannDiagonal_inverseAckermann n)).trans
    (two_mul_ackermannHierarchy_self_le (one_le_inverseAckermann n))

end TopComb

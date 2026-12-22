module

public import NeuralCodes.CounterCmd
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin

/-!
# Encoding finitely many counters by prime powers

The exponent of the prime assigned to a register is the value in that register.
Multiplication by the prime increments the register. Divisibility by it tests
whether a decrement is possible.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Finset Function

/-- The prime assigned to register `i`. -/
noncomputable def prime (i : ℕ) := Nat.nth Nat.Prime i

theorem prime_zero : prime 0 = 2 := Nat.nth_prime_zero_eq_two

private theorem prime_prime (i : ℕ) : Nat.Prime (prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem prime_injective : Injective prime :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

theorem prime_pos (i : ℕ) : 0 < prime i := (prime_prime i).pos

/-- Store the values of the first `k` counters in one natural number. -/
noncomputable def number (k : ℕ) (s : Store) : ℕ :=
  ∏ i ∈ range k, prime i ^ s i

variable {i k : ℕ}

theorem number_input (hk : 0 < k) (n : ℕ) : number k (input n) = prime 0 ^ n := by
  rw [number, prod_eq_single_of_mem 0 (mem_range.mpr hk)]
  · simp [input]
  · intro j _ hj
    simp [input, update_of_ne hj]

theorem number_inc (hi : i < k) (s : Store) :
    number k (update s i (s i + 1)) = prime i * number k s := by
  have hm := mem_range.mpr hi
  unfold number
  rw [← mul_prod_erase _ _ hm, ← mul_prod_erase (range k) (fun j => prime j ^ s j) hm]
  rw [update_self, pow_succ', mul_assoc]
  congr 2
  exact prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])

theorem number_dec (hi : i < k) {s : Store} (hs : 0 < s i) :
    number k s = prime i * number k (update s i (s i - 1)) := by
  simpa only [update_self, Nat.sub_add_cancel hs, update_idem, update_eq_self] using
    number_inc hi (update s i (s i - 1))

/-- A nonzero remainder is exactly the zero test for the indicated register. -/
theorem number_zero (hi : i < k) (s : Store) : number k s % prime i ≠ 0 ↔ s i = 0 := by
  rw [Ne, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_contra hn
    exact h ⟨_, number_dec hi (Nat.pos_of_ne_zero hn)⟩
  · intro hs hd
    have pp := prime_prime i
    obtain ⟨j, _, hj⟩ := (pp.prime.dvd_finsetProd_iff (fun j => prime j ^ s j)).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq pp (prime_prime j)).mp (pp.dvd_of_dvd_pow hj)
    obtain rfl := prime_injective he
    rw [hs, pow_zero] at hj
    exact pp.not_dvd_one hj

end NeuralCodes.Counter
